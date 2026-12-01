module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Start
public import ThresholdLeanXmssDkg.Proofs.Transport.Forger

/-!
# The proof of `SharedEnd`

An emulated recorded program with its record dropped is `emulatedProgram` with the shifted
building blocks (`dropRec_passTree_shifted`).
Each piece of the rest of `sharedDealt` erases to the piece of `dealtRun`, in each mode.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Fintype E]
  [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The emulated recorded program with its record dropped -/

section Drop

variable (hash : Hash C (OracleComp (LocalSpec hs C))) (K : Constants C E) (circuits : Circuits)
  (settings : Settings)

omit [Fintype E] [DecidableEq E] in
theorem dropRecS_passRun_shifted (D : C.Coalition) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (openings : List (List (List Bit))) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job) :
    dropRecS (passRun hash K circuits settings
        (shiftedShares hash circuits D publicParam seeds openings) i keys jobs) =
      ceremonyRun hash K circuits settings
        (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) i keys
        jobs := by
  unfold passRun ceremonyRun
  rw [MonadHom.mmap_bind, dropRecS_liftS]
  simp only [monadHom_batched]
  refine bind_congr fun prss => ?_
  congr 1
  funext js
  unfold passBatch passCheckOpen shiftedShares
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, dropRecS_get, dropRecS_set, dropRecS_liftS,
    dropRecS_record, pure_bind]
  refine StateT.ext fun st => ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, StateT.run_pure]
  refine bind_congr fun inputs => ?_
  rw [runJobs_eq, StateT.run_bind, foldlM_layerBody_eq, StateT.run_map, bind_map_left, bind_assoc]
  refine bind_congr fun r => ?_
  simp only [tailBody, StateT.run_bind, bind_assoc]
  refine bind_congr fun x => ?_
  refine bind_congr fun y => ?_
  have hopen : ∀ (ctx : Context C) (v : Shares C Bit) (count : ℕ),
      openRep (G := RealSpec) hash K ctx v count =
        localStep (C.terms.mapM fun T => hash.copy (vector count (v T))) >>= fun digests =>
          exchange (repOutbox (E := E) K ctx.self v count digests) >>= fun inbox =>
            repRest hash K ctx.self v count inbox := by
    intro ctx v count
    change openRep hash K (localContext ctx.self) v count = _
    rw [openRep_eq]
    rfl
  simp only [shiftedBuildingBlocks, StateT.run_bind, StateT.run_lift, hopen, bind_assoc, pure_bind,
    StateT.run_pure]

omit [Fintype E] [DecidableEq E] in
/-- An emulated recorded program with its record dropped is `emulatedProgram` with the shifted
building blocks. -/
theorem dropRec_passTree_shifted (D : C.Coalition) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (openings : List (List (List Bit))) (randomizer : Randomizer)
    (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    dropRec (passTree hash K circuits settings
        (shiftedShares hash circuits D publicParam seeds openings) (some randomizer) i operator
        tree) =
      emulatedProgram hash K circuits settings
        (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) randomizer i
        operator tree := by
  cases tree with
  | top =>
    unfold passTree emulatedProgram newTreeWith
    rcases operator.keys with _ | keys
    · exact dropRec_failure
    · rw [MonadHom.mmap_bind, dropRec_run', ceremonyOutput_map_monad
        (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
        (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), mapHash_recHash]
      simp only [dropRecS_passRun_shifted]
      refine bind_congr fun o => ?_
      rcases o with _ | output
      · exact dropRec_failure
      · exact MonadHom.mmap_pure _ _
  | bottom b =>
    unfold passTree emulatedProgram newBottomWith
    rcases operator.keys with _ | keys <;> rcases operator.top with _ | held
    · exact dropRec_failure
    · exact dropRec_failure
    · exact dropRec_failure
    · rw [MonadHom.mmap_bind, dropRec_run', bottomOutputWith_map_monad
        (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
        (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), mapHash_recHash]
      simp only [dropRecS_passRun_shifted]
      refine bind_congr fun o => ?_
      rcases o with _ | output
      · exact dropRec_failure
      · exact MonadHom.mmap_pure _ _

end Drop

/-! ## The pieces of the games with the keys of the dealer -/

section Pieces

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ) {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp)) (view : W → StreamState hs C)
  (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world keeps the state of the game, so a step after it starts from the same
states. -/
theorem erasedAt_lift_bind {σ α β : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α)
    (f : α → StateT (RealState C σ) (StateT W ProbComp) β) (g : α → WorldM hs C σ β)
    (s₁ s₂ : RealState C σ)
    (h : ∀ a, eraseOut <$> (f a).run s₁ = eraseOut <$> simulateQ impl ((g a).run s₂)) :
    eraseOut <$> (StateT.lift (simulateQ impl X) >>= f).run s₁ =
      eraseOut <$> simulateQ impl ((StateT.lift X >>= g).run s₂) := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, simulateQ_bind]
  exact bind_congr h

theorem run_get_bind {S α : Type} {n : Type → Type} [Monad n] [LawfulMonad n]
    (F : S → StateT S n α) (s : S) : (get >>= F).run s = (F s).run s := by
  simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- An emulated recorded run erases to `worldEmulatedRun`, from two states that differ only in the
flag. -/
theorem erasedAt_emulatedRun (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (openings : List (List (List Bit)))
    (randomizer : Randomizer) (tree : Tree) (s₁ s₂ : RealState C net.State)
    (hst : eraseFlag s₁ = eraseFlag s₂) :
    eraseOut <$> (sharedRunWith prims K circuits settings impl view D net (fun i =>
        passTree prims.hash K circuits settings
          (shiftedShares prims.hash circuits D (gameParam D emu) (gameSeeds D emu) openings)
          (some randomizer) i ⟨emu i, (s₁.operators i).top, (s₁.operators i).bottom⟩ tree)
          tree).run s₁ =
      eraseOut <$> simulateQ impl
        ((worldEmulatedRun prims K circuits settings D net emu openings randomizer tree).run
          s₂) := by
  unfold sharedRunWith worldEmulatedRun
  rw [run_get_bind, run_get_bind]
  obtain ⟨a₁, o₁, t₁, r₁, c₁, f₁, l₁⟩ := s₁
  obtain ⟨a₂, o₂, t₂, r₂, c₂, f₂, l₂⟩ := s₂
  have h := fields_of_eraseFlag hst
  dsimp only at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine (?_ : FlagErases impl _ _) _ _ rfl
  refine flagErases_read_bind _ fun before => ?_
  have hp : (fun i => emulatedProgram prims.hash K circuits settings
      (shiftedBuildingBlocks prims.hash K circuits settings D (gameParam D emu) (gameSeeds D emu)
        openings) randomizer i ⟨emu i, (o₁ i).top, (o₁ i).bottom⟩ tree) =
      fun i => dropRecord (passTree prims.hash K circuits settings
        (shiftedShares prims.hash circuits D (gameParam D emu) (gameSeeds D emu) openings)
        (some randomizer) i ⟨emu i, (o₁ i).top, (o₁ i).bottom⟩ tree).run.run :=
    funext fun i =>
      (dropRec_passTree_shifted prims.hash K circuits settings D _ _ _ randomizer i _ tree).symm
  dsimp only
  rw [hp]
  unfold inWorld
  refine flagErases_phase D net ([] : Record C E) _ _ _ fun r => ?_
  rcases r with ⟨state, steps⟩
  refine flagErases_read_bind _ fun after => ?_
  refine (flagErases_lift _).bind fun v => ?_
  exact flagErases_set _ _ rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A recorded run erases to `secRun`, in each mode. -/
theorem flagErases_sharedRun (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    FlagErases impl
      (sharedRun prims K circuits settings impl view m D net publicParam seeds dealt emu tree)
      (secRun prims K circuits settings m D net publicParam seeds dealt emu tree) := by
  have plain := flagErases_sharedRun_real prims K circuits settings impl view D net publicParam
    seeds dealt emu tree
  unfold sharedRun secRun
  refine flagErases_get_bind fun s₁ s₂ hst => ?_
  have hr : s₁.runs = s₂.runs := (fields_of_eraseFlag hst).2.2.2.1
  by_cases h : s₁.runs tree < m.emulated tree
  · rw [ite_eq_left h, ite_eq_left (hr ▸ h)]
    unfold sharedDealer worldDealer sharedLift inWorld realLift
    simp only [bind_assoc, pure_bind]
    refine erasedAt_lift_bind impl _ _ _ s₁ s₂ fun top => ?_
    cases tree with
    | top =>
      exact erasedAt_emulatedRun prims K circuits settings impl view D net emu _ _ .top s₁ s₂ hst
    | bottom b =>
      unfold dealerTree realLift
      simp only [bind_assoc]
      refine erasedAt_lift_bind impl _ _ _ s₁ s₂ fun o => ?_
      cases o with
      | none =>
        simp only [pure_bind]
        exact flagErases_pure () s₁ s₂ hst
      | some bottom =>
        simp only [bind_assoc, pure_bind]
        refine erasedAt_lift_bind impl _ _ _ s₁ s₂ fun ρ => ?_
        exact erasedAt_emulatedRun prims K circuits settings impl view D net emu _ _ (.bottom b)
          s₁ s₂ hst
  · rw [ite_eq_right h, ite_eq_right (hr ▸ h)]
    have hp := plain s₁ s₂ hst
    unfold sharedRun at hp
    rw [run_get_bind, ite_eq_right (by simp [Mode.real])] at hp
    exact hp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_sharedRuns (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, FlagErases impl
      (sharedRuns prims K circuits settings runLimit impl view m D net publicParam seeds dealt emu
        tree count)
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
  | 0 => flagErases_pure ()
  | count + 1 => by
    have run := flagErases_sharedRun prims K circuits settings impl view D m net publicParam seeds
      dealt emu tree
    have rest := flagErases_sharedRuns m net publicParam seeds dealt emu tree count
    unfold sharedRuns secRuns
    refine flagErases_get_bind fun s₁ s₂ hst => ?_
    have hm : mayRun runLimit D s₁ tree ↔ mayRun runLimit D s₂ tree := by
      obtain ⟨-, ho, -, hr, hc, -⟩ := fields_of_eraseFlag hst
      cases tree <;> simp only [mayRun, ho, hr, hc]
    by_cases h : mayRun runLimit D s₁ tree
    · rw [ite_eq_left h, ite_eq_left (hm.1 h)]
      exact (run.bind fun _ => rest) s₁ s₂ hst
    · rw [ite_eq_right h, ite_eq_right (mt hm.2 h)]
      exact flagErases_pure () s₁ s₂ hst

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step of the signing oracles of the dealer on the free copy. -/
theorem flagErasesT_signLift {σ β : Type}
    (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β) :
    FlagErasesT (impl := impl) (sharedSignLift (σ := σ) (M := ProbComp) impl x) (signLift x) :=
  fun st => flagErases_lift (free (x.run st))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagErasesT_get_bind {σ α : Type}
    {f : RealState C σ → StateT (TsigState C) (StateT (RealState C σ) (StateT W ProbComp)) α}
    {g : RealState C σ → StateT (TsigState C) (WorldM hs C σ) α}
    (h : ∀ s₁ s₂, eraseFlag s₁ = eraseFlag s₂ → FlagErasesT (impl := impl) (f s₁) (g s₂)) :
    FlagErasesT (impl := impl) (StateT.lift get >>= f) (StateT.lift get >>= g) := by
  intro st
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact flagErases_get_bind fun s₁ s₂ hst => h s₁ s₂ hst st s₁ s₂ hst

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErasesT_dealerOracles (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (request : Tsig.Request C) :
    FlagErasesT (impl := impl)
      (sharedDealerOracles prims K circuits settings runLimit impl view m D net publicParam seeds
        dealt emu dealer request)
      (secOracles prims K circuits settings runLimit m D net publicParam seeds dealt emu dealer
        request) := by
  unfold secOracles sharedDealerOracles
  rcases request with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact flagErasesT_pure _
  · dsimp only
    unfold secTreeRequest
    refine FlagErasesT.bind (flagErasesT_signLift impl _) fun answer => ?_
    have tail : FlagErasesT (impl := impl)
        (StateT.lift get >>= fun s : RealState C net.State =>
          match heldBottom D s.operators b, answer with
          | some tree, some (_, ρ) => pure (some (tree, ρ))
          | _, _ => pure none)
        (StateT.lift get >>= fun s : RealState C net.State =>
          match heldBottom D s.operators b, answer with
          | some tree, some (_, ρ) => pure (some (tree, ρ))
          | _, _ => pure none) := by
      refine flagErasesT_get_bind impl fun s₁ s₂ hst => ?_
      rw [(fields_of_eraseFlag hst).2.1]
      split <;> exact flagErasesT_pure _
    by_cases hc : m.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      exact FlagErasesT.bind (flagErasesT_lift (flagErases_sharedRuns prims K circuits settings
        runLimit impl view D m net publicParam seeds dealt emu _ 1)) fun _ => tail
    · simp only [hc, ↓reduceIte]
      exact tail
  all_goals
    dsimp only
    unfold secSignRequest
    refine FlagErasesT.bind (flagErasesT_lift (flagErases_modify _ fun _ => rfl)) fun _ => ?_
    refine flagErasesT_get_bind impl fun s₁ s₂ hst => ?_
    rw [(fields_of_eraseFlag hst).2.1]
    cases (s₂.operators i).keys <;> cases (s₂.operators i).top <;>
      cases (s₂.operators i).bottom (Tsig.treeOf e) <;>
      first | exact flagErasesT_signLift impl _ | exact flagErasesT_pure _

/-- The oracles of `forge` in `sharedSigning` with no `own`, with the dealer `dealer`. -/
def sharedDealerForge (m : Mode) (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (StateT (TsigState C) (SharedM C ProbComp W A.net.State)) :=
  let forger : QueryImpl (LocalSpec hs C)
      (StateT (TsigState C) (SharedM C ProbComp W A.net.State)) :=
    fun t => StateT.lift (inWorld impl
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
  let cell : QueryImpl (StateSpec A.net.State)
      (StateT (TsigState C) (SharedM C ProbComp W A.net.State)) := fun q =>
    match q with
    | .read => StateT.lift ((·.adversary) <$> (get : SharedM C ProbComp W A.net.State _))
    | .write state =>
        StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
  forger + (sharedDealerOracles prims K circuits settings runLimit impl view m D A.net publicParam
    seeds dealt emu dealer + cell)

/-- The oracles of `forge` in `secSigning`, with the dealer `dealer`. -/
def secForge (m : Mode) (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (StateT (TsigState C) (WorldM hs C A.net.State)) :=
  let forger : QueryImpl (LocalSpec hs C) (StateT (TsigState C) (WorldM hs C A.net.State)) :=
    fun t => StateT.lift (StateT.lift
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
  let cell : QueryImpl (StateSpec A.net.State) (StateT (TsigState C) (WorldM hs C A.net.State)) :=
    fun q => match q with
    | .read => StateT.lift ((·.adversary) <$> (get : WorldM hs C A.net.State _))
    | .write state =>
        StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
  HAdd.hAdd forger (HAdd.hAdd (secOracles prims K circuits settings runLimit m D A.net publicParam
    seeds dealt emu dealer) cell)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErasesT_dealerForge (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    FlagErasesT (impl := impl)
      (sharedDealerForge prims K circuits settings runLimit impl view D m A publicParam seeds dealt
        emu dealer t)
      (secForge prims K circuits settings runLimit D m A publicParam seeds dealt emu dealer t) := by
  rcases t with t | q | q
  · exact flagErasesT_lift (flagErases_lift _)
  · exact flagErasesT_dealerOracles prims K circuits settings runLimit impl view D m A.net
      publicParam seeds dealt emu dealer q
  · rcases q with _ | state
    · exact flagErasesT_lift (flagErases_mapGet impl (·.adversary) fun _ => rfl)
    · exact flagErasesT_lift (flagErases_modify _ fun _ => rfl)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_dealerSigning (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    FlagErases impl
      (sharedSigning prims K circuits settings runLimit impl view false m D A publicParam seeds
        dealt emu)
      (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu) := by
  have e : ∀ s : RealState C A.net.State, topHolder D s = topHolder D (eraseFlag s) :=
    fun _ => rfl
  unfold sharedSigning secSigning
  refine flagErases_get_bind fun s₁ s₂ hst => ?_
  rw [e s₁, e s₂, hst]
  cases topHolder D (eraseFlag s₂) with
  | none => exact flagErases_pure _ s₁ s₂ hst
  | some out =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sharedDealer worldDealer sharedLift inWorld realLift
    simp only [bind_assoc, pure_bind]
    refine erasedAt_lift_bind impl _ _ _ s₁ s₂ fun top => ?_
    refine (?_ : FlagErases impl _ _) s₁ s₂ hst
    have sim := flagErasesT_simulateQ _ _
      (flagErasesT_dealerForge prims K circuits settings runLimit impl view D m A publicParam seeds
        dealt emu (dealtWith prims.hash.toHash publicParam seeds dealt top))
      (A.forge ⟨⟨(dealtWith prims.hash.toHash publicParam seeds dealt top).top.root,
        (dealtWith prims.hash.toHash publicParam seeds dealt top).publicParam⟩,
        (dealtWith prims.hash.toHash publicParam seeds dealt top).top⟩)
    refine (sim _).bind fun p => ?_
    rcases p with ⟨forgery, st⟩
    exact flagErases_lift _

end Pieces

/-! ## The hop -/

section Hop

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] in
theorem sharedDealt_fst (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    (fun r => r.1.1) <$> sharedDealt prims K circuits settings runLimit m D A =
      simulateQ (loggedWorld prims D) (dealtGame prims K circuits settings runLimit m D A) := by
  unfold sharedDealt dealtGame dealtRun sharedRest secRest
  simp only [map_bind, simulateQ_bind, simulateQ_map]
  refine bind_congr fun x => ?_
  rcases x with ⟨state, publicParam, seeds, dealt, emu⟩
  simp only [inWorld, StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_set, pure_bind, bind_assoc, simulateQ_bind, simulateQ_map, map_bind]
  refine bind_congr fun v => ?_
  have h := ((flagErases_sharedRuns prims K circuits settings runLimit (loggedWorld prims D)
    Prod.fst D m A.net publicParam seeds dealt (committed v.2 emu) .top runLimit).bind
    fun _ => flagErases_dealerSigning prims K circuits settings runLimit (loggedWorld prims D)
      Prod.fst D m A publicParam seeds dealt (committed v.2 emu)).fst
    (votedStart D (startState D state fun i => (emu i).map fun _ => dealt i) v.1 v.2)
  simp only [StateT.run_bind, simulateQ_bind, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_def, pure_bind, simulateQ_pure] at h ⊢
  exact h

omit [Fintype E] [DecidableEq E] in
/-- `SharedEnd` for an adversary of the world, in each mode. -/
theorem sharedEnd_world (mo : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    dealtProb prims K circuits settings runLimit mo D A (fun r => r.1.1.1 = true) =
      streamAccepts prims D (dealtGame prims K circuits settings runLimit mo D A) := by
  unfold dealtProb streamAccepts
  congr 1
  have e1 : Pr{let r ← (sharedDealt prims K circuits settings runLimit mo D A).run ((∅, ∅),
        [])}[r.1.1.1 = true] =
      Pr{let r ← (simulateQ (loggedWorld prims D)
        (dealtGame prims K circuits settings runLimit mo D A)).run ((∅, ∅), [])}[r.1 = true] := by
    rw [← sharedDealt_fst, StateT.run_map, prEvent_map]
  have e2 : Pr{let r ← (simulateQ (streamWorld prims D)
        (dealtGame prims K circuits settings runLimit mo D A)).run (∅, ∅)}[r.1 = true] =
      Pr{let r ← (simulateQ (loggedWorld prims D)
        (dealtGame prims K circuits settings runLimit mo D A)).run ((∅, ∅), [])}[r.1 = true] := by
    rw [loggedWorld_eq, ← withLog_run (streamWorld prims D) countedCells _ (∅, ∅) [], prEvent_map]
  rw [e1, e2]

omit [Fintype E] [DecidableEq E] in
/-- The proof of `SharedEnd`. -/
theorem sharedEnd : SharedEnd prims K circuits settings runLimit := fun D A =>
  sharedEnd_world prims K circuits settings runLimit _ D A.liftStreams

end Hop

end ThresholdLeanXmssSecurity.DkgSecurityProof
