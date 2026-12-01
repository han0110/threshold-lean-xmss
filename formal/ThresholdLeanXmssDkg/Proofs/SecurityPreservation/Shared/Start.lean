module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.HopsGlue
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Erasure

/-!
# The proof of `SharedStart`

`sharedReal true` is `dkgTsigGame` with recorded runs, the log of the counted calls and a flag.
A real recorded program with its record dropped is `treeProgram` (`dropRec_passTree_plain`).
Each piece of the shared game erases to the piece of `gameRun` (`FlagErases`).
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

/-! ## The real recorded program with its record dropped -/

section Drop

variable (hash : Hash C (OracleComp (LocalSpec hs C))) (K : Constants C E) (circuits : Circuits)
  (settings : Settings)

omit [Fintype E] [DecidableEq E] in
theorem dropRecS_passBatch_plain (ctx : Context C) (publicParam : PublicParam) (jobs : List Job) :
    dropRecS (passBatch hash K circuits settings plainShares ctx publicParam jobs) =
      realBatch hash K circuits settings.mode ctx publicParam jobs := by
  unfold passBatch passCheckOpen plainShares
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, dropRecS_get, dropRecS_set, dropRecS_liftS,
    dropRecS_record, pure_bind]
  refine StateT.ext fun st => ?_
  rw [realBatch_run]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, StateT.run_pure]
  refine bind_congr fun inputs => ?_
  rw [runJobs_eq, StateT.run_bind, foldlM_layerBody_eq, StateT.run_map, bind_map_left, bind_assoc]
  refine bind_congr fun r => ?_
  simp only [tailBody, StateT.run_bind, bind_assoc]
  refine bind_congr fun x => ?_
  refine bind_congr fun y => ?_
  have hopen : ∀ (v : Shares C Bit) (count : ℕ), openRep (G := RealSpec) hash K ctx v count =
      localStep (C.terms.mapM fun T => hash.copy (vector count (v T))) >>= fun digests =>
        exchange (repOutbox (E := E) K ctx.self v count digests) >>= fun inbox =>
          repRest hash K ctx.self v count inbox := by
    intro v count
    change openRep hash K (localContext ctx.self) v count = _
    rw [openRep_eq]
    rfl
  change _ = StateT.run (StateT.lift (openRep (G := RealSpec) hash K ctx x.1 _)) y.2 >>= _
  rw [StateT.run_lift, hopen]
  simp only [bind_assoc, pure_bind, StateT.run_pure]

omit [Fintype E] [DecidableEq E] in
theorem dropRecS_passRun_plain (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    dropRecS (passRun hash K circuits settings plainShares i keys jobs) =
      ceremonyRun hash K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks hash K ctx settings.mode) i keys jobs := by
  unfold passRun
  rw [MonadHom.mmap_bind, dropRecS_liftS]
  simp only [monadHom_batched, dropRecS_passBatch_plain]
  rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem dropRec_failure {α : Type} : dropRec (failure : RecM (RoSpec hs C) C E α) = failure :=
  OptionT.ext (by
    change dropLog.toFun _ (pure none) = pure none
    exact dropLog.toFun_pure' _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem dropRec_run' {S α : Type} (x : StateT S (RecM (RoSpec hs C) C E) α) (s : S) :
    dropRec (x.run' s) = (dropRecS x).run' s := by
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, MonadHom.mmap_bind]
  rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The hash calls of a recorded ceremony with the record dropped are the hash calls of a
ceremony. -/
theorem mapHash_recHash :
    mapHash (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
        (recHash (E := E) hash) = ceremonyHash hash := by
  simp only [mapHash, recHash, ceremonyHash, dropRecS_liftS]

omit [Fintype E] [DecidableEq E] in
/-- A real recorded program with its record dropped is `treeProgram`. -/
theorem dropRec_passTree_plain (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    dropRec (passTree hash K circuits settings plainShares none i operator tree) =
      treeProgram hash K circuits settings i operator tree := by
  have hcer : ∀ (keys : Tsig.Keys C) (held : HeldTop) (t : Tree),
      dropRec ((ceremonyOutput (recHash hash) keys.publicParam
        (passRun hash K circuits settings plainShares i keys) held t).run' (0, 0)) =
      (ceremonyOutput (ceremonyHash hash) keys.publicParam
        (ceremonyRun hash K circuits settings
          (fun ctx _ _ => realRunBuildingBlocks hash K ctx settings.mode) i keys)
        held t).run' (0, 0) := by
    intro keys held t
    rw [dropRec_run', ceremonyOutput_map_monad
      (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
      (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), mapHash_recHash]
    simp only [dropRecS_passRun_plain]
  cases tree with
  | top =>
    unfold passTree treeProgram newTree newTreeWith
    rcases operator.keys with _ | keys
    · exact dropRec_failure
    · rw [MonadHom.mmap_bind, hcer]
      refine bind_congr fun o => ?_
      rcases o with _ | output
      · exact dropRec_failure
      · exact MonadHom.mmap_pure _ _
  | bottom b =>
    unfold passTree treeProgram newTree newTreeWith
    rcases operator.keys with _ | keys <;> rcases operator.top with _ | held
    · exact dropRec_failure
    · exact dropRec_failure
    · exact dropRec_failure
    · rw [MonadHom.mmap_bind, hcer]
      refine bind_congr fun o => ?_
      rcases o with _ | output
      · exact dropRec_failure
      · exact MonadHom.mmap_pure _ _

end Drop

/-! ## The pieces of the real game -/

section Pieces

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ) {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp)) (view : W → StreamState hs C)
  (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem treeProgram_eq_drop (operators : C.Party → OperatorState C) (tree : Tree) :
    (fun i => treeProgram prims.hash K circuits settings i (operators i) tree) =
      fun i => dropRecord
        (passTree prims.hash K circuits settings plainShares none i (operators i) tree).run.run :=
  funext fun i => (dropRec_passTree_plain prims.hash K circuits settings i (operators i) tree).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagErases_simulateQ {κ : Type} {spec : OracleSpec κ} {σ α : Type}
    (i₁ : QueryImpl spec (StateT (RealState C σ) (StateT W ProbComp)))
    (i₂ : QueryImpl spec (WorldM hs C σ)) (h : ∀ t, FlagErases impl (i₁ t) (i₂ t))
    (oa : OracleComp spec α) :
    FlagErases impl (simulateQ i₁ oa) (simulateQ i₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact flagErases_pure a
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagErases_mapGet {σ α : Type} (f : RealState C σ → α)
    (hf : ∀ s, f (eraseFlag s) = f s) :
    FlagErases impl (f <$> (get : StateT (RealState C σ) (StateT W ProbComp) _))
      (f <$> (get : WorldM hs C σ _)) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine flagErases_get_bind fun s₁ s₂ hs => ?_
  simp only [Function.comp_apply]
  rw [← hf s₁, hs, hf s₂]
  exact flagErases_pure _ s₁ s₂ hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A real recorded run erases to `treeRun` with no monitor. -/
theorem flagErases_sharedRun_real (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    FlagErases impl
      (sharedRun prims K circuits settings impl view Mode.real D net publicParam seeds dealt emu
        tree)
      (treeRun worldRoles prims.hash circuits settings D
        (treeProgram prims.hash K circuits settings) net noMonitor tree) := by
  unfold sharedRun treeRun
  refine flagErases_get_bind fun s₁ s₂ hst => ?_
  have hnot : ¬ s₁.runs tree < Mode.real.emulated tree := by simp [Mode.real]
  simp only [hnot, ↓reduceIte]
  unfold sharedRunWith
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  obtain ⟨a₁, o₁, t₁, r₁, c₁, f₁, l₁⟩ := s₁
  obtain ⟨a₂, o₂, t₂, r₂, c₂, f₂, l₂⟩ := s₂
  have h := fields_of_eraseFlag hst
  dsimp only at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine (?_ : FlagErases impl _ _) _ _ rfl
  refine flagErases_read_bind _ fun before => ?_
  dsimp only
  rw [treeProgram_eq_drop]
  unfold inWorld
  refine flagErases_phase D net ([] : Record C E) _ _ _ fun r => ?_
  rcases r with ⟨state, steps⟩
  refine flagErases_read_bind _ fun after => ?_
  have hm : ∀ (keys : C.Party → Option (Tsig.Keys C)) (outputs : C.Party → Option TreeOutput),
      (StateT.lift (worldRoles.honest (noMonitor keys tree outputs)) :
        WorldM hs C net.State Bool) = pure false := fun _ _ =>
    StateT.ext fun s => by simp [noMonitor, worldRoles, StateT.run_lift]
  simp only [hm, pure_bind]
  refine (flagErases_lift _).bind fun v => ?_
  exact flagErases_set _ _ rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_sharedRuns_real (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, FlagErases impl
      (sharedRuns prims K circuits settings runLimit impl view Mode.real D net publicParam seeds
        dealt emu tree count)
      (treeRuns worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net noMonitor tree count)
  | 0 => flagErases_pure ()
  | count + 1 => by
    have run := flagErases_sharedRun_real prims K circuits settings impl view D net publicParam
      seeds dealt emu tree
    have rest := flagErases_sharedRuns_real net publicParam seeds dealt emu tree count
    unfold sharedRuns treeRuns
    refine flagErases_get_bind fun s₁ s₂ hs => ?_
    have hm : mayRun runLimit D s₁ tree ↔ mayRun runLimit D s₂ tree := by
      obtain ⟨-, ho, -, hr, hc, -⟩ := fields_of_eraseFlag hs
      cases tree <;> simp only [mayRun, ho, hr, hc]
    by_cases h : mayRun runLimit D s₁ tree
    · rw [ite_eq_left h, ite_eq_left (hm.1 h)]
      exact (run.bind fun _ => rest) s₁ s₂ hs
    · rw [ite_eq_right h, ite_eq_right (mt hm.2 h)]
      exact flagErases_pure () s₁ s₂ hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The end of a request of a bottom tree reads the outputs of the operators only. -/
theorem flagErases_heldAnswer {σ : Type} (b : Fin (2 ^ LAYER_HEIGHT)) :
    FlagErases impl
      (get >>= fun s : RealState C σ => match heldBottom D s.operators b with
        | some tree => do
          let opened ← (sharedLift impl (Tsig.F prims.hash.toHash
            (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))) :
              StateT (RealState C σ) (StateT W ProbComp) Digest)
          pure (some (tree, opened))
        | none => pure none)
      (get >>= fun s : RealState C σ => match heldBottom D s.operators b with
        | some tree => do
          let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
            (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))))
          pure (some (tree, opened))
        | none => pure none) := by
  refine flagErases_get_bind fun s₁ s₂ hs => ?_
  rw [(fields_of_eraseFlag hs).2.1]
  refine (?_ : FlagErases impl _ _) s₁ s₂ hs
  split
  · exact (flagErases_lift _).bind fun _ => flagErases_pure _
  · exact flagErases_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A signing request reads the operators and the log only, and closes a bottom tree. -/
theorem flagErases_sign {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    FlagErases impl
      (do
        modify fun s : RealState C σ =>
          { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
        let s ← get
        let (answer, log) ← sharedLift impl (heldAnswer prims.hash.toHash D (s.operators i) s.log
          request)
        set { s with log := log }
        pure answer : StateT (RealState C σ) (StateT W ProbComp) (Tsig.OperatorSpec C request))
      (signRequest worldRoles prims.hash D (σ := σ) i leafIndex request) := by
  unfold signRequest
  refine (flagErases_modify _ fun _ => rfl).bind fun _ => ?_
  refine flagErases_get_bind fun s₁ s₂ hs => ?_
  obtain ⟨a₁, o₁, t₁, r₁, c₁, f₁, l₁⟩ := s₁
  obtain ⟨a₂, o₂, t₂, r₂, c₂, f₂, l₂⟩ := s₂
  have h := fields_of_eraseFlag hs
  dsimp only at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine (?_ : FlagErases impl _ _) _ _ rfl
  refine (flagErases_lift _).bind fun p => ?_
  rcases p with ⟨answer, log⟩
  dsimp only
  exact FlagErases.bind (flagErases_set _ _ rfl) fun _ => flagErases_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_ownOracles (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (request : Tsig.Request C) :
    FlagErases impl
      (sharedOwnOracles prims K circuits settings runLimit impl view Mode.real D net publicParam
        seeds dealt emu request)
      (realOracles worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net noMonitor request) := by
  cases request with
  | corrupt i => exact flagErases_pure _
  | tree b =>
    exact (flagErases_sharedRuns_real prims K circuits settings runLimit impl view D net
      publicParam seeds dealt emu _ 1).bind fun _ => flagErases_heldAnswer prims impl D b
  | round1 i J leafIndex message => exact flagErases_sign prims impl D i leafIndex _
  | round2 i J leafIndex message parts => exact flagErases_sign prims impl D i leafIndex _

/-- The oracles of `forge` in `sharedSigning` with `own`, in the real mode. -/
def sharedForgeOracles (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (SharedM C ProbComp W A.net.State) := fun t =>
  match t with
  | .inl t => inWorld impl
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t)))
  | .inr (.inl request) =>
      sharedOwnOracles prims K circuits settings runLimit impl view Mode.real D A.net publicParam
        seeds dealt emu request
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_forgeOracles (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C))
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    FlagErases impl
      (sharedForgeOracles prims K circuits settings runLimit impl view D A publicParam seeds dealt
        emu t)
      (forgeImpl worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A noMonitor t) := by
  rcases t with t | request | q
  · exact flagErases_lift _
  · exact flagErases_ownOracles prims K circuits settings runLimit impl view D A.net publicParam
      seeds dealt emu request
  · rcases q with _ | state
    · exact flagErases_mapGet impl (·.adversary) fun _ => rfl
    · exact flagErases_modify _ fun _ => rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The win test reads the operators and the log only. -/
theorem flagErases_checkHeld {σ : Type} (publicKey : PublicKey) (forgery : Tsig.Forgery) :
    FlagErases impl
      (get >>= fun s : RealState C σ =>
        sharedLift impl (checkHeld prims.hash.toHash D s publicKey forgery))
      (get >>= fun s : RealState C σ =>
        StateT.lift (worldRoles.honest (checkHeld prims.hash.toHash D s publicKey forgery))) := by
  refine flagErases_get_bind fun s₁ s₂ hs => ?_
  have e : ∀ s : RealState C σ, checkHeld prims.hash.toHash D s publicKey forgery =
      checkHeld prims.hash.toHash D (eraseFlag s) publicKey forgery := fun _ => rfl
  rw [e s₁, e s₂, hs]
  exact flagErases_lift _ s₁ s₂ hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem flagErases_signing (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    FlagErases impl
      (sharedSigning prims K circuits settings runLimit impl view true Mode.real D A publicParam
        seeds dealt emu)
      (signingPhase worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A noMonitor) := by
  have sim := fun out => flagErases_simulateQ impl _ _
    (flagErases_forgeOracles prims K circuits settings runLimit impl view D A publicParam seeds
      dealt emu) (A.forge out)
  have e : ∀ s : RealState C A.net.State, topHolder D s = topHolder D (eraseFlag s) :=
    fun _ => rfl
  unfold sharedSigning signingPhase
  refine flagErases_get_bind fun s₁ s₂ hs => ?_
  rw [e s₁, e s₂, hs]
  refine (?_ : FlagErases impl _ _) s₁ s₂ hs
  cases topHolder D (eraseFlag s₂) with
  | none => exact flagErases_pure _
  | some out =>
    simp only [↓reduceIte]
    exact (sim out).bind fun forgery =>
      flagErases_checkHeld prims impl D out.publicKey forgery

end Pieces

/-! ## The hop -/

section Hop

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- `loggedWorld` is `streamWorld` with the log of the counted cells. -/
theorem loggedWorld_eq (D : C.Coalition) :
    loggedWorld prims D = withLog (streamWorld prims D) countedCells := rfl

omit [Fintype E] [DecidableEq E] in
theorem sharedReal_fst (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Prod.fst <$> sharedReal prims K circuits settings runLimit true D A =
      simulateQ (loggedWorld prims D)
        (dkgTsigGame prims.hash circuits settings D runLimit K A) := by
  unfold sharedReal dkgTsigGame dkgTsigRun gameRun sharedRestOf sharedRest realExecution
  simp only [map_bind, simulateQ_bind, simulateQ_map, bind_assoc]
  refine bind_congr fun st => ?_
  refine bind_congr fun x => ?_
  rcases x with ⟨state, keys⟩
  simp only [inWorld, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, pure_bind,
    bind_assoc, simulateQ_bind]
  refine bind_congr fun v => ?_
  rw [votedStart_startState]
  have h := ((flagErases_sharedRuns_real prims K circuits settings runLimit (loggedWorld prims D)
    Prod.fst D A.net (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
    (committed v.2 fun _ => none) .top runLimit).bind
    fun _ => flagErases_signing prims K circuits settings runLimit (loggedWorld prims D) Prod.fst D
      A (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
      (committed v.2 fun _ => none)).fst (seedState D v.1 keys v.2)
  simp only [StateT.run_bind, simulateQ_bind, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_def, pure_bind, simulateQ_pure] at h ⊢
  exact h

omit [Fintype E] [DecidableEq E] in
/-- `SharedStart` for an adversary of the world. -/
theorem sharedStart_world (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    streamAccepts prims D (dkgTsigGame prims.hash circuits settings D runLimit K A) =
      realProb prims K circuits settings runLimit true D A fun r => r.1 = true := by
  unfold realProb streamAccepts
  congr 1
  have e1 : Pr{let r ← (sharedReal prims K circuits settings runLimit true D A).run ((∅, ∅),
        [])}[r.1.1 = true] =
      Pr{let r ← (simulateQ (loggedWorld prims D)
        (dkgTsigGame prims.hash circuits settings D runLimit K A)).run ((∅, ∅), [])}[
        r.1 = true] := by
    rw [← sharedReal_fst, StateT.run_map, prEvent_map]
  have e2 : Pr{let r ← (simulateQ (streamWorld prims D)
        (dkgTsigGame prims.hash circuits settings D runLimit K A)).run (∅, ∅)}[r.1 = true] =
      Pr{let r ← (simulateQ (loggedWorld prims D)
        (dkgTsigGame prims.hash circuits settings D runLimit K A)).run ((∅, ∅), [])}[
        r.1 = true] := by
    rw [loggedWorld_eq, ← withLog_run (streamWorld prims D) countedCells _ (∅, ∅) [], prEvent_map]
  rw [e2, ← e1]

omit [Fintype E] [DecidableEq E] in
/-- The proof of `SharedStart`. -/
theorem sharedStart : SharedStart prims K circuits settings runLimit := fun D A =>
  sharedStart_world prims K circuits settings runLimit D A.liftStreams

end Hop

end ThresholdLeanXmssSecurity.DkgSecurityProof
