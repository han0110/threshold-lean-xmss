module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End
public import ThresholdLeanXmssDkg.Proofs.Correctness.PhaseAbort
public import ThresholdLeanXmssDkg.Proofs.Correctness.Cover.Glue

/-!
# The rest with the keys of the dealer on a result of `worldSeedGen`

`sharedDealtAgree_holds`: on each result of `worldSeedGen`, the shared rest on the keys of the
dealer and the shared rest with the data of the dealer give "win and no flag" with one probability.
A real run reads no data of the dealer, and the operators keep their keys.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-! ## A run in the real mode reads no data of the dealer -/

section Params

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {M : Type → Type} [Monad M] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sharedRun_real_params (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam publicParam' : PublicParam) (seeds seeds' : C.Term → Seed)
    (dealt dealt' : C.Party → Tsig.Keys C) (emu emu' : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    sharedRun prims K circuits settings impl view Mode.real D net publicParam seeds dealt emu tree =
      sharedRun prims K circuits settings impl view Mode.real D net publicParam' seeds' dealt' emu'
        tree := by
  unfold sharedRun
  refine bind_congr fun s => ?_
  have hnot : ¬ s.runs tree < Mode.real.emulated tree := by simp [Mode.real]
  rw [ite_eq_right hnot, ite_eq_right hnot]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sharedRuns_real_params (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam publicParam' : PublicParam) (seeds seeds' : C.Term → Seed)
    (dealt dealt' : C.Party → Tsig.Keys C) (emu emu' : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    ∀ count, sharedRuns prims K circuits settings runLimit impl view Mode.real D net publicParam
        seeds dealt emu tree count =
      sharedRuns prims K circuits settings runLimit impl view Mode.real D net publicParam' seeds'
        dealt' emu' tree count
  | 0 => rfl
  | count + 1 => by
    unfold sharedRuns
    rw [sharedRun_real_params prims K circuits settings impl view D net publicParam publicParam'
      seeds seeds' dealt dealt' emu emu' tree, sharedRuns_real_params D net publicParam
      publicParam' seeds seeds' dealt dealt' emu emu' tree count]

end Params

/-! ## Two dealers that differ only in the keys of some operators -/

section Dealers

variable {m : Type → Type} [Monad m] (H : Tsig.Hash C m) (publicParam : PublicParam)
  (seeds : C.Term → Seed) (top : Tsig.TopTree)

omit [Field E] [Algebra Bit E] in
/-- The win test reads no key of the dealer. -/
theorem forgeryWins_dealt_keys (keys keys' : C.Party → Tsig.Keys C) (st : TsigState C)
    (forgery : Tsig.Forgery) :
    forgeryWins H (dealtWith H publicParam seeds keys top) st forgery =
      forgeryWins H (dealtWith H publicParam seeds keys' top) st forgery := rfl

omit [Field E] [Algebra Bit E] in
/-- A request of operator `i` reads the key of the dealer of `i` only. -/
theorem tsigOracles_round1_keys (keys keys' : C.Party → Tsig.Keys C) (i : C.Party) (J : C.Quorum)
    (e : LeafIndex) (message : Message) (h : keys i = keys' i) :
    tsigOracles H (dealtWith H publicParam seeds keys top) (.round1 i J e message) =
      tsigOracles H (dealtWith H publicParam seeds keys' top) (.round1 i J e message) := by
  have hd : (dealtWith H publicParam seeds keys top).part i =
      (dealtWith H publicParam seeds keys' top).part i := by
    show (fun J x message => Tsig.eval H (keys i) i J x message) =
      fun J x message => Tsig.eval H (keys' i) i J x message
    rw [h]
  show round1Oracle (dealtWith H publicParam seeds keys top) i J e message =
    round1Oracle (dealtWith H publicParam seeds keys' top) i J e message
  unfold round1Oracle
  rw [hd]

omit [Field E] [Algebra Bit E] in
theorem tsigOracles_round2_keys (keys keys' : C.Party → Tsig.Keys C) (i : C.Party) (J : C.Quorum)
    (e : LeafIndex) (message : Message) (parts : C.Party → Digest) (h : keys i = keys' i) :
    tsigOracles H (dealtWith H publicParam seeds keys top) (.round2 i J e message parts) =
      tsigOracles H (dealtWith H publicParam seeds keys' top) (.round2 i J e message parts) := by
  have hd : (dealtWith H publicParam seeds keys top).part i =
      (dealtWith H publicParam seeds keys' top).part i := by
    show (fun J x message => Tsig.eval H (keys i) i J x message) =
      fun J x message => Tsig.eval H (keys' i) i J x message
    rw [h]
  show round2Oracle H (dealtWith H publicParam seeds keys top) i J e message parts =
    round2Oracle H (dealtWith H publicParam seeds keys' top) i J e message parts
  unfold round2Oracle
  rw [hd]
  rfl

end Dealers

/-! ## Invariants of the state of the game -/

section Keeps

variable {W σ : Type}

/-- Each run of `x` from a state with `I` ends in a state with `I`. -/
def KeepsS (I : RealState C σ → Prop) {α : Type} (x : SharedM C ProbComp W σ α) : Prop :=
  ∀ s w, I s → ∀ z ∈ support ((x.run s).run w), I z.1.2

/-- `KeepsS` from each state of the signing game. -/
def KeepsT (I : RealState C σ → Prop) {α : Type}
    (x : StateT (TsigState C) (SharedM C ProbComp W σ) α) : Prop :=
  ∀ st, KeepsS I (x.run st)

variable {I : RealState C σ → Prop}

theorem KeepsS.bind {α β : Type} {x : SharedM C ProbComp W σ α}
    {f : α → SharedM C ProbComp W σ β} (hx : KeepsS I x) (hf : ∀ a, KeepsS I (f a)) :
    KeepsS I (x >>= f) := fun s w hs z hz => by
  rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  exact hf p.1.1 p.1.2 p.2 (hx s w hs p hp) z hz

theorem keepsS_pure {α : Type} (a : α) : KeepsS I (pure a : SharedM C ProbComp W σ α) :=
  fun s w hs z hz => by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact hs

theorem keepsS_get_bind {α : Type} {f : RealState C σ → SharedM C ProbComp W σ α}
    (h : ∀ s, I s → KeepsS I (f s)) : KeepsS I (get >>= f) := fun s w hs z hz => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact h s hs s w hs z hz

theorem keepsS_set (t : RealState C σ) (ht : I t) :
    KeepsS I (set t : SharedM C ProbComp W σ PUnit) := fun s w _ z hz => by
  rw [StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact ht

theorem keepsS_modify (f : RealState C σ → RealState C σ) (hf : ∀ s, I s → I (f s)) :
    KeepsS I (modify f : SharedM C ProbComp W σ PUnit) := fun s w hs z hz => by
  rw [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact hf s hs

theorem keepsS_lift {α : Type} (x : StateT W ProbComp α) :
    KeepsS I (StateT.lift x : SharedM C ProbComp W σ α) := fun s w hs z hz => by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨p, -, rfl⟩ := hz
  exact hs

theorem keepsS_mapGet {α : Type} (f : RealState C σ → α) :
    KeepsS I (f <$> (get : SharedM C ProbComp W σ _)) := by
  rw [map_eq_bind_pure_comp]
  exact keepsS_get_bind fun _ _ => keepsS_pure _

theorem KeepsT.bind {α β : Type} {x : StateT (TsigState C) (SharedM C ProbComp W σ) α}
    {f : α → StateT (TsigState C) (SharedM C ProbComp W σ) β} (hx : KeepsT I x)
    (hf : ∀ a, KeepsT I (f a)) : KeepsT I (x >>= f) := fun st => by
  rw [StateT.run_bind]
  exact (hx st).bind fun p => hf p.1 p.2

theorem keepsT_pure {α : Type} (a : α) :
    KeepsT I (pure a : StateT (TsigState C) (SharedM C ProbComp W σ) α) :=
  fun _ => keepsS_pure _

theorem keepsT_lift {α : Type} {x : SharedM C ProbComp W σ α} (h : KeepsS I x) :
    KeepsT I (StateT.lift x : StateT (TsigState C) (SharedM C ProbComp W σ) α) := fun _ =>
  h.bind fun _ => keepsS_pure _

theorem keepsT_get_bind {α : Type}
    {f : RealState C σ → StateT (TsigState C) (SharedM C ProbComp W σ) α}
    (h : ∀ s, I s → KeepsT I (f s)) : KeepsT I (StateT.lift get >>= f) := fun st s w hs z hz => by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, StateT.run_get] at hz
  exact h s hs st s w hs z hz

/-- A computation of the world keeps the state of the game, and its result is in its support. -/
theorem keepsS_lift_bind {α β : Type} {x : StateT W ProbComp α}
    {f : α → SharedM C ProbComp W σ β}
    (h : ∀ a w w', (a, w') ∈ support (x.run w) → KeepsS I (f a)) :
    KeepsS I (StateT.lift x >>= f) := fun s w hs z hz => by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hz
  obtain ⟨a, ha, hz⟩ := hz
  exact h a.1 w a.2 ha s a.2 hs z hz

end Keeps

/-! ## The operators keep their keys -/

section Runs

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp)) (view : W → StreamState hs C)

/-- The keys of the operators are `keys`. -/
def KeysAre {σ : Type} (keys : C.Party → Option (Tsig.Keys C)) (s : RealState C σ) : Prop :=
  ∀ i, (s.operators i).keys = keys i

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_sharedRunWith (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (program : C.Party → RecM (RoSpec hs C) C E TreeOutput)
    (tree : Tree) :
    KeepsS (KeysAre keys)
      (sharedRunWith prims K circuits settings impl view D net program tree) := by
  unfold sharedRunWith inWorld
  refine keepsS_get_bind fun s hs => ?_
  refine (keepsS_lift _).bind fun before => (keepsS_lift _).bind fun r =>
    (keepsS_lift _).bind fun after => ?_
  refine (keepsS_lift _).bind fun v => keepsS_set _ fun i => ?_
  rw [← hs i]
  cases tree <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_sharedRuns (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, KeepsS (KeysAre keys)
      (sharedRuns prims K circuits settings runLimit impl view Mode.real D net publicParam seeds
        dealt emu tree count)
  | 0 => keepsS_pure _
  | count + 1 => by
    unfold sharedRuns
    refine keepsS_get_bind fun s _ => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h]
      refine KeepsS.bind ?_ fun _ =>
        keepsS_sharedRuns keys D net publicParam seeds dealt emu tree count
      unfold sharedRun
      refine keepsS_get_bind fun s' _ => ?_
      have hnot : ¬ s'.runs tree < Mode.real.emulated tree := by simp [Mode.real]
      rw [ite_eq_right hnot]
      exact keepsS_sharedRunWith prims K circuits settings impl view keys D net _ tree
    · rw [ite_eq_right h]
      exact keepsS_pure _

end Runs

/-! ## The live signing phase -/

section Live

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp)) (view : W → StreamState hs C)

/-- `x` and `y` agree from each state with `I`. -/
def EqOnT {σ α : Type} (I : RealState C σ → Prop)
    (x y : StateT (TsigState C) (SharedM C ProbComp W σ) α) : Prop :=
  ∀ st s w, I s → ((x.run st).run s).run w = ((y.run st).run s).run w

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem eqOnT_simulateQ {σ : Type} {I : RealState C σ → Prop} {κ : Type} {spec : OracleSpec κ}
    {α : Type} (i₁ i₂ : QueryImpl spec (StateT (TsigState C) (SharedM C ProbComp W σ)))
    (heq : ∀ t, EqOnT I (i₁ t) (i₂ t)) (hk : ∀ t, KeepsT I (i₁ t)) (oa : OracleComp spec α) :
    EqOnT I (simulateQ i₁ oa) (simulateQ i₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st s w _; simp
  | query_bind t k ih =>
    intro st s w hs
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, StateT.run_bind, id_eq]
    rw [bind_congr_of_forall_mem_support _ fun q hq =>
      ih q.1.1.1 q.1.1.2 q.1.2 q.2 (hk t st s w hs q hq), heq t st s w hs]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step of the signing oracles on the free copy keeps the state of the game. -/
theorem keepsT_signLift {σ α : Type} (I : RealState C σ → Prop)
    (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) :
    KeepsT I (sharedSignLift (σ := σ) impl x) := fun st => by
  unfold sharedSignLift sharedLift inWorld
  exact keepsS_lift _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem eqOnT_dealerOracles (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (dealt dealt' : C.Party → Tsig.Keys C) (hdeal : ∀ i k, keys i = some k → dealt i = dealt' i)
    (emu emu' : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) (q : Tsig.Request C) :
    EqOnT (KeysAre keys)
      (sharedDealerOracles prims K circuits settings runLimit impl view Mode.real D A.net
        publicParam seeds dealt emu (dealtWith prims.hash.toHash publicParam seeds dealt top) q)
      (sharedDealerOracles prims K circuits settings runLimit impl view Mode.real D A.net
        publicParam seeds dealt' emu' (dealtWith prims.hash.toHash publicParam seeds dealt' top)
        q) := by
  unfold sharedDealerOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · intro st s w _
    rfl
  · dsimp only
    rw [sharedRuns_real_params prims K circuits settings runLimit impl view D A.net publicParam
      publicParam seeds seeds dealt dealt' emu emu' (.bottom b) 1]
    intro st s w _
    rfl
  all_goals
    dsimp only
    intro st s w hs
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_get, bind_assoc,
      pure_bind]
    rw [hs i]
    rcases hk : keys i with _ | k
    · rfl
    · first
        | rw [tsigOracles_round1_keys prims.hash.toHash publicParam seeds top dealt dealt' i J e
            message (hdeal i k hk)]
        | rw [tsigOracles_round2_keys prims.hash.toHash publicParam seeds top dealt dealt' i J e
            message parts (hdeal i k hk)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsT_dealerOracles (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (q : Tsig.Request C) :
    KeepsT (KeysAre keys)
      (sharedDealerOracles prims K circuits settings runLimit impl view Mode.real D A.net
        publicParam seeds dealt emu dealer q) := by
  unfold sharedDealerOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact keepsT_pure _
  · dsimp only
    refine (keepsT_signLift impl _ _).bind fun answer => ?_
    refine (keepsT_lift (keepsS_sharedRuns prims K circuits settings runLimit impl view keys D A.net
      publicParam seeds dealt emu _ 1)).bind fun _ => keepsT_get_bind fun s _ => ?_
    split <;> exact keepsT_pure _
  all_goals
    dsimp only
    refine KeepsT.bind (keepsT_lift (keepsS_modify _ fun s hs => hs)) fun _ =>
      keepsT_get_bind fun s _ => ?_
    split
    · exact keepsT_signLift impl _ _
    · exact keepsT_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On a state with the keys `keys`, the signing phase reads the keys of the dealer only at an
operator with keys. -/
theorem sharedSigning_dealt_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (keys : C.Party → Option (Tsig.Keys C))
    (dealt dealt' : C.Party → Tsig.Keys C) (hdeal : ∀ i k, keys i = some k → dealt i = dealt' i)
    (emu emu' : C.Party → Option (Tsig.Keys C)) (s : RealState C A.net.State)
    (hs : KeysAre keys s) (w : W) :
    ((sharedSigning prims K circuits settings runLimit impl view false Mode.real D A publicParam
        seeds dealt emu).run s).run w =
      ((sharedSigning prims K circuits settings runLimit impl view false Mode.real D A publicParam
        seeds dealt' emu').run s).run w := by
  unfold sharedSigning
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases topHolder D s with
  | none => rfl
  | some out =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sharedDealer
    simp only [sharedLift, inWorld, StateT.run_lift, bind_assoc, pure_bind, StateT.run_bind]
    refine bind_congr fun p => ?_
    rcases p with ⟨top, w'⟩
    refine congrArg₂ (· >>= ·) ?_ (funext fun p => ?_)
    · refine eqOnT_simulateQ _ _ (fun t => ?_) (fun t => ?_) _ _ _ _ hs
      · rcases t with t | q | q
        · simp only [QueryImpl.add_apply_inl]
          intro st s w _
          rfl
        · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
          exact eqOnT_dealerOracles prims K circuits settings runLimit impl view D A publicParam
            seeds keys dealt dealt' hdeal emu emu' top q
        · simp only [QueryImpl.add_apply_inr]
          rcases q with _ | state <;> intro st s w _ <;> rfl
      · rcases t with t | q | q
        · exact keepsT_lift (keepsS_lift _)
        · exact keepsT_dealerOracles prims K circuits settings runLimit impl view keys D A
            publicParam seeds dealt emu _ q
        · rcases q with _ | state
          · exact keepsT_lift (keepsS_mapGet _)
          · exact keepsT_lift (keepsS_modify _ fun s hs => hs)
    · rw [forgeryWins_dealt_keys prims.hash.toHash publicParam seeds top dealt dealt']

end Live

/-! ## The dead runs of the top tree -/

section Dead

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem startsWithRound_treeProgram_top (i : C.Party) {σ : Type} (s : RealState C σ) :
    StartsWithRound (treeProgram prims.hash K circuits settings i (s.operators i) .top) := by
  rw [treeProgram_top]
  exact startsWithRound_bind _ _ (startsWithRound_ceremonyProgram prims K circuits settings i _)

/-- A real run of the top tree in `loggedWorld` in which an honest operator has no keys gives no
honest output. -/
theorem loggedRun_dead (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (s : RealState C net.State) (st : net.State) (i₀ : C.Party) (hi₀ : i₀ ∉ D.1)
    (hk : (s.operators i₀).keys = none) (w : LogState hs C) :
    ∀ r ∈ support ((simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net
      ([] : Record C E) (treeFuel circuits settings) st fun i =>
        (passTree prims.hash K circuits settings plainShares none i (s.operators i)
          .top).run.run)).run w),
    ∀ i, i ∉ D.1 → (r.1.2 i).output = none := by
  intro r hr
  have h1 : (r.1, r.2.1) ∈ support ((simulateQ (streamWorld prims D) (executePhaseR worldRoles D
      net ([] : Record C E) (treeFuel circuits settings) st fun i =>
        (passTree prims.hash K circuits settings plainShares none i (s.operators i)
          .top).run.run)).run w.1) := by
    rw [← withLog_run (streamWorld prims D) countedCells _ w.1 w.2, support_map]
    exact ⟨r, hr, rfl⟩
  have h2 : ((r.1.1, fun i => (r.1.2 i).output), r.2.1) ∈ support ((simulateQ (streamWorld prims D)
      (executePhase worldRoles D net (treeFuel circuits settings) st fun i =>
        treeProgram prims.hash K circuits settings i (s.operators i) .top)).run w.1) := by
    rw [treeProgram_eq_drop prims K circuits settings s.operators .top,
      executePhaseR_erase worldRoles (fun g oa => worldRoles_honest_map g oa) D net
        ([] : Record C E), simulateQ_map, StateT.run_map, support_map]
    exact ⟨_, h1, rfl⟩
  exact phase_dead_noOutput prims D net _ st _ i₀ hi₀ (by simp [treeProgram, hk])
    (fun i _ => startsWithRound_treeProgram_top prims K circuits settings i s) w.1 _ h2

/-- The keys of the operators are `keys`, and no honest operator holds a top tree. -/
def NoTop {σ : Type} (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (s : RealState C σ) : Prop :=
  KeysAre keys s ∧ ∀ i, i ∉ D.1 → (s.operators i).top = none

theorem keepsS_sharedRuns_dead (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (keys : C.Party → Option (Tsig.Keys C)) (hdead : ∃ i₀, i₀ ∉ D.1 ∧ keys i₀ = none)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    ∀ count, KeepsS (NoTop D keys) (sharedRuns prims K circuits settings runLimit
      (loggedWorld prims D) Prod.fst Mode.real D net publicParam seeds dealt emu .top count)
  | 0 => keepsS_pure _
  | count + 1 => by
    obtain ⟨i₀, hi₀, hk⟩ := hdead
    unfold sharedRuns
    refine keepsS_get_bind fun s _ => ?_
    by_cases h : mayRun runLimit D s .top
    · rw [ite_eq_left h]
      refine KeepsS.bind ?_ fun _ =>
        keepsS_sharedRuns_dead D net keys ⟨i₀, hi₀, hk⟩ publicParam seeds dealt emu count
      unfold sharedRun
      refine keepsS_get_bind fun s hs => ?_
      have hnot : ¬ s.runs .top < Mode.real.emulated .top := by simp [Mode.real]
      rw [ite_eq_right hnot]
      unfold sharedRunWith inWorld
      refine keepsS_get_bind fun s' hs' => ?_
      refine (keepsS_lift _).bind fun before => keepsS_lift_bind fun r w w' hr => ?_
      rcases r with ⟨state, steps⟩
      refine (keepsS_lift _).bind fun after => (keepsS_lift _).bind fun v =>
        keepsS_set _ ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [← hs'.1 i]
        rfl
      · have hno := loggedRun_dead prims K circuits settings D net s _ i₀ hi₀ ((hs.1 i₀).trans hk)
          w _ hr i hi
        simp [afterRun, OperatorState.keep, committed, hs'.2 i hi, hno]
    · rw [ite_eq_right h]
      exact keepsS_pure _

end Dead

/-! ## The two rests -/

section Agree

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The shared rest from the start with the keys `keys` in `loggedWorld` gives the same results
with two dealers that agree on the parameter, on the seeds and on the keys of each operator with
keys, when each honest operator has keys. -/
theorem sharedRest_dealt_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (keys : C.Party → Option (Tsig.Keys C)) (publicParam publicParam' : PublicParam)
    (seeds seeds' : C.Term → Seed) (dealt dealt' : C.Party → Tsig.Keys C)
    (emu emu' : C.Party → Option (Tsig.Keys C))
    (hlive : (∀ i, i ∉ D.1 → keys i ≠ none) →
      publicParam = publicParam' ∧ seeds = seeds' ∧ ∀ i k, keys i = some k → dealt i = dealt' i)
    (state : A.net.State) (w : LogState hs C) :
    (sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false Mode.real D
      A publicParam seeds dealt emu (startState D state keys)).run w =
      (sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false Mode.real
        D A publicParam' seeds' dealt' emu' (startState D state keys)).run w := by
  unfold sharedRest
  simp only [inWorld, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, pure_bind,
    bind_assoc]
  refine bind_congr fun v => ?_
  obtain ⟨⟨state', ok⟩, w'⟩ := v
  have hlive' : (∀ i, i ∉ D.1 → committed ok keys i ≠ none) →
      publicParam = publicParam' ∧ seeds = seeds' ∧
        ∀ i k, committed ok keys i = some k → dealt i = dealt' i := by
    cases ok
    · intro h
      obtain ⟨i, hi⟩ := exists_honest D
      exact absurd rfl (h i hi)
    · exact hlive
  dsimp only
  rw [sharedRuns_real_params prims K circuits settings runLimit (loggedWorld prims D) Prod.fst D
    A.net publicParam publicParam' seeds seeds' dealt dealt' (committed ok emu) (committed ok emu')
    .top runLimit]
  refine bind_congr_of_forall_mem_support _ fun p hp => ?_
  by_cases hl : ∀ i, i ∉ D.1 → committed ok keys i ≠ none
  · obtain ⟨rfl, rfl, hd⟩ := hlive' hl
    have hk : KeysAre (committed ok keys) p.1.2 := keepsS_sharedRuns prims K circuits settings
      runLimit (loggedWorld prims D) Prod.fst (committed ok keys) D A.net _ _ _ _ .top runLimit _ w'
      (fun i => rfl) p hp
    rw [sharedSigning_dealt_eq prims K circuits settings runLimit (loggedWorld prims D) Prod.fst D
      A publicParam seeds (committed ok keys) dealt dealt' hd (committed ok emu) (committed ok emu')
      p.1.2 hk p.2]
  · push Not at hl
    obtain ⟨i₀, hi₀, hk₀⟩ := hl
    have hn : NoTop D (committed ok keys) p.1.2 := keepsS_sharedRuns_dead prims K circuits settings
      runLimit D A.net (committed ok keys) ⟨i₀, hi₀, hk₀⟩ _ _ _ _ runLimit _ w'
      ⟨fun i => rfl, fun i _ => rfl⟩ p hp
    have htop : topHolder D p.1.2 = none := by
      unfold topHolder
      rw [List.find?_eq_none.2 fun i _ => by by_cases hi : i ∈ D.1 <;> simp [hi, hn.2 i]]
    unfold sharedSigning
    simp only [StateT.run_bind, StateT.run_get, pure_bind, htop]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys of the key generation of PRAWNS are `dealtKeys`. -/
theorem prawnsKeyGen_dealt (b : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C))
    (hb : b ∈ support (prawnsKeyGen (C := C))) :
    ∃ pairKeys, b.2.2 = Dkg.dealtKeys b.1 b.2.1 pairKeys := by
  unfold prawnsKeyGen at hb
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨_, -, _, -, pairKeys, -, rfl⟩ := hb
  exact ⟨fun p => Tsig.lanes4 (pairKeys p), rfl⟩

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The keys of the dealer are `dealtKeys` on each result of `worldSeedGen`. -/
theorem worldSeedGen_dealt (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (r : net.State × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) ×
      (C.Party → Option (Tsig.Keys C)))
    (hr : r ∈ support (worldSeedGen prims D net)) :
    ∃ pairKeys, r.2.2.2.1 = Dkg.dealtKeys r.2.1 r.2.2.1 pairKeys := by
  unfold worldSeedGen at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨a, -, b, hb, parts, -, steps, -, c, -, high, -, -, -, -, -, -, -, d, -, rfl⟩ := hr
  have hb' : b ∈ support (prawnsKeyGen (C := C)) := by
    have h := support_simulateQ_subset _ _ hb
    rwa [support_liftComp] at h
  exact prawnsKeyGen_dealt b hb'

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When each honest operator holds the keys of the dealer, the parameter and the seeds of the game
are the ones of the dealer. -/
theorem game_of_dealt (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (emu : C.Party → Option (Tsig.Keys C))
    (hlive : ∀ i, i ∉ D.1 →
      ((emu i).map fun _ => Dkg.dealtKeys publicParam seeds pairKeys i) ≠ none) :
    gameParam D (fun i => (emu i).map fun _ => Dkg.dealtKeys publicParam seeds pairKeys i) =
        publicParam ∧
      gameSeeds D (fun i => (emu i).map fun _ => Dkg.dealtKeys publicParam seeds pairKeys i) =
        seeds := by
  constructor
  · unfold gameParam
    split
    · rename_i i hi
      have h := List.find?_some hi
      simp only [decide_eq_true_eq] at h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.2
      dsimp only
      rw [hk]
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨_, -, rfl⟩ := hk
      rfl
    · rename_i hnone
      obtain ⟨j, hj⟩ := exists_honest D
      rw [List.find?_eq_none] at hnone
      exact absurd (hnone j (by simp [Committee.parties]))
        (by simpa [hj, Option.isSome_iff_ne_none] using hlive j hj)
  · funext T
    unfold gameSeeds
    split
    · rename_i i hi
      have h := List.find?_some hi
      simp only [decide_eq_true_eq] at h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.2.2
      dsimp only
      rw [hk]
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨_, -, rfl⟩ := hk
      simp [Dkg.dealtKeys, h.1]
    · rename_i hnone
      obtain ⟨j, hjT, hj⟩ := exists_honest_holder D T
      rw [List.find?_eq_none] at hnone
      exact absurd (hnone j (by simp [Committee.parties]))
        (by simpa [hjT, hj, Option.isSome_iff_ne_none] using hlive j hj)

/-- On each result of `worldSeedGen`, the rest on the keys of the dealer and the rest with the
data of the dealer give a clean win with one probability. -/
theorem sharedDealtAgree_holds (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    ∀ z ∈ support ((simulateQ (loggedWorld prims D) (worldSeedGen prims D A.net)).run
        ((∅, ∅), [])),
      Pr{let r ← (sharedRestOf prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          false D A z.1.1 fun i => (z.1.2.2.2.2 i).map fun _ => z.1.2.2.2.1 i).run' z.2}[
            Clean r] =
        Pr{let r ← (sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          false Mode.real D A z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2
            (startState D z.1.1 fun i => (z.1.2.2.2.2 i).map fun _ => z.1.2.2.2.1 i)).run'
              z.2}[Clean r] := by
  intro z hz
  have hsupp : z.1 ∈ support (worldSeedGen prims D A.net) :=
    OracleComp.support_simulateQ_run'_subset (loggedWorld prims D) _ ((∅, ∅), []) (by
      rw [StateT.run'_eq, support_map]
      exact ⟨z, hz, rfl⟩)
  obtain ⟨pairKeys, hdealt⟩ := worldSeedGen_dealt prims D A.net z.1 hsupp
  unfold sharedRestOf
  rw [StateT.run'_eq, StateT.run'_eq, sharedRest_dealt_eq prims K circuits settings runLimit D A _ _
    z.1.2.1 _ z.1.2.2.1 _ z.1.2.2.2.1 _ z.1.2.2.2.2 (fun hl => ?_)]
  have hg := game_of_dealt D z.1.2.1 z.1.2.2.1 pairKeys z.1.2.2.2.2 (by rw [← hdealt]; exact hl)
  rw [← hdealt] at hg
  refine ⟨hg.1, hg.2, fun i k hk => ?_⟩
  show ((z.1.2.2.2.2 i).map fun _ => z.1.2.2.2.1 i).getD noKeys = z.1.2.2.2.1 i
  rcases h : z.1.2.2.2.2 i with _ | e
  · simp [h] at hk
  · rfl

end Agree

end ThresholdLeanXmssSecurity.DkgSecurityProof
