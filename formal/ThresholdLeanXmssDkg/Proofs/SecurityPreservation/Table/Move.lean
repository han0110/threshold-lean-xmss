module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Dealer
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Forger
public import ThresholdLeanXmssDkg.Proofs.Correctness.Readiness
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The dealer moves to the start of `dealtGame`

`dealerFirstGame` is `dealtGame` with each run emulated, where the keys of the dealer are sampled
first and the top tree of the dealer is computed right after them. `dealtGame` computes that top
tree at the start of its first emulated run. `dealerFirst_eq` shows that the two games have the same
law, by lazy sampling (`worldRun_safe_swap`) and a replay of the top tree.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-! ## No programming query off the setup cells -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    AllQueriesSatisfy (free oa) (NoOuterProgram prims) :=
  AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) oa)
    fun t _ => (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inr t) _).2 trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_adversary {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    AllQueriesSatisfy (worldRoles.adversary oa) (NoOuterProgram prims) := by
  change AllQueriesSatisfy (counted (ofLocal oa)) _
  refine AllQueriesSatisfy.simulateQ (P := fun t => ∀ x, t ≠ .inr x) ?_ fun t ht => ?_
  · exact AllQueriesSatisfy.simulateQ
      (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) oa)
      fun t _ => (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · rcases t with t | x
    · exact (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inl (.inl t)) _).2
        trivial
    · exact absurd rfl (ht x)

section Network

variable {κ : Type} {G : OracleSpec κ} {α : Type} (D : C.Coalition)
  (A : NetAdversary (RoSpec hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_startSteps (program : C.Party → PartyM (RoSpec hs C) C E G α) :
    AllQueriesSatisfy (startSteps worldRoles D program) (NoOuterProgram prims) :=
  relate_startSteps (RoM := worldRoles) (RoN := worldRoles)
    (fun x (_ : OracleComp (WorldSpec (RoSpec hs C)) _) => AllQueriesSatisfy x (NoOuterProgram prims))
    (fun _ => allQueriesSatisfy_pure _ _) (fun hx hf => allQueriesSatisfy_bind hx hf)
    (fun oa => noOuter_free prims oa) D program

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_stepRound (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E G α) :
    AllQueriesSatisfy (stepRound worldRoles D A state steps) (NoOuterProgram prims) :=
  relate_stepRound (RoM := worldRoles) (RoN := worldRoles)
    (fun x (_ : OracleComp (WorldSpec (RoSpec hs C)) _) => AllQueriesSatisfy x (NoOuterProgram prims))
    (fun _ => allQueriesSatisfy_pure _ _) (fun hx hf => allQueriesSatisfy_bind hx hf)
    (fun oa => noOuter_adversary prims oa) (fun oa => noOuter_free prims oa) D A state steps

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_executeRounds (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E G α) :
    AllQueriesSatisfy (executeRounds worldRoles D A fuel state steps) (NoOuterProgram prims) :=
  relate_executeRounds (RoM := worldRoles) (RoN := worldRoles)
    (fun x (_ : OracleComp (WorldSpec (RoSpec hs C)) _) => AllQueriesSatisfy x (NoOuterProgram prims))
    (fun _ => allQueriesSatisfy_pure _ _) (fun hx hf => allQueriesSatisfy_bind hx hf)
    (fun oa => noOuter_adversary prims oa) (fun oa => noOuter_free prims oa) D A fuel state steps

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_voteRound (state : A.State)
    (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)) :
    AllQueriesSatisfy (voteRound worldRoles D A state vote) (NoOuterProgram prims) :=
  relate_voteRound (RoM := worldRoles) (RoN := worldRoles)
    (fun x (_ : OracleComp (WorldSpec (RoSpec hs C)) _) => AllQueriesSatisfy x (NoOuterProgram prims))
    (fun _ => allQueriesSatisfy_pure _ _) (fun hx hf => allQueriesSatisfy_bind hx hf)
    (fun oa => noOuter_adversary prims oa) (fun oa => noOuter_free prims oa) D A state vote

end Network

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_of_map {α β : Type} (f : α → β) {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : AllQueriesSatisfy (f <$> oa) (NoOuterProgram prims)) :
    AllQueriesSatisfy oa (NoOuterProgram prims) :=
  (allQueriesSatisfy_def _ _).2 ((isQueryBound_map_iff _ _ _ _ _).1 ((allQueriesSatisfy_def _ _).1 h))

theorem noOuter_observedStepRound (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State) {α : Type} (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    AllQueriesSatisfy (stepRound observedRoles D A state steps).run (NoOuterProgram prims) := by
  refine noOuter_of_map prims Prod.fst ?_
  change AllQueriesSatisfy (seedGenEraseLog _) _
  rw [seedGenEraseLog_stepRound]
  exact noOuter_stepRound prims D A state steps

theorem noOuter_observedExecuteRounds (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (state : A.State) {α : Type} (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    AllQueriesSatisfy (executeRounds observedRoles D A fuel state steps).run
      (NoOuterProgram prims) := by
  refine noOuter_of_map prims Prod.fst ?_
  change AllQueriesSatisfy (seedGenEraseLog _) _
  rw [seedGenEraseLog_executeRounds]
  exact noOuter_executeRounds prims D A fuel state steps

theorem noOuter_observe {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    AllQueriesSatisfy (observe oa) (NoOuterProgram prims) := by
  refine noOuter_of_map prims Prod.fst ?_
  rw [fst_observe]
  exact noOuter_adversary prims oa

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noOuter_programSeed (q : SetupQuery C) (value : Seed) :
    AllQueriesSatisfy (programSeed prims q value) (NoOuterProgram prims) := by
  unfold programSeed program counted
  refine AllQueriesSatisfy.simulateQ (P := fun t => ∀ x, t = .inr x →
      ∃ q', x.1 = .inl (prims.setupCell q')) ?_ fun t ht => ?_
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx; exact ⟨q, rfl⟩
  · rcases t with t | x
    · exact (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inl (.inl t)) _).2
        trivial
    · obtain ⟨q', hq'⟩ := ht x rfl
      obtain ⟨c, v⟩ := x
      simp only at hq'
      subst hq'
      exact (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inl (.inr _)) _).2
        (by simp [NoOuterProgram, isSetupCell])

/-! ## The top tree of the dealer and its replay -/

/-- The hash calls of the signing as computations of `H` and `PRG`. -/
def roHash : Tsig.Hash C (OracleComp (RoSpec hs C)) where
  lanes x := prims.lanesDecode x <$> query (spec := RoSpec hs C) (.inl (prims.lanesCell x))
  prf seed x := prims.prfDecode seed x <$> query (spec := RoSpec hs C) (.inl (prims.prfCell seed x))
  mask key x message J := prims.maskDecode key x message J <$>
    query (spec := RoSpec hs C) (.inl (prims.maskCell key x message J))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapHash_roHash :
    mapHash (fun oa => liftComp oa (LocalSpec hs C)) (roHash prims) = prims.hash.toHash := by
  simp only [mapHash, roHash, Primitives.hash, prgHash, prims.lanes_eq, prims.prf_eq,
    prims.mask_eq]
  congr

/-- The top tree of the dealer on the free copy. -/
def dealerTop (publicParam : PublicParam) (seeds : C.Term → Seed) :
    OracleComp (WorldSpec (RoSpec hs C)) Tsig.TopTree :=
  free (liftComp (Tsig.topTree (roHash prims) publicParam seeds) (LocalSpec hs C))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_topTree (publicParam : PublicParam) (seeds : C.Term → Seed) :
    free (Tsig.topTree prims.hash.toHash publicParam seeds) = dealerTop prims publicParam seeds := by
  rw [← mapHash_roHash, ← ThresholdLeanXmss.Reduction.MapMonad.topTree_map_monad
    (m := OracleComp (RoSpec hs C)) (m' := OracleComp (LocalSpec hs C))
    (fun oa => liftComp oa (LocalSpec hs C)) (fun b => by simp) (fun x f => by simp)]
  rfl

/-- A run of a computation of `H` and `PRG` on the free copy, from each world above the end of an
earlier run, gives the result of that run. -/
theorem freeRun_replay_eq (D : C.Coalition) {α : Type} (oa : OracleComp (RoSpec hs C) α) :
    ∀ w, ∀ z ∈ support (freeRun prims D oa w), ∀ w', z.2 ≤ w' →
      freeRun prims D oa w' = pure (z.1, w') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz w' _
    simp [freeRun] at hz ⊢
    subst hz
    rfl
  | query_bind t k ih =>
    intro w z hz w' hle
    rw [freeRun_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [freeRun_bind]
    erw [freeRun_query] at hx ⊢
    have hxz : x.2 ≤ z.2 := simulateQ_le prims D _ x.2 z hz
    rw [streamWorld_replay prims D t w x hx w' (hxz.trans hle), pure_bind]
    exact ih x.1 x.2 z hz w' hle

/-- The top tree of the dealer, run two times, is one run. -/
theorem worldRun_dealerTop_dup (D : C.Coalition) (publicParam : PublicParam)
    (seeds : C.Term → Seed) {β : Type}
    (k : Tsig.TopTree → OracleComp (WorldSpec (RoSpec hs C)) β) :
    WorldRun (streamWorld prims D)
      (do let _ ← dealerTop prims publicParam seeds; dealerTop prims publicParam seeds >>= k)
      (dealerTop prims publicParam seeds >>= k) := by
  intro w
  have hrun : ∀ (w : StreamState hs C) {γ : Type}
      (g : Tsig.TopTree → OracleComp (WorldSpec (RoSpec hs C)) γ),
      (simulateQ (streamWorld prims D) (dealerTop prims publicParam seeds >>= g)).run w =
        freeRun prims D (Tsig.topTree (roHash prims) publicParam seeds) w >>= fun z =>
          (simulateQ (streamWorld prims D) (g z.1)).run z.2 := by
    intro w γ g
    simp only [dealerTop, simulateQ_bind, StateT.run_bind, freeRun]
  rw [hrun]
  simp only [simulateQ_bind, StateT.run_bind]
  rw [show (simulateQ (streamWorld prims D) (dealerTop prims publicParam seeds)).run w =
    freeRun prims D (Tsig.topTree (roHash prims) publicParam seeds) w from rfl]
  refine (EvalDistEq.of_eq (bind_congr_of_forall_mem_support _ fun z hz => ?_))
  rw [show (simulateQ (streamWorld prims D) (dealerTop prims publicParam seeds)).run z.2 =
    freeRun prims D (Tsig.topTree (roHash prims) publicParam seeds) z.2 from rfl,
    freeRun_replay_eq prims D _ w z hz z.2 le_rfl, pure_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem dealerTop_safe (publicParam : PublicParam) (seeds : C.Term → Seed) :
    AllQueriesSatisfy (dealerTop prims publicParam seeds) (WorldSafe prims) := by
  rw [← free_topTree]
  exact free_safe prims (topTree_safe_prims prims publicParam seeds)

/-! ## The games -/

section Games

variable [Field E] [Algebra Bit E]

/-- `worldSeedGen` after the start of the adversary and the keys of the dealer. -/
def seedGenTail (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) :
    OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option (Tsig.Keys C))) := do
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps worldRoles D fun i =>
    (seedGenWith prims.hash i (parts i) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let ((state, steps, sent), calls) ← (stepRound observedRoles D net state steps).run
  let log := early ++ calls
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (extractReveal prims .seedGen log sent j i) i j
    else parts j
  let high ← free (liftComp ($ᵗ Seed) _)
  let _ ← programSeed prims (.derive .seedGen .parameter (C.parties.map fun j =>
    (view (seedGenFirstHonest D Finset.univ) j).parameter)) (seedGenFullParameter high publicParam)
  let _ ← C.terms.mapM fun T => match (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T) with
    | some j =>
      programSeed prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (seedGenFirstHonest D (C.holders T)) k).term T)) ((dealt j).seed T)
    | none => pure true
  let _ ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      programSeed prims (.derive .seedGen .pair
        [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((dealt j).pairKey i)
    else pure true
  let ((state, keys), _) ← (executeRounds observedRoles D net (setupRounds - 1) state steps).run
  pure (state, keys)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] in
theorem worldSeedGen_eq (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    worldSeedGen prims D net = (do
      let (state, early) ← observe net.start
      let (publicParam, seeds, dealt) ← free (liftComp (prawnsKeyGen (C := C)) _)
      let (state, keys) ← seedGenTail prims D net state early publicParam dealt
      pure (state, publicParam, seeds, dealt, keys)) := by
  simp only [worldSeedGen, seedGenTail, bind_assoc, pure_bind]
  rfl

omit [Field E] [Algebra Bit E] in
theorem noOuter_seedGenTail (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) :
    AllQueriesSatisfy (seedGenTail prims D net state early publicParam dealt)
      (NoOuterProgram prims) := by
  unfold seedGenTail
  refine allQueriesSatisfy_bind (noOuter_free prims _) fun parts => ?_
  refine allQueriesSatisfy_bind (noOuter_startSteps prims D _) fun steps => ?_
  refine allQueriesSatisfy_bind (noOuter_observedStepRound prims D net state steps) fun r => ?_
  obtain ⟨⟨state', steps', sent⟩, calls⟩ := r
  refine allQueriesSatisfy_bind (noOuter_free prims _) fun high => ?_
  refine allQueriesSatisfy_bind (noOuter_programSeed prims _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun T => ?_) _) fun _ => ?_
  · split
    · exact noOuter_programSeed prims _ _
    · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
    (fun j => ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun i => ?_) _) _) fun _ => ?_
  · split
    · exact noOuter_programSeed prims _ _
    · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind (noOuter_observedExecuteRounds prims D net _ _ _) fun r => ?_
  exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem worldDealer_run {σ : Type} (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (s : RealState C σ) :
    (worldDealer prims (σ := σ) publicParam seeds dealt).run s =
      (fun top => (dealtWith prims.hash.toHash publicParam seeds dealt top, s)) <$>
        dealerTop prims publicParam seeds := by
  rw [← free_topTree]
  simp [worldDealer, realLift, StateT.run_lift]

/-- The keys of the honest operators in `dealtGame`. -/
def keysOf (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) :
    C.Party → Option (Tsig.Keys C) :=
  fun i => (emu i).map fun _ => dealt i

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With a positive run limit and each run emulated, the rest of `dealtGame` starts with the vote of
the seed generation and then the top tree of the dealer. -/
theorem secRest_start (hrun : 0 < runLimit) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (state : A.net.State) :
    ∃ k : A.net.State × Bool → Tsig.TopTree → OracleComp (WorldSpec (RoSpec hs C)) Bool,
      (secRest prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A publicParam seeds
          dealt emu).run' (startState D state (keysOf dealt emu)) =
        voteRound worldRoles D A.net state (fun i => (keysOf dealt emu i).map fun k =>
          prims.hash.voteSeed k.publicParam) >>= fun v =>
          dealerTop prims publicParam seeds >>= k v := by
  obtain ⟨n, rfl⟩ : ∃ n, runLimit = n + 1 := ⟨runLimit - 1, by omega⟩
  obtain ⟨i, hi⟩ := exists_honest D
  have hmay : ∀ (state' : A.net.State) (ok : Bool),
      mayRun (n + 1) D (votedStart D (startState D state (keysOf dealt emu)) state' ok) .top :=
    fun _ _ => ⟨by simp [votedStart, startState], i, hi, rfl⟩
  have hlt : ∀ (state' : A.net.State) (ok : Bool),
      (votedStart D (startState D state (keysOf dealt emu)) state' ok).runs .top < n + 1 := by
    simp [votedStart, startState]
  simp only [secRest, secRuns, StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_set, pure_bind, hmay, ite_true, secRun, hlt, worldDealer_run, bind_map_left,
    bind_assoc, map_bind]
  exact ⟨_, rfl⟩

/-- The rest of `dealtGame` after the start of the adversary and the keys of the dealer. -/
def dealtTail (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (o : A.net.State × CallLog hs)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  seedGenTail prims D A.net o.1 o.2 r.1 r.2.2 >>= fun te =>
    (secRest prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A r.1 r.2.1 r.2.2
      te.2).run' (startState D te.1 (keysOf r.2.2 te.2))

/-- `dealtGame` with each run emulated, with the keys and the top tree of the dealer first. -/
def dealerFirstGame (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let r ← free (liftComp (prawnsKeyGen (C := C)) (LocalSpec hs C))
  let _ ← dealerTop prims r.1 r.2.1
  let o ← observe A.net.start
  dealtTail prims K circuits settings runLimit D A o r

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem dealtGame_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    dealtGame prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A = (do
      let o ← observe A.net.start
      let r ← free (liftComp (prawnsKeyGen (C := C)) (LocalSpec hs C))
      dealtTail prims K circuits settings runLimit D A o r) := by
  simp only [dealtGame, dealtRun, worldSeedGen_eq, dealtTail, map_bind, bind_assoc,
    pure_bind, map_pure, bind_pure]
  rfl

/-- The move of the dealer to the start, for a positive run limit. -/
theorem dealerFirst_worldRun (hrun : 0 < runLimit) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    WorldRun (streamWorld prims D)
      (dealtGame prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A)
      (dealerFirstGame prims K circuits settings runLimit D A) := by
  rw [dealtGame_eq]
  refine WorldRun.trans (fun s => (worldRun_safe_swap prims D
    (free_safe prims (liftComp_safe prims _)) (noOuter_observe prims A.net.start) _ s).symm) ?_
  refine WorldRun.bind_right _ _ fun r => ?_
  obtain ⟨publicParam, seeds, dealt⟩ := r
  have hY : AllQueriesSatisfy (do
      let te ← (do
        let o ← observe A.net.start
        seedGenTail prims D A.net o.1 o.2 publicParam dealt)
      let v ← voteRound worldRoles D A.net te.1 fun i => (keysOf dealt te.2 i).map fun k =>
        prims.hash.voteSeed k.publicParam
      pure (te, v)) (NoOuterProgram prims) :=
    allQueriesSatisfy_bind (allQueriesSatisfy_bind (noOuter_observe prims _) fun o =>
      noOuter_seedGenTail prims D A.net o.1 o.2 publicParam dealt) fun te =>
      allQueriesSatisfy_bind (noOuter_voteRound prims D A.net _ _) fun _ =>
        allQueriesSatisfy_pure _ _
  have hk := fun te : A.net.State × (C.Party → Option (Tsig.Keys C)) =>
    secRest_start prims K circuits settings runLimit hrun D A publicParam seeds dealt te.2 te.1
  choose k hk using hk
  have eL : (do
      let o ← observe A.net.start
      dealtTail prims K circuits settings runLimit D A o (publicParam, seeds, dealt)) =
      (do
        let tv ← (do
          let te ← (do
            let o ← observe A.net.start
            seedGenTail prims D A.net o.1 o.2 publicParam dealt)
          let v ← voteRound worldRoles D A.net te.1 fun i => (keysOf dealt te.2 i).map fun k =>
            prims.hash.voteSeed k.publicParam
          pure (te, v))
        let a ← dealerTop prims publicParam seeds
        k tv.1 tv.2 a) := by
    simp only [dealtTail, hk, bind_assoc, pure_bind]
  show WorldRun _ _ (do
      let _ ← dealerTop prims publicParam seeds
      let o ← observe A.net.start
      dealtTail prims K circuits settings runLimit D A o (publicParam, seeds, dealt))
  rw [eL]
  have hswap := worldRun_safe_swap prims D (dealerTop_safe prims publicParam seeds) hY
    (fun a tv => k tv.1 tv.2 a)
  exact WorldRun.trans (fun s => (hswap s).symm)
    (WorldRun.trans (fun s => (worldRun_dealerTop_dup prims D publicParam seeds _ s).symm)
      (WorldRun.bind_right _ _ fun _ => hswap))

/-- `dealtGame` with each run emulated and `dealerFirstGame` win with the same probability, for a
positive run limit. -/
theorem dealerFirst_eq (hrun : 0 < runLimit) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    streamAccepts prims D (dealtGame prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A) =
      streamAccepts prims D (dealerFirstGame prims K circuits settings runLimit D A) := by
  unfold streamAccepts
  rw [((dealerFirst_worldRun prims K circuits settings runLimit hrun D A) (∅, ∅)).prEvent_eq]

end Games

end ThresholdLeanXmssSecurity.DkgSecurityProof
