
module

public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenFinish
public import ThresholdLeanXmssDkg.Proofs.Mpc.Coupling
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckSecurity

/-!
# The known half of the setup security

This module bounds `SetupKnownMismatch`, the known-half hypothesis of
`setupSecurityDistance_of_known`. A mismatch is a failed programming, a missed extraction or an
echo collision. The last two are a collision of two compared cells, with the birthday bound
`(q + n²)² / 2^257`, or a fresh opening at `2^-256`. The total fits in half of `setupHashError`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open scoped ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Overlay

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- The hybrid dealing agrees with the dealer on every exposed coordinate, so the overlay of the
dealer's hidden coordinates gives the dealer's keys. -/
theorem setupHiddenOverlay_hybrid (phase : Phase) (D : C.Coalition) (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C)
    (parameter : PublicParam) (seeds : C.Term → Seed) (pairs : C.Pair → Seed)
    (i : C.Party) (hi : i ∉ D.1) :
    seedGenHiddenOverlay D i (dealtKeys parameter (setupHybridSeeds prims phase D h parts seeds)
      (setupHybridPairs prims phase D h parts pairs) i) (dealtKeys parameter seeds pairs i) =
      dealtKeys parameter seeds pairs i := by
  unfold seedGenHiddenOverlay dealtKeys setupHybridSeeds setupHybridPairs
  congr 1
  · funext T
    split_ifs <;> simp_all
  · funext j
    by_cases hj : j = i
    · simp [hj]
    · simp only [dite_eq_right hj]
      split_ifs with h1 h2
      · exfalso
        rcases h1 with h1 | h1
        · exact hi h1
        · unfold Committee.pairOf at h2
          split_ifs at h2 <;> simp_all
      · rfl
      · rfl

end Overlay

section Trace

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- The simulator's programming block on the dealt keys, with the conjunction of its results. -/
def setupProgramOk (phase : Phase) (D : C.Coalition) (parts : C.Party → Parts C) (log : CallLog hs)
    (sent : C.Party → Mail C E) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (high : Seed) : OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let view := setupProgramView prims phase D parts log sent
  let b ← programParameter prims phase (.derive phase .parameter
    (C.parties.map fun j => (view (seedGenFirstHonest D Finset.univ) j).parameter))
    (seedGenFullParameter high parameter)
  let bs ← (seedGenKnownCoordinates D).mapM fun T => programSeed prims (setupTermProgrammingInput phase D view T) (seeds T)
  let cs ← (seedGenCrossCoordinates D).mapM fun p => programSeed prims (setupPairProgrammingInput phase D view p) (pairs p)
  pure (b && bs.all id && cs.all id)

/-- The last two rounds, with the corrupt reveals and the honest echo data. -/
def setupPostTraced (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (state : A.State)
    (parts : C.Party → Parts C) (committed : C.Party → Mail C E) :
    OracleComp (LocalSpec hs C) (A.State × (C.Party → Mail C E) × (C.Party → Option (SeedGenEchoData C)) ×
      (C.Party → Option (Tsig.Keys C))) :=
  if ∀ i, i ∉ D.1 → (C.parties.any fun j => Msg.isAbort (committed i j)) = true then
    pure (state, fun _ _ => none, fun _ => none, fun _ => none)
  else do
    let (st, sent) ← A.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
      (setupRevealSteps prims phase D parts committed i).outbox c else none
    let data ← setupRevealComputations prims phase D parts committed sent
    let r ← setupFinishLocal phase D A st data
    pure (r.1, sent, data, r.2)

theorem setupPostTraced_proj (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (state : A.State)
    (parts : C.Party → Parts C) (committed : C.Party → Mail C E) :
    (fun r => (r.1, r.2.2.2)) <$> setupPostTraced prims (phase := phase) D A state parts committed =
      setupPostCommitLocal prims phase D A state parts committed := by
  unfold setupPostTraced setupPostCommitLocal
  split_ifs
  · simp
  · simp only [map_bind, map_pure]
    refine bind_congr fun r => bind_congr fun data => ?_
    simp

/-- The transcript of the simulator's run that the bad events read. -/
structure SeedGenKnownTrace (hs : OracleSpec ι) (C : Committee) (E σ : Type) where
  parameter : PublicParam
  seeds : C.Term → Seed
  pairs : C.Pair → Seed
  parts : C.Party → Parts C
  log : CallLog hs
  sent : C.Party → Mail C E
  commitments : C.Party → List Seed
  ok : Bool
  state : σ
  revealSent : C.Party → Mail C E
  data : C.Party → Option (SeedGenEchoData C)
  outputs : C.Party → Option (Tsig.Keys C)

/-- The common game in normal form, with its transcript. -/
def setupKnownGame (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (_x : C.Party → Unit) :
    OracleComp (WorldSpec (RoSpec hs C)) (SeedGenKnownTrace hs C E A.State) := do
  let (state, log) ← observe (A.start)
  let (parameter, seeds, pairs) ← free (liftComp (setupDealerSamples phase (C := C)) (LocalSpec hs C))
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C)))
    (LocalSpec hs C))
  let commitments ← free (setupInitialCommitments prims phase D parts)
  let ((st, sent), calls) ← observe (A.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
    commitOutbox i (commitments i) c else none)
  let high ← free (liftComp (setupHighSample phase) (LocalSpec hs C))
  let ok ← setupProgramOk prims (phase := phase) D parts (log ++ calls) sent parameter seeds pairs high
  let r ← free (setupPostTraced prims (phase := phase) D A st parts (setupCommitInbox prims phase D parts commitments sent))
  pure ⟨parameter, seeds, pairs, parts, log ++ calls, sent, commitments, ok, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

/-- The output of the common game. -/
def SeedGenKnownTrace.result {σ : Type} (r : SeedGenKnownTrace hs C E σ) :
    σ × (C.Party → Option (Tsig.Keys C)) × (C.Party → Tsig.Keys C) :=
  (r.state, r.outputs, dealtKeys r.parameter r.seeds r.pairs)

/-- A programming attempt fails. -/
def SeedGenProgramFail {σ : Type} (r : SeedGenKnownTrace hs C E σ) : Prop := r.ok = false

/-- An honest operator that reaches the echo has a corrupt opening that the extraction misses. -/
def SetupExtractFail (phase : Phase) (D : C.Coalition) {σ : Type} (r : SeedGenKnownTrace hs C E σ) : Prop :=
  ∃ i, i ∉ D.1 ∧ (r.data i).isSome ∧ ∃ j, j ∈ D.1 ∧
    extractReveal prims phase r.log r.sent j i ≠
      Msg.hashesOf (setupRevealInbox prims phase D r.parts (setupCommitInbox prims phase D r.parts r.commitments r.sent) r.revealSent i j)

/-- Two honest operators that reach the echo send equal shared-key hashes of distinct inputs. -/
def SetupEchoCollision (phase : Phase) (D : C.Coalition) {σ : Type} (r : SeedGenKnownTrace hs C E σ) : Prop :=
  ∃ i j ki si kj sj, i ∉ D.1 ∧ j ∉ D.1 ∧ r.data i = some (ki, si) ∧ r.data j = some (kj, sj) ∧
    si.getD j.val zeroSeed = sj.getD i.val zeroSeed ∧
    SetupQuery.sharedKeys (C := C) phase ((sharedTerms i j).map ki.2.1) ≠
      SetupQuery.sharedKeys phase ((sharedTerms j i).map kj.2.1)

end Trace

section Expand

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

theorem seedGenKnown_simulateQ_bind_left {α β : Type} {a b : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : simulateQ (prims.worldAnswer) a = simulateQ (prims.worldAnswer) b) (k : α → OracleComp (WorldSpec (RoSpec hs C)) β) :
    simulateQ (prims.worldAnswer) (a >>= k) = simulateQ (prims.worldAnswer) (b >>= k) := by
  rw [simulateQ_bind, simulateQ_bind, h]

theorem seedGenKnown_simulateQ_bind_right {α β : Type} {a : OracleComp (WorldSpec (RoSpec hs C)) α}
    {k l : α → OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : ∀ x, simulateQ (prims.worldAnswer) (k x) = simulateQ (prims.worldAnswer) (l x)) :
    simulateQ (prims.worldAnswer) (a >>= k) = simulateQ (prims.worldAnswer) (a >>= l) := by
  rw [simulateQ_bind, simulateQ_bind]
  exact bind_congr h

theorem simulateQ_world_startSteps_setup (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C) :
    simulateQ (prims.worldAnswer)
        (startSteps worldRoles D fun i => (setupWith prims phase i (parts i) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) =
      simulateQ (prims.worldAnswer) (setupInitialSteps prims phase D parts <$> free (setupInitialCommitments prims phase D parts)) := by
  rw [simulateQ_startSteps_real, seedGenMapRoles_world, ← simulateQ_startSteps_real, startSteps_setupWith,
    simulateQ_map, simulateQ_map, simulateQ_free]

theorem simulateQ_world_post_setup (phase : Phase) (prims : Primitives hs C) {β : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State) (parts : C.Party → Parts C) (committed : C.Party → Mail C E)
    (f : A.State × (C.Party → Option (Tsig.Keys C)) → β) :
    simulateQ (prims.worldAnswer)
        ((executeRounds observedRoles D A (setupRounds - 1) state
          (setupRevealSteps prims phase D parts committed)).run >>= fun r => pure (f r.1)) =
      simulateQ (prims.worldAnswer)
        (free (setupPostTraced prims (phase := phase) D A state parts committed) >>= fun r => pure (f (r.1, r.2.2.2))) := by
  have hl : ((executeRounds observedRoles D A (setupRounds - 1) state
      (setupRevealSteps prims phase D parts committed)).run >>= fun r => pure (f r.1)) =
      seedGenEraseLog (executeRounds observedRoles D A (setupRounds - 1) state
        (setupRevealSteps prims phase D parts committed)) >>= fun r => pure (f r) := by
    simp [seedGenEraseLog]
  rw [hl, seedGenEraseLog_executeRounds, simulateQ_bind, simulateQ_world_executeRounds, simulateQ_bind,
    simulateQ_free]
  change simulateQ (prims.localAnswer) (executeRounds ThresholdLeanXmss.Dkg.publicRoles D A 2 state
    (setupRevealSteps prims phase D parts committed)) >>= _ = _
  rw [executeRounds_setupRevealSteps_two, ← setupPostTraced_proj, simulateQ_map, bind_map_left]

theorem simulateQ_setupCommonGame_known (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) :
    simulateQ (prims.worldAnswer) (setupCommonGame prims phase D A x) =
      simulateQ (prims.worldAnswer) (SeedGenKnownTrace.result <$> setupKnownGame prims (phase := phase) D A x) := by
  unfold setupCommonGame setupEmulation setupKnownGame setupSimulatorStart
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  refine seedGenKnown_simulateQ_bind_right prims fun a => ?_
  refine seedGenKnown_simulateQ_bind_right prims fun d => ?_
  obtain ⟨parameter, seeds, pairs⟩ := d
  dsimp only
  refine seedGenKnown_simulateQ_bind_right prims fun parts => ?_
  rw [seedGenKnown_simulateQ_bind_left prims (simulateQ_world_startSteps_setup (phase := phase) prims D parts), bind_map_left]
  refine seedGenKnown_simulateQ_bind_right prims fun commitments => ?_
  rw [stepRound_setupInitialSteps_observed]
  simp only [observedRoles, WriterT.run_bind, WriterT.run_pure, map_pure, pure_bind, bind_assoc,
    show (∅ : CallLog hs) = [] from rfl, List.append_nil, WriterT.run_mk]
  refine seedGenKnown_simulateQ_bind_right prims fun r => ?_
  refine seedGenKnown_simulateQ_bind_right prims fun high => ?_
  rw [setupProgramBlock_dealt]
  simp only [setupProgramOk, bind_assoc, pure_bind]
  refine seedGenKnown_simulateQ_bind_right prims fun b => ?_
  refine seedGenKnown_simulateQ_bind_right prims fun bs => ?_
  refine seedGenKnown_simulateQ_bind_right prims fun cs => ?_
  exact simulateQ_world_post_setup (phase := phase) prims D A r.1.1 parts _ fun p => (p.1, p.2, dealtKeys parameter seeds pairs)

end Expand

section Support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

theorem seedGenProgramAnswer_support (x : (t : ι) × hs.Range t) (s : hs.QueryCache)
    (z : Bool × hs.QueryCache) (hz : z ∈ support ((Dkg.programAnswer prims.fixed x).run s)) :
    (NoMpc prims s → NoMpc prims z.2) ∧ (z.1 = true → z.2 x.1 = some x.2) := by
  simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz with h
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨id, fun h => by cases h⟩
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun hn y hy => ?_, fun _ => by simp⟩
    have hne : y ≠ x.1 := fun he => h (Or.inl (he ▸ hy))
    simp [QueryCache.cacheQuery_of_ne _ _ hne, hn y hy]

theorem seedGenWorldAnswer_noMpc (t : (WorldSpec (RoSpec hs C)).Domain) (s : hs.QueryCache)
    (z : (WorldSpec (RoSpec hs C)).Range t × hs.QueryCache) (hz : z ∈ support ((prims.worldAnswer t).run s)) :
    NoMpc prims s → NoMpc prims z.2 := by
  rcases t with (t | ⟨t | t, v⟩) | t
  · exact (localAnswer_support (prims := prims) (fun t => Classical.arbitrary _) t s z hz).2.1
  · exact (seedGenProgramAnswer_support prims ⟨t, v⟩ s z hz).1
  · change z ∈ support ((pure false : StateT hs.QueryCache ProbComp Bool).run s) at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact id
  · exact (localAnswer_support (prims := prims) (fun t => Classical.arbitrary _) t s z hz).2.1

theorem seedGenWorldRun_noMpc {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) oa).run s) → NoMpc prims s → NoMpc prims z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact id
  | query_bind t k ih =>
    intro s z hz hs
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact ih p.1 p.2 z hz (seedGenWorldAnswer_noMpc prims t s p hp hs)

/-- Successful programming attempts of a list leave their values in the cache. -/
theorem seedGenPrograms_mapM_support {κ : Type} (l : List κ) (q : κ → SetupQuery C) (v : κ → Seed) :
    ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) (l.mapM fun i => programSeed prims (q i) (v i))).run s) →
      z.1.all id = true → ∀ i ∈ l,
        z.2 (prims.setupCell (q i)) = some ((prims.setupEquiv (q i)).symm (v i)) := by
  induction l with
  | nil => intro s z _ _ i hi; cases hi
  | cons a l ih =>
    intro s z hz hall i hi
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind,
      Set.mem_iUnion, simulateQ_world_program] at hz
    obtain ⟨p, hp, p', hp', hz⟩ := hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [List.all_cons, Bool.and_eq_true, id] at hall
    rcases List.mem_cons.mp hi with rfl | hi
    · exact grows_worldAnswer prims |>.simulateQ _ p.2 p' hp' |> fun hle =>
        hle ((seedGenProgramAnswer_support prims _ s p hp).2 hall.1)
    · exact ih p.2 p' hp' hall.2 i hi


/-- A successful programming block leaves every programmed value in the cache. -/
theorem setupProgramOk_support (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C) (log : CallLog hs)
    (sent : C.Party → Mail C E) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (high : Seed) (s : hs.QueryCache) (z : Bool × hs.QueryCache)
    (hz : z ∈ support ((simulateQ (prims.worldAnswer)
      (setupProgramOk prims (phase := phase) D parts log sent parameter seeds pairs high)).run s)) (hok : z.1 = true) :
    let view := setupProgramView prims phase D parts log sent
    (∀ q ∈ setupParameterInputs phase D view,
        z.2 (prims.setupCell q) = some ((prims.setupEquiv q).symm (seedGenFullParameter high parameter))) ∧
      (∀ T ∈ seedGenKnownCoordinates D, z.2 (prims.setupCell (setupTermProgrammingInput phase D view T)) =
        some ((prims.setupEquiv _).symm (seeds T))) ∧
      (∀ p ∈ seedGenCrossCoordinates D, z.2 (prims.setupCell (setupPairProgrammingInput phase D view p)) =
        some ((prims.setupEquiv _).symm (pairs p))) := by
  cases phase
  · intro view
    unfold setupProgramOk at hz
    simp only [programParameter, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
      simulateQ_world_program, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, rfl⟩ := hz
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hb, hbs⟩, hcs⟩ := hok
    have g₂ := grows_worldAnswer prims |>.simulateQ _ p₁.2 p₂ hp₂
    have g₃ := grows_worldAnswer prims |>.simulateQ _ p₂.2 p₃ hp₃
    refine ⟨fun q hq => ?_, fun T hT => g₃ ?_, fun p hp => ?_⟩
    · simp only [setupParameterInputs, ite_true, List.mem_singleton] at hq
      rw [hq]
      exact g₃ (g₂ ((seedGenProgramAnswer_support prims _ s p₁ hp₁).2 hb))
    · exact seedGenPrograms_mapM_support prims _ _ _ p₁.2 p₂ hp₂ hbs T hT
    · exact seedGenPrograms_mapM_support prims _ _ _ p₂.2 p₃ hp₃ hcs p hp
  · intro view
    unfold setupProgramOk at hz
    simp only [programParameter, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind,
      Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p₂, hp₂, p₃, hp₃, rfl⟩ := hz
    simp only [Bool.true_and, Bool.and_eq_true] at hok
    obtain ⟨hbs, hcs⟩ := hok
    have g₃ := grows_worldAnswer prims |>.simulateQ _ p₂.2 p₃ hp₃
    refine ⟨fun q hq => by simp [setupParameterInputs] at hq, fun T hT => g₃ ?_, fun p hp => ?_⟩
    · exact seedGenPrograms_mapM_support prims _ _ _ s p₂ hp₂ hbs T hT
    · exact seedGenPrograms_mapM_support prims _ _ _ p₂.2 p₃ hp₃ hcs p hp


/-- Every observed answer of a random-oracle input stays in the cache. -/
theorem seedGenObserve_log_cached {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) (observe oa)).run s) →
      ∀ (q : ι) (y : hs.Range q), ⟨q, y⟩ ∈ z.1.2 → ¬ IsFixed prims q → z.2 q = some y := by
  unfold observe
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz q y hq
    simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    cases hq
  | query_bind t k ih =>
    intro s z hz q y hq hfix
    simp only [simulateQ_bind, WriterT.run_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
      simulateQ_map, StateT.run_map, support_map, Set.mem_image, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map] at hz
    obtain ⟨p, hp, w, hw, rfl⟩ := hz
    rcases List.mem_append.mp hq with hq | hq
    · have hle := grows_worldAnswer prims |>.simulateQ _ p.2 w hw
      rcases t with t | (q' | x)
      · simp at hp
        obtain ⟨a, b, _, rfl⟩ := hp
        cases hq
      · simp [ThresholdLeanXmssSecurity.simulateQ_world_adversary'] at hp
        obtain ⟨a, b, hp', rfl⟩ := hp
        simp only [List.mem_singleton, Sigma.mk.inj_iff] at hq
        obtain ⟨h1, hy⟩ := hq
        subst h1
        cases eq_of_heq hy
        have hp'' : (y, b) ∈ support ((hs.randomOracle q).run s) := by
          simpa [Primitives.localAnswer, hashAnswer_of_not_isFixed prims hfix] using hp'
        exact hle (randomOracle_support q s (y, b) hp'').2.1
      · simp at hp
        obtain ⟨a, b, _, rfl⟩ := hp
        cases hq
    · exact ih _ _ w hw q y hq hfix

/-- Programming distinct fresh inputs succeeds and changes only those cells. -/
theorem seedGenPrograms_fresh {κ : Type} (l : List κ) (q : κ → SetupQuery C) (v : κ → Seed) :
    ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) (l.mapM fun i => programSeed prims (q i) (v i))).run s) →
      (∀ i ∈ l, s (prims.setupCell (q i)) = none) → (l.map q).Nodup →
        z.1.all id = true ∧ ∀ x, x ∉ l.map (fun i => prims.setupCell (q i)) → z.2 x = s x := by
  induction l with
  | nil =>
    intro s z hz _ _
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons a l ih =>
    intro s z hz hs hn
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind,
      Set.mem_iUnion, simulateQ_world_program, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, p', hp', rfl⟩ := hz
    rw [programSeedAnswer, programAnswer_run_fresh prims (not_isFixed_setupCell prims (q a)) s
      (hs a (by simp))] at hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rw [List.map_cons, List.nodup_cons] at hn
    have hs' : ∀ i ∈ l, (s.cacheQuery (prims.setupCell (q a)) ((prims.setupEquiv (q a)).symm (v a)))
        (prims.setupCell (q i)) = none := by
      intro i hi
      have hne : prims.setupCell (q i) ≠ prims.setupCell (q a) := prims.setupCell_injective.ne
        (fun he => hn.1 (he ▸ List.mem_map_of_mem hi))
      rw [QueryCache.cacheQuery_of_ne s _ hne]
      exact hs i (by simp [hi])
    obtain ⟨hall, hrest⟩ := ih _ p' hp' hs' hn.2
    refine ⟨by simpa using hall, fun x hx => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    exact (hrest x hx.2).trans (QueryCache.cacheQuery_of_ne s _ hx.1)

/-- Programming fresh distinct inputs succeeds. -/
theorem setupProgramOk_fresh (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C) (log : CallLog hs)
    (sent : C.Party → Mail C E) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (high : Seed) (s : hs.QueryCache) (z : Bool × hs.QueryCache)
    (hz : z ∈ support ((simulateQ (prims.worldAnswer)
      (setupProgramOk prims (phase := phase) D parts log sent parameter seeds pairs high)).run s))
    (hfresh : ∀ x ∈ setupProgrammingInputs phase D (setupProgramView prims phase D parts log sent),
      s (prims.setupCell x) = none)
    (hnodup : (setupProgrammingInputs phase D (setupProgramView prims phase D parts log sent)).Nodup) : z.1 = true := by
  have hcell {l : List (SetupQuery C)} {x : SetupQuery C} {κ : Type} {l' : List κ} {f : κ → SetupQuery C}
      (hx : x ∈ l) (hd : ∀ a ∈ l'.map f, ∀ b ∈ l, a ≠ b) :
      prims.setupCell x ∉ l'.map (fun a => prims.setupCell (f a)) := by
    intro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    exact hd (f a) (List.mem_map_of_mem ha) x hx (prims.setupCell_injective he)
  cases phase
  · set view := setupProgramView prims .seedGen D parts log sent
    unfold setupProgramOk at hz
    simp only [programParameter, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind, Set.mem_iUnion,
      simulateQ_world_program, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, rfl⟩ := hz
    simp only [setupProgrammingInputs, setupParameterInputs, ite_true, List.singleton_append, List.nodup_append,
      List.nodup_cons] at hnodup
    obtain ⟨⟨hPT, hT⟩, hC, hdisj⟩ := hnodup
    change seedGenParameterProgrammingInput D view ∉ _ at hPT
    have hPC : seedGenParameterProgrammingInput D view ∉ (seedGenCrossCoordinates D).map
        (setupPairProgrammingInput .seedGen D view) := fun hm => hdisj _ List.mem_cons_self _ hm rfl
    have hTC : ∀ a ∈ (seedGenKnownCoordinates D).map (setupTermProgrammingInput .seedGen D view),
        ∀ b ∈ (seedGenCrossCoordinates D).map (setupPairProgrammingInput .seedGen D view), a ≠ b :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb
    have hmemP : seedGenParameterProgrammingInput D view ∈ setupProgrammingInputs .seedGen D view :=
      List.mem_append_left _ List.mem_cons_self
    change p₁ ∈ support ((programSeedAnswer prims (seedGenParameterProgrammingInput D view) _).run s) at hp₁
    rw [programSeedAnswer, programAnswer_run_fresh prims (not_isFixed_setupCell prims _) s (hfresh _ hmemP)] at hp₁
    simp only [support_pure, Set.mem_singleton_iff] at hp₁
    subst hp₁
    have h₂ := seedGenPrograms_fresh prims (seedGenKnownCoordinates D) (setupTermProgrammingInput .seedGen D view) seeds
      _ p₂ hp₂ (fun T hT' => by
        have hne : prims.setupCell (setupTermProgrammingInput .seedGen D view T) ≠
            prims.setupCell (seedGenParameterProgrammingInput D view) :=
          prims.setupCell_injective.ne fun he => hPT (he ▸ List.mem_map_of_mem hT')
        exact (QueryCache.cacheQuery_of_ne s _ hne).trans
          (hfresh _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hT'))))) hT
    have h₃ := seedGenPrograms_fresh prims (seedGenCrossCoordinates D) (setupPairProgrammingInput .seedGen D view) pairs
      _ p₃ hp₃ (fun p hp' => by
        have hm : setupPairProgrammingInput .seedGen D view p ∈ (seedGenCrossCoordinates D).map
            (setupPairProgrammingInput .seedGen D view) := List.mem_map_of_mem hp'
        have hne : prims.setupCell (setupPairProgrammingInput .seedGen D view p) ≠
            prims.setupCell (seedGenParameterProgrammingInput D view) :=
          prims.setupCell_injective.ne fun he => hPC (he ▸ hm)
        exact (h₂.2 _ (hcell hm hTC)).trans
          ((QueryCache.cacheQuery_of_ne s _ hne).trans
          (hfresh _ (List.mem_append_right _ hm)))) hC
    simp only [Bool.and_eq_true]
    exact ⟨⟨trivial, h₂.1⟩, h₃.1⟩
  · unfold setupProgramOk at hz
    simp only [programParameter, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, support_bind,
      Set.mem_iUnion, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p₂, hp₂, p₃, hp₃, rfl⟩ := hz
    have hnil : setupParameterInputs .prss D (setupProgramView prims .prss D parts log sent) = [] := by
      simp [setupParameterInputs]
    simp only [setupProgrammingInputs, hnil, List.nil_append] at hnodup hfresh
    obtain ⟨hT, hC, hdisj⟩ := List.nodup_append.mp hnodup
    have h₂ := seedGenPrograms_fresh prims (seedGenKnownCoordinates D) _ seeds
      _ p₂ hp₂ (fun T hT' => hfresh _ (List.mem_append_left _ (List.mem_map_of_mem hT'))) hT
    have h₃ := seedGenPrograms_fresh prims (seedGenCrossCoordinates D) _ pairs
      _ p₃ hp₃ (fun p hp' => by
        have hm : setupPairProgrammingInput .prss D (setupProgramView prims .prss D parts log sent) p ∈
            (seedGenCrossCoordinates D).map (setupPairProgrammingInput .prss D (setupProgramView prims .prss D parts log sent)) :=
          List.mem_map_of_mem hp'
        exact (h₂.2 _ (hcell hm hdisj)).trans (hfresh _ (List.mem_append_right _ hm))) hC
    simp only [Bool.true_and, Bool.and_eq_true]
    exact ⟨h₂.1, h₃.1⟩

end Support

section Deterministic

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- The fixed-oracle run of the last two rounds gives the reference echo data and outputs. -/
theorem setupPostTraced_fixed_support (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State) (parts : C.Party → Parts C) (committed : C.Party → Mail C E) (h : (t : ι) → hs.Range t)
    (z : A.State × (C.Party → Mail C E) × (C.Party → Option (SeedGenEchoData C)) × (C.Party → Option (Tsig.Keys C)))
    (hz : z ∈ support (simulateQ (fixedLocal prims h) (setupPostTraced prims (phase := phase) D A state parts committed))) :
    z.2.2.2 = (fun _ => none) ∨ (z.2.2.1 = setupRevealAllFixed phase prims D h parts committed z.2.1 ∧
      ∃ echoSent : C.Party → Mail C E, z.2.2.2 = setupEchoDataOutput (hs := hs) phase D z.2.2.1 echoSent) := by
  unfold setupPostTraced at hz
  split_ifs at hz
  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl rfl
  · simp only [simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion,
      simulateQ_fixedLocal_setupRevealComputations, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, _, data, rfl, f, hf, rfl⟩ := hz
    unfold setupFinishLocal at hf
    split_ifs at hf
    · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl rfl
    · simp only [simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] at hf
      obtain ⟨e, _, rfl⟩ := hf
      exact Or.inr ⟨rfl, e.2, rfl⟩

/-- The fixed-oracle run of the last two rounds gives no echo data or the reference echo data. -/
theorem setupPostTraced_fixed_data (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State) (parts : C.Party → Parts C) (committed : C.Party → Mail C E) (h : (t : ι) → hs.Range t)
    (z : A.State × (C.Party → Mail C E) × (C.Party → Option (SeedGenEchoData C)) × (C.Party → Option (Tsig.Keys C)))
    (hz : z ∈ support (simulateQ (fixedLocal prims h) (setupPostTraced prims (phase := phase) D A state parts committed))) :
    (∀ i, z.2.2.1 i = none) ∨ z.2.2.1 = setupRevealAllFixed phase prims D h parts committed z.2.1 := by
  unfold setupPostTraced at hz
  split_ifs at hz
  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl fun _ => rfl
  · simp only [simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion,
      simulateQ_fixedLocal_setupRevealComputations, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, _, data, rfl, f, _, rfl⟩ := hz
    exact Or.inr rfl

/-- Without a failed programming, a missed extraction or an echo collision, the emulated outputs
are the dealt keys. -/
theorem setupKnown_projection_eq (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) {σ : Type} (h : (t : ι) → hs.Range t)
    (r : SeedGenKnownTrace hs C E σ) (high : Seed)
    (hparameter : ∀ q ∈ setupParameterInputs phase D (setupProgramView prims phase D r.parts r.log r.sent),
      seedOf prims h q = seedGenFullParameter high r.parameter)
    (hzero : phase = .prss → r.parameter = ⟨0, 0⟩)
    (hterm : ∀ T ∈ seedGenKnownCoordinates D,
      seedOf prims h (setupTermProgrammingInput phase D (setupProgramView prims phase D r.parts r.log r.sent) T) =
        r.seeds T)
    (hpair : ∀ p ∈ seedGenCrossCoordinates D,
      seedOf prims h (setupPairProgrammingInput phase D (setupProgramView prims phase D r.parts r.log r.sent) p) =
        r.pairs p)
    (hpost : r.outputs = (fun _ => none) ∨
      (r.data = setupRevealAllFixed phase prims D h r.parts (setupCommitInbox prims phase D r.parts r.commitments r.sent)
        r.revealSent ∧ ∃ echoSent : C.Party → Mail C E, r.outputs = setupEchoDataOutput (hs := hs) phase D r.data echoSent))
    (hextract : ¬ SetupExtractFail prims (phase := phase) D r) (hcollision : ¬ SetupEchoCollision (phase := phase) D r) :
    seedGenMixedProjection D r.result = seedGenIdealProjection D r.result := by
  unfold seedGenMixedProjection seedGenIdealProjection SeedGenKnownTrace.result
  simp only [Prod.mk.injEq, true_and]
  funext i
  rcases hpost with ho | ⟨hdata, echoSent, ho⟩
  · simp [ho]
  · cases hi : r.outputs i with
    | none => simp
    | some key =>
      set committed := setupCommitInbox prims phase D r.parts r.commitments r.sent
      have ho' : setupEchoDataOutput (hs := hs) phase D (setupRevealAllFixed phase prims D h r.parts committed r.revealSent)
          echoSent i = some key := by rw [← hdata, ← ho]; exact hi
      have hhonest := (setupEchoDataOutput_some phase D _ echoSent i key ho').1
      have hall := setupEchoDataOutput_all_some phase D _ echoSent i key ho'
      have hkey := setupRevealEcho_output_eq_hybrid phase prims D h r.parts committed r.revealSent echoSent r.sent
        r.log r.parameter r.seeds r.pairs high
        (fun k j hk hj => by
          by_contra hne
          exact hextract ⟨k, hk, by rw [hdata]; exact hall k hk, j, hj, hne⟩)
        hparameter hzero
        (fun T hT => hterm T (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ T), by simpa using hT⟩))
        hpair i key ho'
        (fun j hj hcol => by
          by_contra hne
          obtain ⟨hsi, _⟩ := setupRevealAllFixed_some phase prims D h r.parts committed r.revealSent i (hall i hhonest)
          obtain ⟨hsj, _⟩ := setupRevealAllFixed_some phase prims D h r.parts committed r.revealSent j (hall j hj)
          exact hcollision ⟨i, j, _, _, _, _, hhonest, hj, by rw [hdata]; exact hsi, by rw [hdata]; exact hsj,
            by rw [D_sharedQueries_at, D_sharedQueries_at]; exact hcol, hne⟩)
      rw [Option.map_some, ite_eq_left ⟨hhonest, rfl⟩, hkey,
        setupHiddenOverlay_hybrid prims (phase := phase) D h r.parts r.parameter r.seeds r.pairs i hhonest]

end Deterministic

section Reduction

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- The dealer of the PRSS setup has the parameter `0`. -/
theorem setupDealerSamples_run_zero (phase : Phase) (prims : Primitives hs C) (s : hs.QueryCache)
    (p : (PublicParam × (C.Term → Seed) × (C.Pair → Seed)) × hs.QueryCache)
    (hp : p ∈ support ((simulateQ (prims.worldAnswer)
      (free (liftComp (setupDealerSamples (C := C) phase) (LocalSpec hs C)))).run s)) :
    phase = .prss → p.1.1 = ⟨0, 0⟩ := by
  intro hphase
  subst hphase
  rw [simulateQ_world_sample] at hp
  simp only [setupDealerSamples, setupParameterSample, pure_bind, StateT.run_lift, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hp
  obtain ⟨d, ⟨seeds, -, pairs, -, hd⟩, hpd⟩ := hp
  rw [hpd, hd]

/-- A mismatch of the common game is a failed programming, a missed extraction or an echo collision. -/
theorem setupKnown_bad_of_mismatch (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (r : SeedGenKnownTrace hs C E A.State)
    (hr : r ∈ support ((simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run' ∅))
    (hm : seedGenMixedProjection D r.result ≠ seedGenIdealProjection D r.result) :
    SeedGenProgramFail r ∨ SetupExtractFail prims (phase := phase) D r ∨ SetupEchoCollision (phase := phase) D r := by
  by_contra hbad
  simp only [not_or, SeedGenProgramFail, Bool.not_eq_false] at hbad
  obtain ⟨hok, hextract, hcollision⟩ := hbad
  apply hm
  unfold setupKnownGame at hr
  simp only [StateT.run'_eq, support_map, Set.mem_image, simulateQ_bind, StateT.run_bind, support_bind,
    Set.mem_iUnion] at hr
  obtain ⟨⟨r', s₈⟩, ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, p₅, hp₅, p₆, hp₆, p₇, hp₇, hfin⟩, rfl⟩ := hr
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
  obtain ⟨rfl, rfl⟩ := hfin
  have n₀ := seedGenWorldRun_noMpc prims _ ∅ p₀ hp₀ (noMpc_empty prims)
  have n₁ := seedGenWorldRun_noMpc prims _ _ p₁ hp₁ n₀
  have n₂ := seedGenWorldRun_noMpc prims _ _ p₂ hp₂ n₁
  have n₃ := seedGenWorldRun_noMpc prims _ _ p₃ hp₃ n₂
  have n₄ := seedGenWorldRun_noMpc prims _ _ p₄ hp₄ n₃
  have n₅ := seedGenWorldRun_noMpc prims _ _ p₅ hp₅ n₄
  have n₆ := seedGenWorldRun_noMpc prims _ _ p₆ hp₆ n₅
  rw [simulateQ_free] at hp₇
  obtain ⟨g₇, n₇, hfix⟩ := localRun_support _ p₆.2 p₇ hp₇
  have hagree := agrees_hashOf prims (n₇ n₆)
  have hsupp := hfix (hashOf prims p₇.2) (good_hashOf prims _) hagree
  obtain ⟨hP, hT, hp⟩ := setupProgramOk_support (phase := phase) prims _ _ _ _ _ _ _ _ p₅.2 p₆ hp₆ hok
  have hread (q : SetupQuery C) (v : Seed) (hq : p₆.2 (prims.setupCell q) = some ((prims.setupEquiv q).symm v)) :
      seedOf prims (hashOf prims p₇.2) q = v := by
    simp [seedOf, hagree _ _ (g₇ hq)]
  exact setupKnown_projection_eq (phase := phase) prims D (hashOf prims p₇.2) _ p₅.1 (fun q hq => hread _ _ (hP q hq))
    (setupDealerSamples_run_zero phase prims _ p₁ hp₁)
    (fun T hm => hread _ _ (hT T hm)) (fun q hm => hread _ _ (hp q hm))
    (setupPostTraced_fixed_support (phase := phase) prims D A _ _ _ _ _ hsupp) hextract hcollision

end Reduction

section CacheEvents

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- The cells whose answers the extraction and the echo compare. These are the shared-key hashes and
the commitments of a corrupt sender. -/
def SetupComparedCell (phase : Phase) (D : C.Coalition) : SetupQuery C → Prop
  | .sharedKeys phase' _ => phase' = phase
  | .commit phase' j _ _ => phase' = phase ∧ j ∈ D.1
  | _ => False

/-- Two compared cells of a cache have equal answers. -/
def SetupComparedCollision (phase : Phase) (D : C.Coalition) (s : hs.QueryCache) : Prop :=
  ∃ q₁ q₂ u, q₁ ≠ q₂ ∧ SetupComparedCell (phase := phase) D q₁ ∧ SetupComparedCell (phase := phase) D q₂ ∧
    s (prims.setupCell q₁) = some ((prims.setupEquiv q₁).symm u) ∧
    s (prims.setupCell q₂) = some ((prims.setupEquiv q₂).symm u)

/-- An opening that the adversary never queried before the commit answers its commitment. -/
def SetupFreshOpening (phase : Phase) (D : C.Coalition) {σ : Type} (r : SeedGenKnownTrace hs C E σ) (s : hs.QueryCache) : Prop :=
  ∃ j i reveal c, j ∈ D.1 ∧ i ∉ D.1 ∧
    s (prims.setupCell (.commit phase j i reveal)) = some ((prims.setupEquiv _).symm c) ∧
    Msg.hashesOf (r.sent j i) = [c] ∧
    ∀ y, (⟨prims.setupCell (.commit phase j i reveal), y⟩ : (t : ι) × hs.Range t) ∉ r.log

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A log entry that decodes to a setup input is a query of its cell. -/
theorem setupEntry_eq_some {e : (t : ι) × hs.Range t} {q : SetupQuery C} {v : Seed}
    (he : setupEntry prims e = some (q, v)) :
    e = ⟨prims.setupCell q, (prims.setupEquiv q).symm v⟩ := by
  rcases e with ⟨t, y⟩
  by_cases h : ∃ q', prims.setupCell q' = t
  · obtain ⟨q', rfl⟩ := h
    rw [setupEntry_setupCell] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp
  · simp [setupEntry, h] at he

theorem setupRevealAllFixed_open (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C)
    (committed sent : C.Party → Mail C E) (i j : C.Party) (hji : j ≠ i)
    (hs : (setupRevealAllFixed phase prims D h parts committed sent i).isSome) :
    [seedOf prims h (.commit phase j i (Msg.hashesOf (setupRevealInbox prims phase D parts committed sent i j)))] =
      Msg.hashesOf (committed i j) := by
  unfold setupRevealAllFixed setupRevealDataFixed at hs
  split_ifs at hs with h₁ h₂ h₃
  · simp at hs
  · simp at hs
  · have hc := (h₃ j hji).2
    simpa only [openQueries, DL_mapM, DL_commit, DL_derive, DL_sharedKeys, getD_parties] using hc
  · simp at hs

/-- A setup cell that a fixed-oracle run reads for every oracle that agrees with the final cache is
in that cache. Otherwise two agreeing oracles differ there. -/
theorem seedGen_cached_of_agrees (s : hs.QueryCache) (hn : NoMpc prims s) (q : SetupQuery C)
    (P : ((t : ι) → hs.Range t) → Prop) (hP : ∀ h, Good prims h → Agrees h s → P h)
    (hread : ∀ h h', P h → P h' → seedOf prims h q = seedOf prims h' q) :
    s (prims.setupCell q) = some (hashOf prims s (prims.setupCell q)) := by
  cases hsx : s (prims.setupCell q) with
  | some v => rw [agrees_hashOf prims hn _ v hsx]
  | none =>
    exfalso
    have : Nontrivial Seed := Fintype.one_lt_card_iff_nontrivial.mp (by
      have h := card_seed
      rw [Fintype.card_eq_nat_card] at h ⊢
      rw [h]
      norm_num)
    have : Nontrivial (hs.Range (prims.setupCell q)) := (prims.setupEquiv q).nontrivial
    obtain ⟨w, hw⟩ := exists_ne (hashOf prims s (prims.setupCell q))
    let h' := Function.update (hashOf prims s) (prims.setupCell q) w
    have hg : Good prims h' := by
      intro t u ht
      have hne : t ≠ prims.setupCell q := fun he => by
        subst he
        rw [prims.fixed_setupCell] at ht
        cases ht
      simp only [h', Function.update_of_ne hne]
      exact good_hashOf prims s t u ht
    have ha : Agrees h' s := by
      intro t v ht
      have hne : t ≠ prims.setupCell q := fun he => by
        subst he
        rw [hsx] at ht
        cases ht
      simp only [h', Function.update_of_ne hne]
      exact agrees_hashOf prims hn t v ht
    have he := hread _ _ (hP _ (good_hashOf prims s) (agrees_hashOf prims hn)) (hP h' hg ha)
    simp only [seedOf, h', Function.update_self] at he
    exact hw ((prims.setupEquiv q).injective he).symm

/-- A missed extraction or an echo collision of a run is a collision of two compared cells or a
fresh opening, in the final cache. -/
theorem setupKnown_cacheEvent_of_bad (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) {σ : Type} (r : SeedGenKnownTrace hs C E σ)
    (s : hs.QueryCache) (hn : NoMpc prims s)
    (hdata : ∀ h, Good prims h → Agrees h s → (∀ i, r.data i = none) ∨
      r.data = setupRevealAllFixed phase prims D h r.parts (setupCommitInbox prims phase D r.parts r.commitments r.sent)
        r.revealSent)
    (hlog : ∀ (q : ι) (y : hs.Range q), ⟨q, y⟩ ∈ r.log → ¬ IsFixed prims q → s q = some y)
    (hbad : SetupExtractFail prims (phase := phase) D r ∨ SetupEchoCollision (phase := phase) D r) :
    SetupComparedCollision prims (phase := phase) D s ∨ SetupFreshOpening prims (phase := phase) D r s := by
  set committed := setupCommitInbox prims phase D r.parts r.commitments r.sent
  have hfixed (i : C.Party) (hi : r.data i ≠ none) (h : (t : ι) → hs.Range t) (hg : Good prims h)
      (ha : Agrees h s) : r.data = setupRevealAllFixed phase prims D h r.parts committed r.revealSent := by
    rcases hdata h hg ha with hn | he
    · exact absurd (hn i) hi
    · exact he
  rcases hbad with ⟨i, hi, hsome, j, hj, hne⟩ | ⟨i, j, ki, si, kj, sj, hi, hj, hdi, hdj, hcol, hne⟩
  · have hji : j ≠ i := fun he => hi (he ▸ hj)
    have hdi : r.data i ≠ none := by simpa [Option.isSome_iff_ne_none] using hsome
    set rv := Msg.hashesOf (setupRevealInbox prims phase D r.parts committed r.revealSent i j)
    have hopen (h : (t : ι) → hs.Range t) (hg : Good prims h) (ha : Agrees h s) :
        [seedOf prims h (.commit phase j i rv)] = Msg.hashesOf (committed i j) := by
      apply setupRevealAllFixed_open (phase := phase) prims D h r.parts committed r.revealSent i j hji
      rw [← hfixed i hdi h hg ha]
      exact hsome
    have hcached := seedGen_cached_of_agrees prims s hn (.commit phase j i rv)
      (fun h => [seedOf prims h (.commit phase j i rv)] = Msg.hashesOf (committed i j)) hopen
      (fun h h' e e' => by simpa using e.trans e'.symm)
    set c := seedOf prims (hashOf prims s) (.commit phase j i rv)
    have hcached' : s (prims.setupCell (.commit phase j i rv)) = some ((prims.setupEquiv _).symm c) := by
      rw [hcached]
      simp [c, seedOf]
    have hsent : Msg.hashesOf (r.sent j i) = [c] := by
      have := hopen _ (good_hashOf prims s) (agrees_hashOf prims hn)
      simp only [committed, setupCommitInbox, roundInbox, ite_eq_left hj] at this
      exact this.symm
    by_cases hl : ∃ y, (⟨prims.setupCell (.commit phase j i rv), y⟩ : (t : ι) × hs.Range t) ∈ r.log
    · obtain ⟨y, hy⟩ := hl
      have hyc : y = (prims.setupEquiv _).symm c :=
        Option.some.inj ((hlog _ y hy (not_isFixed_setupCell prims _)).symm.trans hcached')
      subst hyc
      by_contra hno
      apply hne
      apply extractReveal_eq_of_unique prims phase r.log r.sent j i rv c
        ⟨_, hy, by rw [setupEntry_setupCell, Equiv.apply_symm_apply]⟩ hsent.symm
      intro reveal' value' ⟨e, hmem, hval'⟩ hval
      by_contra hrv
      apply hno
      left
      have hv : value' = c := by
        have := hval.trans hsent
        simpa using this
      subst hv
      rw [setupEntry_eq_some prims hval'] at hmem
      exact ⟨SetupQuery.commit phase j i reveal', SetupQuery.commit phase j i rv, _,
        fun he => hrv (SetupQuery.commit.inj he).2.2.2,
        (⟨rfl, hj⟩ : SetupComparedCell (phase := phase) D (.commit phase j i reveal')),
        (⟨rfl, hj⟩ : SetupComparedCell (phase := phase) D (.commit phase j i rv)),
        hlog _ _ hmem (not_isFixed_setupCell prims _), hcached'⟩
    · push Not at hl
      exact Or.inr ⟨j, i, rv, c, hj, hi, hcached', hsent, hl⟩
  · left
    have hdi' : r.data i ≠ none := by rw [hdi]; simp
    have hshared (a b : C.Party) (ka : Seed × (C.Term → Seed) × (C.Party → Seed))
        (sa : List Seed) (hda : r.data a = some (ka, sa)) (h : (t : ι) → hs.Range t) (hg : Good prims h)
        (ha : Agrees h s) : sa.getD b.val zeroSeed = seedOf prims h (.sharedKeys phase ((sharedTerms a b).map ka.2.1)) := by
      have hf := hfixed i hdi' h hg ha
      have hsa : (setupRevealAllFixed phase prims D h r.parts committed r.revealSent a).isSome := by
        rw [← hf, hda]; rfl
      obtain ⟨he, _⟩ := setupRevealAllFixed_some phase prims D h r.parts committed r.revealSent a hsa
      rw [← hf, hda] at he
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj he)
      exact D_sharedQueries_at prims h phase a b _
    have hcache (a b : C.Party) (ka : Seed × (C.Term → Seed) × (C.Party → Seed))
        (sa : List Seed) (hda : r.data a = some (ka, sa)) :
        s (prims.setupCell (.sharedKeys phase ((sharedTerms a b).map ka.2.1))) =
          some ((prims.setupEquiv _).symm (sa.getD b.val zeroSeed)) := by
      have hc := seedGen_cached_of_agrees prims s hn (.sharedKeys phase ((sharedTerms a b).map ka.2.1))
        (fun h => sa.getD b.val zeroSeed = seedOf prims h (.sharedKeys phase ((sharedTerms a b).map ka.2.1)))
        (hshared a b ka sa hda) (fun h h' e e' => e.symm.trans e')
      rw [hc, hshared a b ka sa hda _ (good_hashOf prims s) (agrees_hashOf prims hn)]
      simp [seedOf]
    exact ⟨_, _, _, hne, rfl, rfl, hcache i j ki si hdi, (hcache j i kj sj hdj).trans (by rw [hcol])⟩

/-- The facts of a run that the cache events read. -/
theorem setupKnownGame_support (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (w : SeedGenKnownTrace hs C E A.State × hs.QueryCache)
    (hw : w ∈ support ((simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅)) :
    NoMpc prims w.2 ∧
      (∀ h, Good prims h → Agrees h w.2 → (∀ i, w.1.data i = none) ∨
        w.1.data = setupRevealAllFixed phase prims D h w.1.parts
          (setupCommitInbox prims phase D w.1.parts w.1.commitments w.1.sent) w.1.revealSent) ∧
      (∀ (q : ι) (y : hs.Range q), ⟨q, y⟩ ∈ w.1.log → ¬ IsFixed prims q → w.2 q = some y) := by
  unfold setupKnownGame at hw
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
  obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, p₅, hp₅, p₆, hp₆, p₇, hp₇, hfin⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  subst hfin
  have n₆ := seedGenWorldRun_noMpc prims _ _ p₆ hp₆ (seedGenWorldRun_noMpc prims _ _ p₅ hp₅ (seedGenWorldRun_noMpc prims _ _ p₄ hp₄
    (seedGenWorldRun_noMpc prims _ _ p₃ hp₃ (seedGenWorldRun_noMpc prims _ _ p₂ hp₂ (seedGenWorldRun_noMpc prims _ _ p₁ hp₁
      (seedGenWorldRun_noMpc prims _ ∅ p₀ hp₀ (noMpc_empty prims)))))))
  have g₁ := grows_worldAnswer prims |>.simulateQ _ _ p₁ hp₁
  have g₂ := grows_worldAnswer prims |>.simulateQ _ _ p₂ hp₂
  have g₃ := grows_worldAnswer prims |>.simulateQ _ _ p₃ hp₃
  have g₄ := grows_worldAnswer prims |>.simulateQ _ _ p₄ hp₄
  have g₅ := grows_worldAnswer prims |>.simulateQ _ _ p₅ hp₅
  have g₆ := grows_worldAnswer prims |>.simulateQ _ _ p₆ hp₆
  have g₇ := grows_worldAnswer prims |>.simulateQ _ _ p₇ hp₇
  rw [simulateQ_free] at hp₇
  obtain ⟨_, n₇, hfix⟩ := localRun_support _ p₆.2 p₇ hp₇
  refine ⟨n₇ n₆, fun h hg ha => setupPostTraced_fixed_data (phase := phase) prims D A _ _ _ h _ (hfix h hg ha), ?_⟩
  intro q y hq hq'
  rcases List.mem_append.mp hq with hq | hq
  · exact g₇ (g₆ (g₅ (g₄ (g₃ (g₂ (g₁ (seedGenObserve_log_cached prims _ ∅ p₀ hp₀ q y hq hq')))))))
  · exact g₇ (g₆ (g₅ (seedGenObserve_log_cached prims _ _ p₄ hp₄ q y hq hq')))

end CacheEvents

section Arith

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

theorem seedGenProgrammingCount_le (D : C.Coalition) :
    seedGenProgrammingCount D ≤ 1 + termCount C + C.n.choose 2 := by
  unfold seedGenProgrammingCount
  have hT : (seedGenKnownCoordinates D).length ≤ termCount C := by
    rw [← seedGenFinish_card_term]
    exact (seedGenKnownCoordinates_nodup D).length_le_card
  have hP : (seedGenCrossCoordinates D).length ≤ C.n.choose 2 := by
    rw [← ThresholdLeanXmss.Dkg.card_pair]
    exact (seedGenCrossCoordinates_nodup D).length_le_card
  omega

/-- The programming, extraction and echo costs fit in half the error of the PRSS setup. -/
theorem prssSetupKnown_arith {C : Committee} (q K : ℕ) (hK : K ≤ 1 + termCount C + C.n.choose 2) :
    2 * (q * K + K ^ 2) + ((q + C.n ^ 2) ^ 2 + 2 * (q + C.n ^ 2)) ≤ (q + prssSetupSecrets C) ^ 2 := by
  have hn : 1 ≤ C.n := by have := C.one_le_t; unfold Committee.n; omega
  have hT : 1 ≤ termCount C := Nat.choose_pos (by have := C.one_le_t; unfold Committee.n; omega)
  have hP : 2 * C.n.choose 2 ≤ C.n * C.n := by
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (C.n * (C.n - 1)) 2
    have h2 : C.n * (C.n - 1) ≤ C.n * C.n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  set P := C.n.choose 2
  set T := termCount C
  set n := C.n
  have hS : prssSetupSecrets C = n * (T + n) + T + P + n ^ 2 := rfl
  have hnT : T ≤ n * T := Nat.le_mul_of_pos_left T hn
  have hq : n ^ 2 + 1 + K ≤ prssSetupSecrets C := by
    rw [hS]; nlinarith
  have h2K : 2 * K ≤ prssSetupSecrets C := by
    rw [hS]; nlinarith
  have h2n : 2 * n ^ 2 + K ≤ prssSetupSecrets C := by
    rw [hS]; nlinarith
  set s := prssSetupSecrets C
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  nlinarith [Nat.zero_le (q * K), Nat.zero_le (q * n ^ 2), Nat.mul_le_mul h2K h2n, Nat.mul_le_mul h2n h2n]

/-- The programming, extraction and echo costs fit in half the error of a setup. -/
theorem setupKnown_arith (phase : Phase) {C : Committee} (q K : ℕ) (hK : K ≤ 1 + termCount C + C.n.choose 2) :
    2 * (q * K + K ^ 2) + ((q + C.n ^ 2) ^ 2 + 2 * (q + C.n ^ 2)) ≤ (q + setupSecrets phase C) ^ 2 :=
  (prssSetupKnown_arith q K hK).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (prssSetupSecrets_le phase C) q) 2)

end Arith

section Birthday

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- At most `k` compared cells of a cache are filled. -/
def SetupComparedCount (phase : Phase) (D : C.Coalition) (s : hs.QueryCache) (k : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ q, SetupComparedCell (phase := phase) D q →
    s (prims.setupCell q) ≠ none → prims.setupCell q ∈ S

theorem setupComparedCount_insert prims (phase : Phase) {D : C.Coalition} {s : hs.QueryCache} {k : ℕ}
    (h : SetupComparedCount prims (phase := phase) D s k) (t : ι) (u : hs.Range t) :
    SetupComparedCount prims (phase := phase) D (s.cacheQuery t u) (k + 1) := by
  obtain ⟨S, hS, hm⟩ := h
  refine ⟨insert t S, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS 1), fun q' hc hq' => ?_⟩
  by_cases hq : prims.setupCell q' = t
  · rw [hq]
    exact Finset.mem_insert_self t S
  · rw [QueryCache.cacheQuery_of_ne s _ hq] at hq'
    exact Finset.mem_insert_of_mem (hm q' hc hq')

theorem setupComparedCount_insert_other prims (phase : Phase) {D : C.Coalition} {s : hs.QueryCache} {k : ℕ}
    (h : SetupComparedCount prims (phase := phase) D s k) (t : ι)
    (ht : ∀ q, SetupComparedCell (phase := phase) D q → prims.setupCell q ≠ t) (u : hs.Range t) :
    SetupComparedCount prims (phase := phase) D (s.cacheQuery t u) k := by
  obtain ⟨S, hS, hm⟩ := h
  refine ⟨S, hS, fun q' hc hq' => hm q' hc ?_⟩
  rwa [QueryCache.cacheQuery_of_ne s _ (ht q' hc)] at hq'

/-- A collision after one insertion matches the new answer with an old compared cell. -/
theorem setupComparedCollision_insert prims (phase : Phase) {D : C.Coalition} {s : hs.QueryCache}
    (hno : ¬ SetupComparedCollision prims (phase := phase) D s) (q : SetupQuery C)
    (u : hs.Range (prims.setupCell q))
    (h : SetupComparedCollision prims (phase := phase) D (s.cacheQuery (prims.setupCell q) u)) :
    SetupComparedCell (phase := phase) D q ∧ ∃ q', q' ≠ q ∧ SetupComparedCell (phase := phase) D q' ∧
      s (prims.setupCell q') = some ((prims.setupEquiv q').symm (prims.setupEquiv q u)) := by
  obtain ⟨q₁, q₂, v, hne, hc₁, hc₂, h₁, h₂⟩ := h
  by_cases hq₁ : q₁ = q
  · subst q₁
    rw [QueryCache.cacheQuery_self, Option.some.injEq] at h₁
    subst h₁
    refine ⟨hc₁, q₂, hne.symm, hc₂, ?_⟩
    rw [QueryCache.cacheQuery_of_ne s _ (prims.setupCell_injective.ne hne.symm)] at h₂
    simpa using h₂
  · by_cases hq₂ : q₂ = q
    · subst q₂
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at h₂
      subst h₂
      refine ⟨hc₂, q₁, hne, hc₁, ?_⟩
      rw [QueryCache.cacheQuery_of_ne s _ (prims.setupCell_injective.ne hq₁)] at h₁
      simpa using h₁
    · exact (hno ⟨q₁, q₂, v, hne, hc₁, hc₂,
        by rwa [QueryCache.cacheQuery_of_ne s _ (prims.setupCell_injective.ne hq₁)] at h₁,
        by rwa [QueryCache.cacheQuery_of_ne s _ (prims.setupCell_injective.ne hq₂)] at h₂⟩).elim

/-- An insertion outside the compared cells keeps a cache without a collision. -/
theorem setupComparedCollision_insert_other (phase : Phase) {D : C.Coalition} {s : hs.QueryCache}
    (hno : ¬ SetupComparedCollision prims (phase := phase) D s) (t : ι)
    (ht : ∀ q, SetupComparedCell (phase := phase) D q → prims.setupCell q ≠ t) (u : hs.Range t) :
    ¬ SetupComparedCollision prims (phase := phase) D (s.cacheQuery t u) := by
  rintro ⟨q₁, q₂, v, hne, hc₁, hc₂, h₁, h₂⟩
  rw [QueryCache.cacheQuery_of_ne s _ (ht q₁ hc₁)] at h₁
  rw [QueryCache.cacheQuery_of_ne s _ (ht q₂ hc₂)] at h₂
  exact hno ⟨q₁, q₂, v, hne, hc₁, hc₂, h₁, h₂⟩

/-- A fresh answer collides with one of `k` compared cells with probability at most `k / 2^256`. -/
theorem probEvent_setupComparedCollision_fresh (phase : Phase) {D : C.Coalition} {s : hs.QueryCache} {k : ℕ}
    (hno : ¬ SetupComparedCollision prims (phase := phase) D s)
    (hk : SetupComparedCount prims (phase := phase) D s k) (q : SetupQuery C) :
    Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[
      SetupComparedCollision prims (phase := phase) D (s.cacheQuery (prims.setupCell q) u)] ≤
      (k : ℝ≥0∞) / Fintype.card Seed := by
  have he : Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[
      SetupComparedCollision prims (phase := phase) D (s.cacheQuery (prims.setupCell q) u)] =
      Pr{let v ← $ᵗ Seed}[SetupComparedCollision prims (phase := phase) D
        (s.cacheQuery (prims.setupCell q) ((prims.setupEquiv q).symm v))] := by
    rw [← (prims.setupEquiv_uniform q).prEvent_eq, prEvent_map]
    simp [Function.comp_def]
  rw [he]
  obtain ⟨S, hS, hm⟩ := hk
  have hbad : (Finset.univ.filter fun v : Seed => SetupComparedCollision prims (phase := phase) D
      (s.cacheQuery (prims.setupCell q) ((prims.setupEquiv q).symm v))).card ≤ S.card := by
    let f : Seed → ι := fun v =>
      if h : SetupComparedCollision prims (phase := phase) D
          (s.cacheQuery (prims.setupCell q) ((prims.setupEquiv q).symm v)) then
        prims.setupCell (setupComparedCollision_insert prims (phase := phase) hno q _ h).2.choose
      else prims.setupCell q
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v hv w hw heq => ?_)
    · have hc := (Finset.mem_filter.mp hv).2
      rw [show f v = _ from dif_pos hc]
      have hs' := (setupComparedCollision_insert prims (phase := phase) hno q _ hc).2.choose_spec
      exact hm _ hs'.2.1 (by rw [hs'.2.2]; exact Option.some_ne_none _)
    · have hc := (Finset.mem_filter.mp hv).2
      have hd := (Finset.mem_filter.mp hw).2
      rw [show f v = _ from dif_pos hc, show f w = _ from dif_pos hd] at heq
      have h₁ := (setupComparedCollision_insert prims (phase := phase) hno q _ hc).2.choose_spec.2.2
      have h₂ := (setupComparedCollision_insert prims (phase := phase) hno q _ hd).2.choose_spec.2.2
      have hq := prims.setupCell_injective heq
      rw [hq, h₂] at h₁
      simpa using h₁.symm
  rw [SampleableType.prEvent_uniformSample]
  exact ENNReal.div_le_div_right (by exact_mod_cast hbad.trans hS) _

/-- The birthday cost of `m` compared samples after `k` filled compared cells. -/
def seedGenBirthdayCost (k m : ℕ) : ℝ≥0∞ := ((m * (2 * k + m) : ℕ) : ℝ≥0∞) / (2 * Fintype.card Seed)

theorem seedGenBirthdayCost_step (k m : ℕ) (hm : 0 < m) :
    (k : ℝ≥0∞) / Fintype.card Seed + seedGenBirthdayCost (k + 1) (m - 1) ≤ seedGenBirthdayCost k m := by
  unfold seedGenBirthdayCost
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [← ENNReal.mul_div_mul_left (k : ℝ≥0∞) _ h2 h2', ← ENNReal.add_div]
  apply ENNReal.div_le_div_right
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  norm_cast
  nlinarith

/-- The random-oracle calls of a local computation at a compared cell. -/
def setupComparedCall (phase : Phase) (D : C.Coalition) : (LocalSpec hs C).Domain → Prop
  | .inr (.inl t) => ∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q
  | _ => False

/-- The compared calls of either copy of the world. -/
def setupComparedWorldCall (phase : Phase) (D : C.Coalition) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => setupComparedCall prims (phase := phase) D t
  | .inl (.inr _) => False
  | .inr t => setupComparedCall prims (phase := phase) D t

/-- A programming query at a compared cell. -/
def setupComparedProgram (phase : Phase) (D : C.Coalition) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inr ⟨.inl t, _⟩) => ∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q
  | _ => False

theorem setupCompared_hash_step (phase : Phase) {D : C.Coalition} {β : Type} (t : ι) (s : hs.QueryCache)
    (k m : ℕ) (hno : ¬ SetupComparedCollision prims (phase := phase) D s)
    (hk : SetupComparedCount prims (phase := phase) D s k)
    (g : hs.Range t → hs.QueryCache → ProbComp (β × hs.QueryCache))
    (hg : ∀ u s', ¬ SetupComparedCollision prims (phase := phase) D s' →
      SetupComparedCount prims (phase := phase) D s' k →
      Pr{let z ← g u s'}[SetupComparedCollision prims (phase := phase) D z.2] ≤ seedGenBirthdayCost k m)
    (hg' : (∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q) → 0 < m ∧
      ∀ u s', ¬ SetupComparedCollision prims (phase := phase) D s' →
      SetupComparedCount prims (phase := phase) D s' (k + 1) →
      Pr{let z ← g u s'}[SetupComparedCollision prims (phase := phase) D z.2] ≤
        seedGenBirthdayCost (k + 1) (m - 1)) :
    Pr{let z ← (prims.hashAnswer t).run s >>= fun p => g p.1 p.2}[
      SetupComparedCollision prims (phase := phase) D z.2] ≤ seedGenBirthdayCost k m := by
  rcases hfix : prims.fixed t with _ | u
  · rw [show prims.hashAnswer t = hs.randomOracle t by simp [Dkg.hashAnswer, hfix]]
    cases hst : s t with
    | some u =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hst, pure_bind]
      exact hg u s hno hk
    | none =>
      have heq : (hs.randomOracle t).run s = (fun u => (u, s.cacheQuery t u)) <$> ($ᵗ hs.Range t) := by
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hst]
        rfl
      rw [heq, bind_map_left]
      by_cases hc : ∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q
      · obtain ⟨hm, hg''⟩ := hg' hc
        obtain ⟨q, rfl, -⟩ := hc
        have h := prEvent_bind_le_prEvent_add_of_support ($ᵗ hs.Range (prims.setupCell q))
          (fun u => g u (s.cacheQuery (prims.setupCell q) u))
          (fun u => SetupComparedCollision prims (phase := phase) D (s.cacheQuery (prims.setupCell q) u))
          (fun z => SetupComparedCollision prims (phase := phase) D z.2)
          (ε := seedGenBirthdayCost (k + 1) (m - 1))
          (fun u _ hu => hg'' u _ hu (setupComparedCount_insert prims (phase := phase) hk _ u))
        exact (h.trans (add_le_add (probEvent_setupComparedCollision_fresh prims (phase := phase) hno hk q)
          le_rfl)).trans (seedGenBirthdayCost_step k m hm)
      · push Not at hc
        exact prEvent_bind_le_of_forall_le _ _ _ fun u => hg u _
          (setupComparedCollision_insert_other prims (phase := phase) hno t (fun q hq he => hc q he hq) u)
          (setupComparedCount_insert_other prims (phase := phase) hk t (fun q hq he => hc q he hq) u)
  · rw [hashAnswer_of_isFixed prims hfix, StateT.run_pure, pure_bind]
    exact hg _ s hno hk

theorem setupCompared_local_step (phase : Phase) {D : C.Coalition} {β : Type} (t : (LocalSpec hs C).Domain)
    (s : hs.QueryCache) (k m : ℕ) (hno : ¬ SetupComparedCollision prims (phase := phase) D s)
    (hk : SetupComparedCount prims (phase := phase) D s k)
    (g : (LocalSpec hs C).Range t → hs.QueryCache → ProbComp (β × hs.QueryCache))
    (hg : ∀ u s', ¬ SetupComparedCollision prims (phase := phase) D s' →
      SetupComparedCount prims (phase := phase) D s' k →
      Pr{let z ← g u s'}[SetupComparedCollision prims (phase := phase) D z.2] ≤ seedGenBirthdayCost k m)
    (hg' : setupComparedCall prims (phase := phase) D t → 0 < m ∧
      ∀ u s', ¬ SetupComparedCollision prims (phase := phase) D s' →
      SetupComparedCount prims (phase := phase) D s' (k + 1) →
      Pr{let z ← g u s'}[SetupComparedCollision prims (phase := phase) D z.2] ≤
        seedGenBirthdayCost (k + 1) (m - 1)) :
    Pr{let z ← (prims.localAnswer t).run s >>= fun p => g p.1 p.2}[
      SetupComparedCollision prims (phase := phase) D z.2] ≤ seedGenBirthdayCost k m := by
  rcases t with n | t | x
  · have heq : (prims.localAnswer (.inl n)).run s =
        (fun u => (u, s)) <$> (OracleComp.lift (OracleSpec.query (spec := unifSpec) n)) := by
      simp [Primitives.localAnswer, unifFwdImpl]
    rw [heq]
    erw [bind_map_left]
    exact prEvent_bind_le_of_forall_le _ _ _ fun u => hg u s hno hk
  · exact setupCompared_hash_step prims (phase := phase) t s k m hno hk g hg hg'
  · change Pr{let z ← (prims.prgAnswer x).run s >>= fun p => g p.1 p.2}[
      SetupComparedCollision prims (phase := phase) D z.2] ≤ _
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
    exact setupCompared_hash_step prims (phase := phase) (prims.streamCell x.1.2) s k m hno hk
      (fun u s' => g (prims.aes.eval (prims.decode x.1.2 u) x.2) s') (fun u s' h₁ h₂ => hg _ s' h₁ h₂)
      (fun ⟨q, hq, hc⟩ => by
        obtain rfl := prims.setupCell_injective hq
        simp [SetupComparedCell] at hc)

/-- The birthday bound on the compared cells of a world computation. -/
theorem setupCompared_birthday (phase : Phase) {D : C.Coalition} {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ m s k, IsQueryBoundP oa (setupComparedWorldCall prims (phase := phase) D) m →
      IsQueryBoundP oa (setupComparedProgram prims (phase := phase) D) 0 →
      ¬ SetupComparedCollision prims (phase := phase) D s → SetupComparedCount prims (phase := phase) D s k →
      Pr{let z ← (simulateQ (prims.worldAnswer) oa).run s}[SetupComparedCollision prims (phase := phase) D z.2] ≤
        seedGenBirthdayCost k m := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m s k _ _ hno _
    simp [hno]
  | query_bind t f ih =>
    intro m s k hm hp hno hk
    rw [isQueryBoundP_query_bind_iff] at hm hp
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rcases t with (t | x) | t
    · change Pr{let z ← (prims.localAnswer t).run s >>= fun p => (simulateQ (prims.worldAnswer) (f p.1)).run p.2}[
        SetupComparedCollision prims (phase := phase) D z.2] ≤ _
      refine setupCompared_local_step prims (phase := phase) t s k m hno hk
        (fun u s' => (simulateQ (prims.worldAnswer) (f u)).run s') (fun u s' h₁ h₂ => ?_) (fun hc => ?_)
      · have hu := hm.2 u
        have hpu := hp.2 u
        simp only [setupComparedWorldCall, setupComparedProgram, ↓reduceIte] at hu hpu
        by_cases hct : setupComparedCall prims (phase := phase) D t
        · erw [ite_eq_left hct] at hu
          exact (ih u (m - 1) s' k hu hpu h₁ h₂).trans (by
            unfold seedGenBirthdayCost
            exact ENNReal.div_le_div_right (by gcongr <;> omega) _)
        · erw [ite_eq_right hct] at hu
          exact ih u m s' k hu hpu h₁ h₂
      · have hm' := hm.1.resolve_left (by simpa [setupComparedWorldCall] using hc)
        refine ⟨hm', fun u s' h₁ h₂ => ?_⟩
        have hu := hm.2 u
        have hpu := hp.2 u
        simp only [setupComparedWorldCall, setupComparedProgram, ↓reduceIte] at hu hpu
        erw [ite_eq_left hc] at hu
        exact ih u (m - 1) s' (k + 1) hu hpu h₁ h₂
    · have hx : ¬ setupComparedProgram prims (phase := phase) D (.inl (.inr x)) := by
        simpa using hp.1
      change Pr{let z ← (prims.programAnswer x).run s >>= fun p => (simulateQ (prims.worldAnswer) (f p.1)).run p.2}[
        SetupComparedCollision prims (phase := phase) D z.2] ≤ _
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hpr => ?_
      have hu := hm.2 p.1
      have hpu := hp.2 p.1
      simp only [setupComparedWorldCall, setupComparedProgram] at hu hpu
      erw [ite_eq_right not_false] at hu
      erw [ite_eq_right hx] at hpu
      refine ih p.1 m p.2 k hu hpu ?_ ?_
      · rcases x with ⟨t | y, u⟩
        · have ht : ∀ q, SetupComparedCell (phase := phase) D q → prims.setupCell q ≠ t :=
            fun q hq he => hx ⟨q, he, hq⟩
          simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
            pure_bind] at hpr
          split_ifs at hpr
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpr
            subst hpr
            exact hno
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hpr
            subst hpr
            exact setupComparedCollision_insert_other prims (phase := phase) hno t ht u
        · simp only [Primitives.programAnswer, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpr
          subst hpr
          exact hno
      · rcases x with ⟨t | y, u⟩
        · have ht : ∀ q, SetupComparedCell (phase := phase) D q → prims.setupCell q ≠ t :=
            fun q hq he => hx ⟨q, he, hq⟩
          simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
            pure_bind] at hpr
          split_ifs at hpr
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpr
            subst hpr
            exact hk
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hpr
            subst hpr
            exact setupComparedCount_insert_other prims (phase := phase) hk t ht u
        · simp only [Primitives.programAnswer, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpr
          subst hpr
          exact hk
    · change Pr{let z ← (prims.localAnswer t).run s >>= fun p => (simulateQ (prims.worldAnswer) (f p.1)).run p.2}[
        SetupComparedCollision prims (phase := phase) D z.2] ≤ _
      refine setupCompared_local_step prims (phase := phase) t s k m hno hk
        (fun u s' => (simulateQ (prims.worldAnswer) (f u)).run s') (fun u s' h₁ h₂ => ?_) (fun hc => ?_)
      · have hu := hm.2 u
        have hpu := hp.2 u
        simp only [setupComparedWorldCall, setupComparedProgram, ↓reduceIte] at hu hpu
        by_cases hct : setupComparedCall prims (phase := phase) D t
        · erw [ite_eq_left hct] at hu
          exact (ih u (m - 1) s' k hu hpu h₁ h₂).trans (by
            unfold seedGenBirthdayCost
            exact ENNReal.div_le_div_right (by gcongr <;> omega) _)
        · erw [ite_eq_right hct] at hu
          exact ih u m s' k hu hpu h₁ h₂
      · have hm' := hm.1.resolve_left (by simpa [setupComparedWorldCall] using hc)
        refine ⟨hm', fun u s' h₁ h₂ => ?_⟩
        have hu := hm.2 u
        have hpu := hp.2 u
        simp only [setupComparedWorldCall, setupComparedProgram, ↓reduceIte] at hu hpu
        erw [ite_eq_left hc] at hu
        exact ih u (m - 1) s' (k + 1) hu hpu h₁ h₂

theorem isQueryBoundP_free_setupCompared prims (phase : Phase) (D : C.Coalition) {β : Type} (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa (setupComparedCall prims (phase := phase) D) n) :
    IsQueryBoundP (free oa) (setupComparedWorldCall prims (phase := phase) D) n ∧ IsQueryBoundP (free oa) (setupComparedProgram prims (phase := phase) D) 0 := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact ⟨trivial, trivial⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec (RoSpec hs C)) _) >>= fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e]
    constructor
    · exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => (ih u _ (h.2 u)).1⟩
    · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [setupComparedProgram]), fun u => ?_⟩
      simpa [setupComparedProgram] using (ih u _ (h.2 u)).2

theorem isQueryBoundP_observe_setupCompared prims (phase : Phase) (D : C.Coalition) {β : Type} (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa (setupComparedCall prims (phase := phase) D) n) :
    IsQueryBoundP (observe oa) (setupComparedWorldCall prims (phase := phase) D) n ∧
      IsQueryBoundP (observe oa) (setupComparedProgram prims (phase := phase) D) 0 := by
  unfold observe
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact ⟨trivial, trivial⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, WriterT.run_bind, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    have hk (u : (LocalSpec hs C).Range t) := ih u _ (h.2 u)
    rcases t with t | (q | x)
    · simp only [WriterT.run_liftM, bind_map_left]
      rw [adversary_query]
      constructor
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (by simp [setupComparedWorldCall, setupComparedCall]), fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).1
        simp only [setupComparedCall, setupComparedWorldCall, ↓reduceIte] at hu ⊢
        exact hu
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [setupComparedProgram]), fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).2
        simp only [setupComparedProgram, ↓reduceIte] at hu ⊢
        exact hu
    · simp only [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell, WriterT.run_pure, bind_assoc,
        bind_map_left, map_pure, pure_bind]
      rw [adversary_query]
      constructor
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨by simpa [setupComparedWorldCall, setupComparedCall] using h.1, fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).1
        simp only [setupComparedCall, setupComparedWorldCall] at hu ⊢
        exact hu
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [setupComparedProgram]), fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).2
        simp only [setupComparedProgram, ↓reduceIte] at hu ⊢
        exact hu
    · simp only [WriterT.run_liftM, bind_map_left]
      rw [adversary_query]
      constructor
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (by simp [setupComparedWorldCall, setupComparedCall]), fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).1
        simp only [setupComparedCall, setupComparedWorldCall, ↓reduceIte] at hu ⊢
        exact hu
      · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [setupComparedProgram]), fun u => ?_⟩
        rw [isQueryBoundP_map_iff]
        have hu := (hk u).2
        simp only [setupComparedProgram, ↓reduceIte] at hu ⊢
        exact hu

theorem setupComparedCall_counted (phase : Phase) (D : C.Coalition) (t : (LocalSpec hs C).Domain)
    (h : setupComparedCall prims (phase := phase) D t) : prims.Counted t := by
  rcases t with t | (t | x)
  · exact h.elim
  · obtain ⟨q, rfl, -⟩ := h
    simp [Primitives.Counted, prims.fixed_setupCell]
  · exact h.elim


theorem isQueryBoundP_setupCompared_of_counted (phase : Phase) (D : C.Coalition) {β : Type} (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa prims.Counted n) : IsQueryBoundP oa (setupComparedCall prims (phase := phase) D) n :=
  h.of_imp (setupComparedCall_counted prims (phase := phase) D)

theorem isQueryBoundP_setupCompared_setup (phase : Phase) (D : C.Coalition) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + hs) Seed) (hq : setupCall prims.real q = some oa) :
    IsQueryBoundP (liftStreams (C := C) oa) (setupComparedCall prims (phase := phase) D)
      (if SetupComparedCell (phase := phase) D q then 1 else 0) := by
  rw [prims.setup_eq q oa hq]
  have e : liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q) =
      (liftM ((LocalSpec hs C).query (.inr (.inl (prims.setupCell q)))) : OracleComp (LocalSpec hs C) _) >>=
        fun u => pure (prims.setupEquiv q u) := by
    simp [liftStreams, Primitives.setupQuery, map_eq_bind_pure_comp]
  rw [e]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => trivial⟩
  by_cases hc : SetupComparedCell (phase := phase) D q
  · simp [setupComparedCall, hc]
  · simp only [hc, ite_false]
    refine Or.inl ?_
    rintro ⟨q', hq', hc'⟩
    obtain rfl := prims.setupCell_injective hq'
    exact hc hc'


theorem seedGenIsQueryBoundP_sequenceFin_sum {κ β : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p] :
    ∀ {N : ℕ} (f : Fin N → OracleComp spec β) (b : Fin N → ℕ), (∀ i, IsQueryBoundP (f i) p (b i)) →
      IsQueryBoundP (OverPermutation.sequenceFin f) p (∑ i, b i)
  | 0, f, b, _ => by simp [OverPermutation.sequenceFin]
  | N + 1, f, b, h => by
    simp only [OverPermutation.sequenceFin]
    rw [Fin.sum_univ_succ, ← Nat.add_zero (∑ i : Fin N, b i.succ)]
    exact isQueryBoundP_bind (h 0) fun _ _ => isQueryBoundP_bind
      (seedGenIsQueryBoundP_sequenceFin_sum (fun i : Fin N => f i.succ) (fun i => b i.succ) fun i => h i.succ)
      fun _ _ => isQueryBoundP_pure _ _ 0

theorem seedGenIsQueryBoundP_listMapM {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]
    {f : α → OracleComp spec β} {k : α → ℕ} (h : ∀ x, IsQueryBoundP (f x) p (k x)) (xs : List α) :
    IsQueryBoundP (xs.mapM f) p ((xs.map k).sum) := by
  induction xs with
  | nil => simp [List.mapM_nil]
  | cons a xs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons, ← Nat.add_zero (xs.map k).sum]
    exact isQueryBoundP_bind (h a) fun y _ => isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0

theorem isQueryBoundP_setupCompared_derive (phase : Phase) (D : C.Coalition) (i : C.Party)
    (view : C.Party → Parts C) :
    IsQueryBoundP ((deriveKeys prims.hash phase i view)) (setupComparedCall prims (phase := phase) D) 0 := by
  have hd (kind : KeyKind) (values : List Seed) :
      IsQueryBoundP (prims.hash.derive phase kind values) (setupComparedCall prims (phase := phase) D) 0 := by
    exact (isQueryBoundP_setupCompared_setup prims (phase := phase) D (.derive phase kind values) _ rfl).mono
      (by simp [SetupComparedCell])
  have hmap {α : Type} (l : List α) (f : α → OracleComp (LocalSpec hs C) Seed)
      (hf : ∀ a, IsQueryBoundP (f a) (setupComparedCall prims (phase := phase) D) 0) :
      IsQueryBoundP (l.mapM f) (setupComparedCall prims (phase := phase) D) 0 := by
    simpa using seedGenIsQueryBoundP_listMapM (k := fun _ => 0) hf l
  unfold deriveKeys
  dsimp only
  split_ifs
  · refine (isQueryBoundP_bind (n := 0) (m := 0) (hd _ _) fun _ _ => ?_).mono (by simp)
    refine (isQueryBoundP_bind (n := 0) (m := 0) (hmap _ _ fun T => ?_) fun _ _ => ?_).mono (by simp)
    · split_ifs
      · exact hd _ _
      · exact isQueryBoundP_pure _ _ 0
    refine (isQueryBoundP_bind (n := 0) (m := 0) (hmap _ _ fun j => ?_) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp)
    split
    · exact isQueryBoundP_pure _ _ 0
    · exact hd _ _
  · refine (isQueryBoundP_bind (n := 0) (m := 0) (hmap _ _ fun T => ?_) fun _ _ => ?_).mono (by simp)
    · split_ifs
      · exact hd _ _
      · exact isQueryBoundP_pure _ _ 0
    refine (isQueryBoundP_bind (n := 0) (m := 0) (hmap _ _ fun j => ?_) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp)
    split
    · exact isQueryBoundP_pure _ _ 0
    · exact hd _ _

theorem isQueryBoundP_setupCompared_hashes (phase : Phase) (D : C.Coalition) (qs : C.Party → SetupQuery C)
    (oa : C.Party → OracleComp (unifSpec + hs) Seed) (hq : ∀ j, setupCall prims.real (qs j) = some (oa j)) (b : ℕ)
    (hb : ((C.parties.map fun j => if SetupComparedCell (phase := phase) D (qs j) then 1 else 0).sum) ≤ b) :
    IsQueryBoundP (C.parties.mapM fun j => liftStreams (C := C) (oa j)) (setupComparedCall prims (phase := phase) D) b :=
  (seedGenIsQueryBoundP_listMapM (fun j => isQueryBoundP_setupCompared_setup prims (phase := phase) D (qs j) _ (hq j))
    C.parties).mono hb


theorem seedGenParties_sum_le_card (f : C.Party → ℕ) (hf : ∀ j, f j ≤ 1) :
    (C.parties.map f).sum ≤ C.n := by
  have h := List.sum_le_length_nsmul (C.parties.map f) 1 (by simpa using fun j _ => hf j)
  simpa [Committee.parties] using h

theorem seedGenParties_sum_corrupt (D : C.Coalition) :
    (C.parties.map fun j => if j ∈ D.1 then 1 else 0).sum = D.1.card := by
  simp only [Committee.parties]
  rw [← Fin.sum_univ_def]
  simp

theorem isQueryBoundP_setupCompared_revealCompute (phase : Phase) (D : C.Coalition) (i : C.Party) (own : Parts C)
    (committed revealed : Mail C E) :
    IsQueryBoundP (setupRevealCompute prims phase i own committed revealed) (setupComparedCall prims (phase := phase) D) (D.1.card + C.n) := by
  unfold setupRevealCompute
  split
  · trivial
  · refine isQueryBoundP_bind (isQueryBoundP_setupCompared_hashes prims (phase := phase) D
    (fun j => .commit phase j i (Msg.hashesOf (revealed j)))
    (fun j => prims.real.commit phase j i (Msg.hashesOf (revealed j))) (fun _ => rfl) D.1.card ?_) fun _ _ => ?_
    · rw [← seedGenParties_sum_corrupt D]
      apply le_of_eq
      congr 1
      apply List.map_congr_left
      intro j _
      by_cases hj : j ∈ D.1 <;> simp [SetupComparedCell, hj]
    · rw [← Nat.zero_add C.n]
      split
      · trivial
      · exact isQueryBoundP_bind (isQueryBoundP_setupCompared_derive prims (phase := phase) D _ _) fun keys _ => by
          rw [← Nat.add_zero C.n]
          refine isQueryBoundP_bind ?_ fun _ _ => trivial
          unfold sharedQueries
          exact isQueryBoundP_setupCompared_hashes prims (phase := phase) D
            (fun j => .sharedKeys phase ((sharedTerms i j).map keys.2.1))
            (fun j => prims.real.sharedKeys phase ((sharedTerms i j).map keys.2.1)) (fun _ => rfl) C.n
            (seedGenParties_sum_le_card _ fun j => by split <;> omega)

theorem isQueryBoundP_setupCompared_revealComputations (phase : Phase) (D : C.Coalition) (parts : C.Party → Parts C)
    (committed sent : C.Party → Mail C E) :
    IsQueryBoundP (setupRevealComputations prims phase D parts committed sent) (setupComparedCall prims (phase := phase) D) (C.n * C.n) := by
  unfold setupRevealComputations
  refine (seedGenIsQueryBoundP_sequenceFin_sum _ (fun i => if i ∈ D.1 then 0 else D.1.card + C.n) fun i => ?_).mono ?_
  · split
    · trivial
    · rename_i h
      rw [ite_eq_right (fun hi => h (Or.inl hi))]
      exact isQueryBoundP_setupCompared_revealCompute prims (phase := phase) D i (parts i) (committed i) _
  · rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, zero_add, smul_eq_mul]
    have hc : (Finset.univ.filter fun i => i ∉ D.1).card = C.n - D.1.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [Committee.n]
    rw [hc]
    have hd : D.1.card ≤ C.n := by
      have := Finset.card_le_univ D.1
      simpa [Committee.n] using this
    obtain ⟨e, he⟩ : ∃ e, C.n = D.1.card + e := ⟨C.n - D.1.card, by omega⟩
    rw [he, Nat.add_sub_cancel_left]
    nlinarith

theorem isQueryBoundP_setupCompared_post (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) (state : A.State)
    (parts : C.Party → Parts C) (committed : C.Party → Mail C E) :
    IsQueryBoundP (setupPostTraced prims (phase := phase) D A state parts committed) (setupComparedCall prims (phase := phase) D) (step + (C.n * C.n + step)) := by
  unfold setupPostTraced
  split
  · trivial
  · refine isQueryBoundP_bind (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ _ (hround _ _)) fun r _ => ?_
    refine isQueryBoundP_bind (isQueryBoundP_setupCompared_revealComputations prims (phase := phase) D parts committed r.2) fun data _ => ?_
    rw [← Nat.add_zero step]
    refine isQueryBoundP_bind ?_ fun _ _ => trivial
    unfold setupFinishLocal
    split
    · trivial
    · rw [← Nat.add_zero step]
      exact isQueryBoundP_bind (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ _ (hround _ _)) fun _ _ => trivial

theorem isQueryBoundP_setupCompared_program (phase : Phase) (D : C.Coalition) (q : SetupQuery C) (v : Seed)
    (hq : ¬ SetupComparedCell (phase := phase) D q) :
    IsQueryBoundP (programSeed prims q v) (setupComparedWorldCall prims (phase := phase) D) 0 ∧
      IsQueryBoundP (programSeed prims q v) (setupComparedProgram prims (phase := phase) D) 0 := by
  have e : programSeed prims q v = (liftM ((WorldSpec (RoSpec hs C)).query
      (.inl (.inr ⟨.inl (prims.setupCell q), (prims.setupEquiv q).symm v⟩))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) >>= pure := by
    rw [bind_pure]
    rfl
  rw [e]
  refine ⟨(isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [setupComparedWorldCall]), fun _ => trivial⟩,
    (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl ?_, fun _ => trivial⟩⟩
  rintro ⟨q', hq', hc'⟩
  obtain rfl := prims.setupCell_injective hq'
  exact hq hc'


theorem isQueryBoundP_setupCompared_programs (phase : Phase) {κ : Type} (D : C.Coalition) (l : List κ) (q : κ → SetupQuery C)
    (v : κ → Seed) (hq : ∀ i, ¬ SetupComparedCell (phase := phase) D (q i)) :
    IsQueryBoundP (l.mapM fun i => programSeed prims (q i) (v i)) (setupComparedWorldCall prims (phase := phase) D) 0 ∧
      IsQueryBoundP (l.mapM fun i => programSeed prims (q i) (v i)) (setupComparedProgram prims (phase := phase) D) 0 := by
  constructor
  · simpa using seedGenIsQueryBoundP_listMapM (k := fun _ => 0)
      (fun i => (isQueryBoundP_setupCompared_program prims (phase := phase) D (q i) (v i) (hq i)).1) l
  · simpa using seedGenIsQueryBoundP_listMapM (k := fun _ => 0)
      (fun i => (isQueryBoundP_setupCompared_program prims (phase := phase) D (q i) (v i) (hq i)).2) l

/-- The programming of `P` makes no compared call and no compared program. -/
theorem isQueryBoundP_setupCompared_programParameter (phase : Phase) (D : C.Coalition) (q : SetupQuery C) (v : Seed)
    (hq : ¬ SetupComparedCell phase D q) :
    IsQueryBoundP (programParameter prims phase q v) (setupComparedWorldCall prims phase D) 0 ∧
      IsQueryBoundP (programParameter prims phase q v) (setupComparedProgram prims phase D) 0 := by
  cases phase
  · exact isQueryBoundP_setupCompared_program prims (phase := .seedGen) D q v hq
  · exact ⟨trivial, trivial⟩

theorem isQueryBoundP_setupCompared_programOk (phase : Phase) (D : C.Coalition) (parts : C.Party → Parts C) (log : CallLog hs)
    (sent : C.Party → Mail C E) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (high : Seed) :
    IsQueryBoundP (setupProgramOk prims (phase := phase) D parts log sent parameter seeds pairs high) (setupComparedWorldCall prims (phase := phase) D) 0 ∧
      IsQueryBoundP (setupProgramOk prims (phase := phase) D parts log sent parameter seeds pairs high) (setupComparedProgram prims (phase := phase) D) 0 := by
  have hd (k : KeyKind) (values : List Seed) : ¬ SetupComparedCell (phase := phase) D (.derive phase k values) := by
    simp [SetupComparedCell]
  have h₁ := isQueryBoundP_setupCompared_programParameter prims phase D (.derive phase .parameter (C.parties.map fun j =>
    (setupProgramView prims phase D parts log sent (seedGenFirstHonest D Finset.univ) j).parameter))
    (seedGenFullParameter high parameter) (hd _ _)
  have h₂ := isQueryBoundP_setupCompared_programs prims (phase := phase) D (seedGenKnownCoordinates D)
    (setupTermProgrammingInput phase D (setupProgramView prims phase D parts log sent)) seeds (fun _ => hd _ _)
  have h₃ := isQueryBoundP_setupCompared_programs prims (phase := phase) D (seedGenCrossCoordinates D)
    (setupPairProgrammingInput phase D (setupProgramView prims phase D parts log sent)) pairs (fun _ => hd _ _)
  unfold setupProgramOk
  constructor
  · exact isQueryBoundP_bind (m := 0) h₁.1 fun _ _ => isQueryBoundP_bind (m := 0) h₂.1 fun _ _ =>
      isQueryBoundP_bind (m := 0) h₃.1 fun _ _ => trivial
  · exact isQueryBoundP_bind (m := 0) h₁.2 fun _ _ => isQueryBoundP_bind (m := 0) h₂.2 fun _ _ =>
      isQueryBoundP_bind (m := 0) h₃.2 fun _ _ => trivial

theorem isQueryBoundP_setupCompared_commitments (phase : Phase) (D : C.Coalition) (parts : C.Party → Parts C) :
    IsQueryBoundP (setupInitialCommitments prims phase D parts) (setupComparedCall prims (phase := phase) D) 0 := by
  unfold setupInitialCommitments
  refine (seedGenIsQueryBoundP_sequenceFin_sum _ (fun _ => 0) fun i => ?_).mono (by simp)
  split
  · trivial
  · rename_i hi
    exact isQueryBoundP_setupCompared_hashes prims (phase := phase) D
      (fun j => .commit phase i j (revealTo phase (parts i) i j))
      (fun j => prims.real.commit phase i j (revealTo phase (parts i) i j)) (fun _ => rfl) 0
      (by simp [SetupComparedCell, hi])

theorem isQueryBoundP_setupCompared_sample (phase : Phase) (D : C.Coalition) {β : Type} (p : ProbComp β) :
    IsQueryBoundP (free (liftComp p (LocalSpec hs C))) (setupComparedWorldCall prims (phase := phase) D) 0 ∧
      IsQueryBoundP (free (liftComp p (LocalSpec hs C))) (setupComparedProgram prims (phase := phase) D) 0 :=
  isQueryBoundP_free_setupCompared prims (phase := phase) D _ 0 (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ 0 (isQueryBoundP_liftComp_counted prims p))

theorem isQueryBoundP_setupCompared_knownGame (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (start step : ℕ)
    (hstart : IsQueryBoundP A.start prims.Counted start)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) :
    IsQueryBoundP (setupKnownGame prims (phase := phase) D A x) (setupComparedWorldCall prims (phase := phase) D) (start + 3 * step + C.n * C.n) ∧
      IsQueryBoundP (setupKnownGame prims (phase := phase) D A x) (setupComparedProgram prims (phase := phase) D) 0 := by
  have o₁ := isQueryBoundP_observe_setupCompared prims (phase := phase) D _ _ (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ _ hstart)
  unfold setupKnownGame
  constructor
  · refine (isQueryBoundP_bind o₁.1 fun _ _ => isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_free_setupCompared prims (phase := phase) D _ _ (isQueryBoundP_setupCompared_commitments prims (phase := phase) D _)).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_observe_setupCompared prims (phase := phase) D _ _
        (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ _ (hround _ _))).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_programOk prims (phase := phase) D _ _ _ _ _ _ _).1 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_free_setupCompared prims (phase := phase) D _ _
        (isQueryBoundP_setupCompared_post prims (phase := phase) D A step hround _ _ _)).1 fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by ring_nf; omega)
  · refine (isQueryBoundP_bind o₁.2 fun _ _ => isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_free_setupCompared prims (phase := phase) D _ _ (isQueryBoundP_setupCompared_commitments prims (phase := phase) D _)).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_observe_setupCompared prims (phase := phase) D _ _
        (isQueryBoundP_setupCompared_of_counted prims (phase := phase) D _ _ (hround _ _))).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_setupCompared_programOk prims (phase := phase) D _ _ _ _ _ _ _).2 fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_free_setupCompared prims (phase := phase) D _ _
        (isQueryBoundP_setupCompared_post prims (phase := phase) D A step hround _ _ _)).2 fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by simp)

/-- A cell that was empty in `b` holds its target answer in `s`. -/
def SeedGenTargetHit (target : SetupQuery C → Option Seed) (b s : hs.QueryCache) : Prop :=
  ∃ x c, target x = some c ∧ b (prims.setupCell x) = none ∧
    s (prims.setupCell x) = some ((prims.setupEquiv x).symm c)

theorem setupTarget_hash_step (phase : Phase) {D : C.Coalition} {β : Type} (target : SetupQuery C → Option Seed)
    (htarget : ∀ x, target x ≠ none → SetupComparedCell (phase := phase) D x) (b : hs.QueryCache) (t : ι)
    (s : hs.QueryCache) (m : ℕ) (hno : ¬ SeedGenTargetHit prims target b s)
    (g : hs.Range t → hs.QueryCache → ProbComp (β × hs.QueryCache))
    (hg : ∀ u s', ¬ SeedGenTargetHit prims target b s' →
      Pr{let z ← g u s'}[SeedGenTargetHit prims target b z.2] ≤ (m : ℝ≥0∞) / Fintype.card Seed)
    (hg' : (∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q) → 0 < m ∧
      ∀ u s', ¬ SeedGenTargetHit prims target b s' →
      Pr{let z ← g u s'}[SeedGenTargetHit prims target b z.2] ≤ ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card Seed) :
    Pr{let z ← (prims.hashAnswer t).run s >>= fun p => g p.1 p.2}[SeedGenTargetHit prims target b z.2] ≤
      (m : ℝ≥0∞) / Fintype.card Seed := by
  rcases hfix : prims.fixed t with _ | u
  · rw [show prims.hashAnswer t = hs.randomOracle t by simp [Dkg.hashAnswer, hfix]]
    cases hst : s t with
    | some u =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hst, pure_bind]
      exact hg u s hno
    | none =>
      have heq : (hs.randomOracle t).run s = (fun u => (u, s.cacheQuery t u)) <$> ($ᵗ hs.Range t) := by
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hst]
        rfl
      rw [heq, bind_map_left]
      by_cases hc : ∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q
      · obtain ⟨hm, hg''⟩ := hg' hc
        obtain ⟨q, rfl, -⟩ := hc
        have hnew (u : hs.Range (prims.setupCell q))
            (hh : SeedGenTargetHit prims target b (s.cacheQuery (prims.setupCell q) u)) :
            target q = some (prims.setupEquiv q u) := by
          obtain ⟨x, c, hx, hb, hc⟩ := hh
          by_cases hxq : x = q
          · subst hxq
            rw [QueryCache.cacheQuery_self, Option.some.injEq] at hc
            rw [hx, hc, Equiv.apply_symm_apply]
          · rw [QueryCache.cacheQuery_of_ne s _ (prims.setupCell_injective.ne hxq)] at hc
            exact absurd ⟨x, c, hx, hb, hc⟩ hno
        have h := prEvent_bind_le_prEvent_add_of_support ($ᵗ hs.Range (prims.setupCell q))
          (fun u => g u (s.cacheQuery (prims.setupCell q) u))
          (fun u => SeedGenTargetHit prims target b (s.cacheQuery (prims.setupCell q) u))
          (fun z => SeedGenTargetHit prims target b z.2)
          (ε := ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card Seed)
          (fun u _ hu => hg'' u _ hu)
        have hfresh : Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[
            SeedGenTargetHit prims target b (s.cacheQuery (prims.setupCell q) u)] ≤
            (1 : ℝ≥0∞) / Fintype.card Seed := by
          refine (prEvent_mono _ _ (fun u => target q = some (prims.setupEquiv q u))
            fun u hu => hnew u hu).trans ?_
          have he : Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[target q = some (prims.setupEquiv q u)] =
              Pr{let v ← $ᵗ Seed}[target q = some v] := by
            rw [← (prims.setupEquiv_uniform q).prEvent_eq, prEvent_map]
          rw [he]
          cases ht : target q with
          | none =>
            exact (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun v _ h =>
              nomatch h)).trans zero_le
          | some c =>
            simp only [Option.some.injEq]
            rw [SampleableType.prEvent_uniformSample]
            apply ENNReal.div_le_div_right
            exact_mod_cast (Finset.card_le_one.mpr fun a ha b hb => by
              simp only [Finset.mem_filter] at ha hb
              exact ha.2.symm.trans hb.2)
        refine (h.trans (add_le_add hfresh le_rfl)).trans (le_of_eq ?_)
        rw [← ENNReal.add_div]
        congr 1
        norm_cast
        omega
      · push Not at hc
        refine prEvent_bind_le_of_forall_le _ _ _ fun u => hg u _ ?_
        rintro ⟨x, c, hx, hb, hc'⟩
        by_cases hxt : prims.setupCell x = t
        · exact hc x hxt (htarget x (by rw [hx]; simp))
        · rw [QueryCache.cacheQuery_of_ne s _ hxt] at hc'
          exact hno ⟨x, c, hx, hb, hc'⟩
  · rw [hashAnswer_of_isFixed prims hfix, StateT.run_pure, pure_bind]
    exact hg _ s hno

/-- A local computation with at most `m` compared calls fills a target cell with its target answer
with probability at most `m / 2^256`. -/
theorem setupTarget_local (phase : Phase) {D : C.Coalition} (target : SetupQuery C → Option Seed)
    (htarget : ∀ x, target x ≠ none → SetupComparedCell (phase := phase) D x) (b : hs.QueryCache) {α : Type}
    (oa : OracleComp (LocalSpec hs C) α) :
    ∀ m s, IsQueryBoundP oa (setupComparedCall prims (phase := phase) D) m →
      ¬ SeedGenTargetHit prims target b s →
      Pr{let z ← (simulateQ (prims.localAnswer) oa).run s}[SeedGenTargetHit prims target b z.2] ≤
        (m : ℝ≥0∞) / Fintype.card Seed := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m s _ hno
    refine le_trans (le_of_eq ?_) zero_le
    simp only [simulateQ_pure, StateT.run_pure]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => by
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hno h
  | query_bind t f ih =>
    intro m s hm hno
    rw [isQueryBoundP_query_bind_iff] at hm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rcases t with n | t | x
    · have heq : (prims.localAnswer (.inl n)).run s =
          (fun u => (u, s)) <$> (OracleComp.lift (OracleSpec.query (spec := unifSpec) n)) := by
        simp [Primitives.localAnswer, unifFwdImpl]
      change Pr{let z ← (prims.localAnswer (.inl n)).run s >>= fun p =>
        (simulateQ (prims.localAnswer) (f p.1)).run p.2}[SeedGenTargetHit prims target b z.2] ≤ _
      rw [heq]
      erw [bind_map_left]
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ih u m s ?_ hno
      simpa [setupComparedCall] using hm.2 u
    · change Pr{let z ← (prims.hashAnswer t).run s >>= fun p =>
        (simulateQ (prims.localAnswer) (f p.1)).run p.2}[SeedGenTargetHit prims target b z.2] ≤ _
      refine setupTarget_hash_step prims (phase := phase) target htarget b t s m hno
        (fun u s' => (simulateQ (prims.localAnswer) (f u)).run s') (fun u s' h => ?_) (fun hc => ?_)
      · have hu := hm.2 u
        simp only [setupComparedCall] at hu
        by_cases hct : ∃ q, prims.setupCell q = t ∧ SetupComparedCell (phase := phase) D q
        · erw [ite_eq_left hct] at hu
          exact (ih u (m - 1) s' hu h).trans (ENNReal.div_le_div_right (by exact_mod_cast Nat.sub_le m 1) _)
        · erw [ite_eq_right hct] at hu
          exact ih u m s' hu h
      · have hm' := hm.1.resolve_left (by simpa [setupComparedCall] using hc)
        refine ⟨hm', fun u s' h => ?_⟩
        have hu := hm.2 u
        simp only [setupComparedCall] at hu
        erw [ite_eq_left hc] at hu
        exact ih u (m - 1) s' hu h
    · change Pr{let z ← (prims.prgAnswer x).run s >>= fun p =>
        (simulateQ (prims.localAnswer) (f p.1)).run p.2}[SeedGenTargetHit prims target b z.2] ≤ _
      simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
      refine setupTarget_hash_step prims (phase := phase) target htarget b (prims.streamCell x.1.2) s m hno
        (fun u s' => (simulateQ (prims.localAnswer) (f (prims.aes.eval (prims.decode x.1.2 u) x.2))).run s')
        (fun u s' h => ih _ m s' ?_ h) (fun ⟨q, hq, hc⟩ => by
          obtain rfl := prims.setupCell_injective hq
          simp [SetupComparedCell] at hc)
      simpa [setupComparedCall] using hm.2 _

/-- Every cell that an observed computation fills is logged, except a stream key. -/
theorem seedGenObserve_new_logged {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) (observe oa)).run s) →
      ∀ q : ι, s q = none → z.2 q ≠ none → (∃ y, (⟨q, y⟩ : (t : ι) × hs.Range t) ∈ z.1.2) ∨
        ∃ k, q = prims.streamCell k := by
  unfold observe
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz q hq hz'
    simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact absurd hq hz'
  | query_bind t k ih =>
    intro s z hz q hq hz'
    simp only [simulateQ_bind, WriterT.run_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
      simulateQ_map, StateT.run_map, support_map, Set.mem_image, simulateQ_query, OracleQuery.cont_query,
      OracleQuery.input_query, id_map] at hz
    obtain ⟨p, hp, w, hw, rfl⟩ := hz
    cases hpq : p.2 q with
    | none =>
      rcases ih _ p.2 w hw q hpq hz' with ⟨y, hy⟩ | h
      · exact Or.inl ⟨y, List.mem_append_right _ hy⟩
      · exact Or.inr h
    | some v =>
      rcases t with t | (q' | x)
      · simp at hp
        obtain ⟨a, b, hp', rfl⟩ := hp
        rw [ThresholdLeanXmssSecurity.simulateQ_world_adversary'] at hp'
        simp [Primitives.localAnswer, unifFwdImpl] at hp'
        obtain ⟨u, rfl⟩ := hp'
        simp only at hpq
        rw [hq] at hpq
        cases hpq
      · simp [ThresholdLeanXmssSecurity.simulateQ_world_adversary'] at hp
        obtain ⟨a, b, hp', rfl⟩ := hp
        by_cases hqq : q = q'
        · subst hqq
          exact Or.inl ⟨a, List.mem_append_left _ (by simp)⟩
        · rcases hfix : prims.fixed q' with _ | u
          · have hp'' : (a, b) ∈ support ((hs.randomOracle q').run s) := by
              simpa [Primitives.localAnswer, Dkg.hashAnswer, hfix] using hp'
            have := (randomOracle_support q' s (a, b) hp'').2.2 q hqq
            simp only at hpq
            rw [this, hq] at hpq
            cases hpq
          · have hp'' : (a, b) ∈ support ((pure u : StateT hs.QueryCache ProbComp _).run s) := by
              simpa [Primitives.localAnswer, Dkg.hashAnswer, hfix] using hp'
            simp at hp''
            obtain ⟨-, rfl⟩ := hp''
            simp only at hpq
            rw [hq] at hpq
            cases hpq
      · simp at hp
        obtain ⟨a, b, hp', rfl⟩ := hp
        rw [ThresholdLeanXmssSecurity.simulateQ_world_adversary'] at hp'
        simp only [OracleComp.lift, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query] at hp'
        erw [id_map] at hp'
        change (a, b) ∈ support ((prims.prgAnswer x).run s) at hp'
        unfold Primitives.prgAnswer at hp'
        simp only [StateT.run_bind, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure,
          Set.mem_singleton_iff] at hp'
        obtain ⟨p'', hp'', he⟩ := hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        by_cases hqq : q = prims.streamCell x.1.2
        · exact Or.inr ⟨_, hqq⟩
        · rw [prims.hashAnswer_setupCell] at hp''
          have := (randomOracle_support _ s p'' hp'').2.2 q hqq
          simp only at hpq
          rw [this, hq] at hpq
          cases hpq

theorem localAnswer_setupCompared_unchanged (phase : Phase) (D : C.Coalition) (t : (LocalSpec hs C).Domain)
    (ht : ¬ setupComparedCall prims (phase := phase) D t) (s : hs.QueryCache)
    (p : (LocalSpec hs C).Range t × hs.QueryCache)
    (hp : p ∈ support ((prims.localAnswer t).run s)) (x : SetupQuery C) (hx : SetupComparedCell (phase := phase) D x) :
    p.2 (prims.setupCell x) = s (prims.setupCell x) := by
  rcases t with n | q | y
  · simp [Primitives.localAnswer, unifFwdImpl] at hp
    obtain ⟨u, rfl⟩ := hp
    rfl
  · have hxq : prims.setupCell x ≠ q := fun he => ht ⟨x, he, hx⟩
    change p ∈ support ((prims.hashAnswer q).run s) at hp
    rcases hfix : prims.fixed q with _ | u
    · rw [show prims.hashAnswer q = hs.randomOracle q by simp [Dkg.hashAnswer, hfix]] at hp
      exact (randomOracle_support q s p hp).2.2 _ hxq
    · rw [hashAnswer_of_isFixed prims hfix] at hp
      simp at hp
      rw [hp]
  · change p ∈ support ((prims.prgAnswer y).run s) at hp
    unfold Primitives.prgAnswer at hp
    rw [StateT.run_bind] at hp
    simp only [support_bind] at hp
    obtain ⟨p', hp', hp⟩ := Set.mem_iUnion₂.mp hp
    simp only [StateT.run_pure, support_pure] at hp
    subst hp
    have hxq : prims.setupCell x ≠ prims.streamCell y.1.2 := fun he => by
      obtain rfl := prims.setupCell_injective he
      simp [SetupComparedCell] at hx
    rw [prims.hashAnswer_setupCell] at hp'
    exact (randomOracle_support _ s p' hp').2.2 _ hxq

/-- A world computation with no compared call and no compared programming leaves every compared
cell unchanged. -/
theorem setupCompared_unchanged (phase : Phase) {D : C.Coalition} {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    IsQueryBoundP oa (setupComparedWorldCall prims (phase := phase) D) 0 →
      IsQueryBoundP oa (setupComparedProgram prims (phase := phase) D) 0 →
      ∀ s z, z ∈ support ((simulateQ (prims.worldAnswer) oa).run s) →
        ∀ x, SetupComparedCell (phase := phase) D x → z.2 (prims.setupCell x) = s (prims.setupCell x) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ s z hz x _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t f ih =>
    intro hm hp s z hz x hx
    rw [isQueryBoundP_query_bind_iff] at hm hp
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp', hz⟩ := hz
    have hc : ¬ setupComparedWorldCall prims (phase := phase) D t := fun h => by
      simpa using hm.1.resolve_left (not_not.mpr h)
    have hpr : ¬ setupComparedProgram prims (phase := phase) D t := fun h => by
      simpa using hp.1.resolve_left (not_not.mpr h)
    have hmu := hm.2 p.1
    have hpu := hp.2 p.1
    simp only [ite_eq_right hc, ite_eq_right hpr] at hmu hpu
    rw [ih p.1 hmu hpu p.2 z hz x hx]
    rcases t with (t | y) | t
    · exact localAnswer_setupCompared_unchanged prims (phase := phase) D t hc s p hp' x hx
    · change p ∈ support ((prims.programAnswer y).run s) at hp'
      rcases y with ⟨t | y, u⟩
      · have hy : prims.setupCell x ≠ t := fun he => hpr ⟨x, he, hx⟩
        simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
          pure_bind] at hp'
        split_ifs at hp'
        · simp only [StateT.run_pure, support_pure] at hp'
          rw [hp']
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure] at hp'
          rw [hp']
          exact QueryCache.cacheQuery_of_ne s _ hy
      · simp only [Primitives.programAnswer, StateT.run_pure, support_pure] at hp'
        rw [hp']
    · exact localAnswer_setupCompared_unchanged prims (phase := phase) D t hc s p hp' x hx

/-- The transcript before the last two rounds. -/
structure SeedGenKnownPre (hs : OracleSpec ι) (C : Committee) (E σ : Type) where
  parameter : PublicParam
  seeds : C.Term → Seed
  pairs : C.Pair → Seed
  parts : C.Party → Parts C
  log : CallLog hs
  sent : C.Party → Mail C E
  commitments : C.Party → List Seed
  ok : Bool
  state : σ

/-- The common game up to the programming block. -/
def setupKnownPrefix (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (_x : C.Party → Unit) : OracleComp (WorldSpec (RoSpec hs C)) (SeedGenKnownPre hs C E A.State) := do
  let (state, log) ← observe (A.start)
  let (parameter, seeds, pairs) ← free (liftComp (setupDealerSamples (C := C) phase) (LocalSpec hs C))
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts : ProbComp (Parts C)))
    (LocalSpec hs C))
  let commitments ← free (setupInitialCommitments prims phase D parts)
  let ((st, sent), calls) ← observe (A.round state fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
    commitOutbox i (commitments i) c else none)
  let high ← free (liftComp (setupHighSample phase) (LocalSpec hs C))
  let ok ← setupProgramOk prims phase D parts (log ++ calls) sent parameter seeds pairs high
  pure ⟨parameter, seeds, pairs, parts, log ++ calls, sent, commitments, ok, st⟩

theorem setupKnownGame_eq_prefix (phase : Phase) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) :
    setupKnownGame prims (phase := phase) D A x = setupKnownPrefix prims (phase := phase) D A x >>= fun pre =>
      free (setupPostTraced prims (phase := phase) D A pre.state pre.parts (setupCommitInbox prims phase D pre.parts pre.commitments pre.sent)) >>=
        fun r => pure ⟨pre.parameter, pre.seeds, pre.pairs, pre.parts, pre.log, pre.sent, pre.commitments, pre.ok,
          r.1, r.2.1, r.2.2.1, r.2.2.2⟩ := by
  unfold setupKnownGame setupKnownPrefix
  simp only [bind_assoc, pure_bind]

/-- Before the last two rounds, every filled commitment cell of a corrupt sender is logged. -/
theorem setupKnownPrefix_unlogged (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (w : SeedGenKnownPre hs C E A.State × hs.QueryCache)
    (hw : w ∈ support ((simulateQ (prims.worldAnswer) (setupKnownPrefix prims (phase := phase) D A x)).run ∅))
    (j i : C.Party) (reveal : List Seed) (hj : j ∈ D.1)
    (hlog : ∀ y, (⟨prims.setupCell (.commit phase j i reveal), y⟩ : (t : ι) × hs.Range t) ∉ w.1.log) :
    w.2 (prims.setupCell (.commit phase j i reveal)) = none := by
  have hx : SetupComparedCell (phase := phase) D (.commit phase j i reveal) := ⟨rfl, hj⟩
  have hns : ¬ ∃ k, prims.setupCell (.commit phase j i reveal) = prims.streamCell k := by
    rintro ⟨k, hk⟩
    cases prims.setupCell_injective hk
  unfold setupKnownPrefix at hw
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
  obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, p₅, hp₅, p₆, hp₆, hfin⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  subst hfin
  simp only at hlog ⊢
  have n₀ : p₀.2 (prims.setupCell (.commit phase j i reveal)) = none := by
    by_contra hne
    rcases seedGenObserve_new_logged prims _ ∅ p₀ hp₀ _ rfl hne with ⟨y, hy⟩ | h
    · exact hlog y (List.mem_append_left _ hy)
    · exact hns h
  have u₁ := setupCompared_unchanged (phase := phase) prims _ (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1
    (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 _ p₁ hp₁ _ hx
  have u₂ := setupCompared_unchanged (phase := phase) prims _ (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1
    (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 _ p₂ hp₂ _ hx
  have hcm := isQueryBoundP_free_setupCompared prims (phase := phase) D _ 0 (isQueryBoundP_setupCompared_commitments prims (phase := phase) D p₂.1)
  have u₃ := setupCompared_unchanged (phase := phase) prims _ hcm.1 hcm.2 _ p₃ hp₃ _ hx
  have n₄ : p₄.2 (prims.setupCell (.commit phase j i reveal)) = none := by
    by_contra hne
    rcases seedGenObserve_new_logged prims _ _ p₄ hp₄ _ (by rw [u₃, u₂, u₁, n₀]) hne with ⟨y, hy⟩ | h
    · exact hlog y (List.mem_append_right _ hy)
    · exact hns h
  have u₅ := setupCompared_unchanged (phase := phase) prims _ (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).1
    (isQueryBoundP_setupCompared_sample prims (phase := phase) D _).2 _ p₅ hp₅ _ hx
  have hpo := isQueryBoundP_setupCompared_programOk prims (phase := phase) (E := E) D p₂.1 (p₀.1.2 ++ p₄.1.2) p₄.1.1.2 p₁.1.1 p₁.1.2.1
    p₁.1.2.2 p₅.1
  have u₆ := setupCompared_unchanged (phase := phase) prims _ hpo.1 hpo.2 _ p₆ hp₆ _ hx
  rw [u₆, u₅, n₄]

/-- The local calls whose random-oracle input is `x`. -/
def seedGenCellCall (x : ι) : (LocalSpec hs C).Domain → Prop
  | .inr (.inl q) => q = x
  | _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup call of `real` at a cell other than `x` makes no call at `x`. -/
theorem isQueryBoundP_setup_cellCall (q : SetupQuery C) (oa : OracleComp (unifSpec + hs) Seed)
    (hq : setupCall prims.real q = some oa) (x : ι) (hx : prims.setupCell q ≠ x) :
    IsQueryBoundP (liftStreams (C := C) oa) (seedGenCellCall (hs := hs) (C := C) x) 0 := by
  obtain rfl := prims.setup_eq q oa hq
  have e : liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q) =
      (liftM ((LocalSpec hs C).query (.inr (.inl (prims.setupCell q)))) : OracleComp (LocalSpec hs C) _) >>=
        fun u => pure (prims.setupEquiv q u) := by
    simp [liftStreams, Primitives.setupQuery, map_eq_bind_pure_comp]
  rw [e]
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simpa [seedGenCellCall] using hx), fun _ => trivial⟩

/-- A local computation that never calls `x` leaves the cell `x` unchanged, unless it is a stream key. -/
theorem seedGenCell_unchanged (x : ι) (hx : ∀ k, x ≠ prims.streamCell k) {α : Type}
    (oa : OracleComp (LocalSpec hs C) α) :
    IsQueryBoundP oa (seedGenCellCall (hs := hs) (C := C) x) 0 → ∀ s z, z ∈ support ((simulateQ (prims.localAnswer) oa).run s) →
      z.2 x = s x := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t f ih =>
    intro hm s z hz
    rw [isQueryBoundP_query_bind_iff] at hm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hc : ¬ seedGenCellCall x t := fun h => by simpa using hm.1.resolve_left (not_not.mpr h)
    have hmu := hm.2 p.1
    simp only [ite_eq_right hc] at hmu
    rw [ih p.1 hmu p.2 z hz]
    rcases t with n | q | y
    · simp [Primitives.localAnswer, unifFwdImpl] at hp
      obtain ⟨u, rfl⟩ := hp
      rfl
    · have hxq : x ≠ q := fun he => hc (by simp [seedGenCellCall, he])
      change p ∈ support ((prims.hashAnswer q).run s) at hp
      rcases hfix : prims.fixed q with _ | u
      · rw [show prims.hashAnswer q = hs.randomOracle q by simp [Dkg.hashAnswer, hfix]] at hp
        exact (randomOracle_support q s p hp).2.2 x hxq
      · rw [hashAnswer_of_isFixed prims hfix] at hp
        simp at hp
        rw [hp]
    · change p ∈ support ((prims.prgAnswer y).run s) at hp
      unfold Primitives.prgAnswer at hp
      rw [StateT.run_bind] at hp
      simp only [support_bind] at hp
      obtain ⟨p', hp', hp⟩ := Set.mem_iUnion₂.mp hp
      simp only [StateT.run_pure, support_pure] at hp
      subst hp
      rw [prims.hashAnswer_setupCell] at hp'
      exact (randomOracle_support _ s p' hp').2.2 x (hx _)

theorem setupCell_commitments (phase : Phase) (D : C.Coalition) (parts : C.Party → Parts C) (kind : KeyKind)
    (values : List Seed) :
    IsQueryBoundP (setupInitialCommitments prims phase D parts)
      (seedGenCellCall (hs := hs) (C := C) (prims.setupCell (.derive phase kind values))) 0 := by
  unfold setupInitialCommitments
  refine (seedGenIsQueryBoundP_sequenceFin_sum _ (fun _ => 0) fun i => ?_).mono (by simp)
  split
  · trivial
  · rw [commitQueries]
    refine (seedGenIsQueryBoundP_listMapM (k := fun _ => 0) (fun j => ?_) C.parties).mono (by simp)
    exact isQueryBoundP_setup_cellCall prims (.commit phase i j (revealTo phase (parts i) i j)) _ rfl _
      (prims.setupCell_injective.ne (by simp))

/-- A programming input of the prefix is a logged query, or two programming inputs are equal. -/
def SetupProgramAlias (phase : Phase) (D : C.Coalition) {σ : Type} (pre : SeedGenKnownPre hs C E σ) : Prop :=
  (∃ x ∈ setupProgrammingInputs phase D (setupProgramView prims phase D pre.parts pre.log pre.sent),
    ∃ y, (⟨prims.setupCell x, y⟩ : (t : ι) × hs.Range t) ∈ pre.log) ∨
    ¬ (setupProgrammingInputs phase D (setupProgramView prims phase D pre.parts pre.log pre.sent)).Nodup

theorem setupProgrammingInputs_derive (phase : Phase) (D : C.Coalition) (view : C.Party → C.Party → Parts C) (x : SetupQuery C)
    (hx : x ∈ setupProgrammingInputs phase D view) : ∃ kind values, x = .derive phase kind values := by
  simp only [setupProgrammingInputs, List.mem_append, List.mem_map] at hx
  rcases hx with (hx | ⟨T, _, rfl⟩) | ⟨p, _, rfl⟩
  · unfold setupParameterInputs at hx
    split_ifs at hx
    · exact ⟨_, _, List.mem_singleton.mp hx⟩
    · simp at hx
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem seedGenWorld_sample_support {β : Type} (p : ProbComp β) (s : hs.QueryCache) (w : β × hs.QueryCache)
    (hw : w ∈ support ((simulateQ (prims.worldAnswer) (free (liftComp p (LocalSpec hs C)))).run s)) : w.2 = s := by
  rw [simulateQ_world_sample] at hw
  simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨a, _, rfl⟩ := hw
  rfl

/-- A failed programming of the prefix is an alias of a programming input. -/
theorem setupKnownPrefix_alias_of_fail (phase : Phase) (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (w : SeedGenKnownPre hs C E A.State × hs.QueryCache)
    (hw : w ∈ support ((simulateQ (prims.worldAnswer) (setupKnownPrefix prims (phase := phase) D A x)).run ∅))
    (hok : w.1.ok = false) : SetupProgramAlias prims (phase := phase) D w.1 := by
  by_contra hA
  simp only [SetupProgramAlias, not_or, not_exists, not_and, not_not] at hA
  obtain ⟨hlog, hnodup⟩ := hA
  unfold setupKnownPrefix at hw
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
  obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, p₅, hp₅, p₆, hp₆, hfin⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  subst hfin
  simp only at hlog hnodup hok
  have hfresh : ∀ q ∈ setupProgrammingInputs phase D (setupProgramView prims phase D p₂.1 (p₀.1.2 ++ p₄.1.2) p₄.1.1.2),
      p₅.2 (prims.setupCell q) = none := by
    intro q hq
    obtain ⟨kind, values, rfl⟩ := setupProgrammingInputs_derive (phase := phase) D _ q hq
    have hns : ¬ ∃ k, prims.setupCell (.derive phase kind values) = prims.streamCell k := by
      rintro ⟨k, hk⟩
      cases prims.setupCell_injective hk
    have n₀ : p₀.2 (prims.setupCell (.derive phase kind values)) = none := by
      by_contra hne
      rcases seedGenObserve_new_logged prims _ ∅ p₀ hp₀ _ rfl hne with ⟨y, hy⟩ | h
      · exact hlog _ hq y (List.mem_append_left _ hy)
      · exact hns h
    have u₁ := seedGenWorld_sample_support prims _ _ p₁ hp₁
    have u₂ := seedGenWorld_sample_support prims _ _ p₂ hp₂
    rw [simulateQ_free] at hp₃
    have u₃ := seedGenCell_unchanged prims (prims.setupCell (.derive phase kind values))
      (fun k hk => by cases prims.setupCell_injective hk) _
      (setupCell_commitments prims (phase := phase) D p₂.1 kind values) _ p₃ hp₃
    have n₄ : p₄.2 (prims.setupCell (.derive phase kind values)) = none := by
      by_contra hne
      rcases seedGenObserve_new_logged prims _ _ p₄ hp₄ _ (by rw [u₃, u₂, u₁, n₀]) hne with ⟨y, hy⟩ | h
      · exact hlog _ hq y (List.mem_append_right _ hy)
      · exact hns h
    rw [seedGenWorld_sample_support prims _ _ p₅ hp₅, n₄]
  have := setupProgramOk_fresh (phase := phase) prims D _ _ _ _ _ _ _ _ p₆ hp₆ hfresh hnodup
  rw [this] at hok
  cases hok

end Birthday

section Main

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- A programming attempt fails only if a counted call before the programming hits an honest part,
or if two programming inputs coincide (CDG+18). -/
def SetupProgramFailBound (phase : Phase) (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (x : C.Party → Unit) 
    (Z : Distinguisher hs C A.State (Tsig.Keys C)) (q : ℕ), IsQueryBounded prims A Z setupRounds q →
    (Pr{let r ← prims.runWorld (setupKnownGame prims (phase := phase) D A x)}[SeedGenProgramFail r.1]).toReal ≤
      ((q * seedGenProgrammingCount D + seedGenProgrammingCount D ^ 2 : ℕ) : ℝ) / 2 ^ 256

/-- A missed extraction or an echo collision needs a collision of two compared answers or a fresh
opening that hits its earlier commitment. -/
def SetupExtractEchoBound (phase : Phase) (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (x : C.Party → Unit) 
    (Z : Distinguisher hs C A.State (Tsig.Keys C)) (q : ℕ), IsQueryBounded prims A Z setupRounds q →
    (Pr{let r ← prims.runWorld (setupKnownGame prims (phase := phase) D A x)}[
      SetupExtractFail prims (phase := phase) D r.1 ∨ SetupEchoCollision (phase := phase) D r.1]).toReal ≤
      (((q + C.n ^ 2) ^ 2 + 2 * (q + C.n ^ 2) : ℕ) : ℝ) / 2 ^ 257

/-- The birthday bound on the compared cells. At most `q` counted calls and `n²` honest shared-key
hashes and corrupt openings sample them. -/
def SetupComparedCollisionBound (phase : Phase) (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (x : C.Party → Unit) 
    (Z : Distinguisher hs C A.State (Tsig.Keys C)) (q : ℕ), IsQueryBounded prims A Z setupRounds q →
    (Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅}[
      SetupComparedCollision prims (phase := phase) D w.2]).toReal ≤
      (((q + C.n ^ 2) ^ 2 : ℕ) : ℝ) / 2 ^ 257

/-- Each of at most `q + n²` openings that are sampled after the commit round hits its commitment
with probability `2^-256`. -/
def SetupFreshOpeningBound (phase : Phase) (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (x : C.Party → Unit) 
    (Z : Distinguisher hs C A.State (Tsig.Keys C)) (q : ℕ), IsQueryBounded prims A Z setupRounds q →
    (Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅}[
      SetupFreshOpening prims (phase := phase) D w.1 w.2]).toReal ≤
      ((q + C.n ^ 2 : ℕ) : ℝ) / 2 ^ 256

theorem setupExtractEchoBound_of_cache (phase : Phase) (prims : Primitives hs C) (hC : SetupComparedCollisionBound (phase := phase) (C := C) (E := E) prims)
    (hF : SetupFreshOpeningBound (phase := phase) (C := C) (E := E) prims) : SetupExtractEchoBound (phase := phase) (C := C) (E := E) prims := by
  intro D A x Z q hq
  have hmono : Pr{let r ← prims.runWorld (setupKnownGame prims (phase := phase) D A x)}[
      SetupExtractFail prims (phase := phase) D r.1 ∨ SetupEchoCollision (phase := phase) D r.1] ≤
      Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅}[SetupComparedCollision prims (phase := phase) D w.2] +
      Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅}[
        SetupFreshOpening prims (phase := phase) D w.1 w.2] := by
    rw [probEvent_runWorld_fst prims (setupKnownGame prims (phase := phase) D A x)
      (fun r => SetupExtractFail prims (phase := phase) D r ∨ SetupEchoCollision (phase := phase) D r), StateT.run'_eq, prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fun w hw hb => ?_) (prEvent_or_le _ _ _)
    obtain ⟨hn, hdata, hlog⟩ := setupKnownGame_support (phase := phase) prims D A x w hw
    exact setupKnown_cacheEvent_of_bad (phase := phase) prims D w.1 w.2 hn hdata hlog hb
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(prEvent_ne_top _), (prEvent_ne_top _)⟩) hmono).trans ?_
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
  refine (add_le_add (hC D A x Z q hq) (hF D A x Z q hq)).trans (le_of_eq ?_)
  have h256 : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := pow_succ' 2 256
  rw [h256]
  push_cast
  field_simp

theorem setupComparedCollisionBound_proof (phase : Phase) (prims : Primitives hs C) : SetupComparedCollisionBound (phase := phase) (C := C) (E := E) prims := by
  intro D A x Z q hq
  obtain ⟨start, step, final, hsum, hst, hr, _⟩ := hq
  obtain ⟨h₁, h₂⟩ := isQueryBoundP_setupCompared_knownGame prims (phase := phase) D A x start step hst hr
  have h0 : ¬ SetupComparedCollision prims (phase := phase) D (∅ : hs.QueryCache) := by
    rintro ⟨_, _, _, _, _, _, h, _⟩
    simp at h
  have hc0 : SetupComparedCount prims (phase := phase) D (∅ : hs.QueryCache) 0 := ⟨∅, by simp, by simp⟩
  have hb := setupCompared_birthday prims (phase := phase) (setupKnownGame prims (phase := phase) D A x) _ ∅ 0 h₁ h₂ h0 hc0
  have hm : start + 3 * step + C.n * C.n ≤ q + C.n ^ 2 := by
    simp only [setupRounds] at hsum
    nlinarith
  have hcost : seedGenBirthdayCost 0 (start + 3 * step + C.n * C.n) ≤
      (((q + C.n ^ 2) ^ 2 : ℕ) : ℝ≥0∞) / (2 * Fintype.card Seed) := by
    unfold seedGenBirthdayCost
    apply ENNReal.div_le_div_right
    have := Nat.mul_le_mul hm hm
    exact_mod_cast (by nlinarith : (start + 3 * step + C.n * C.n) * (2 * 0 + (start + 3 * step + C.n * C.n)) ≤
      (q + C.n ^ 2) ^ 2)
  have ht := ENNReal.toReal_mono (by
      apply ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      rw [ThresholdLeanXmssSecurity.card_seed]
      norm_num) (hb.trans hcost)
  refine ht.trans (le_of_eq ?_)
  rw [ThresholdLeanXmssSecurity.card_seed]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [Nat.cast_pow (2 : ℕ) 256, Nat.cast_ofNat, ← pow_succ']

/-- The commitment that an opening cell of a corrupt sender to an honest receiver must hit. -/
def setupOpeningTarget (phase : Phase) (D : C.Coalition) (sent : C.Party → Mail C E) : SetupQuery C → Option Seed
  | .commit phase' j i _ => if phase' = phase ∧ j ∈ D.1 ∧ i ∉ D.1 then
      (match Msg.hashesOf (sent j i) with
        | [c] => some c
        | _ => none) else none
  | _ => none

theorem setupOpeningTarget_compared (phase : Phase) (D : C.Coalition) (sent : C.Party → Mail C E) (x : SetupQuery C)
    (hx : setupOpeningTarget (phase := phase) D sent x ≠ none) : SetupComparedCell (phase := phase) D x := by
  unfold setupOpeningTarget at hx
  split at hx
  · split_ifs at hx with h
    · exact ⟨h.1, h.2.1⟩
    · exact absurd rfl hx
  · exact absurd rfl hx

theorem setupFreshOpeningBound_proof (phase : Phase) (prims : Primitives hs C) : SetupFreshOpeningBound (phase := phase) (C := C) (E := E) prims := by
  intro D A x Z q hq
  obtain ⟨start, step, final, hsum, hst, hr, _⟩ := hq
  have hkey : Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run ∅}[
      SetupFreshOpening prims (phase := phase) D w.1 w.2] ≤
      ((step + (C.n * C.n + step) : ℕ) : ℝ≥0∞) / Fintype.card Seed := by
    rw [setupKnownGame_eq_prefix, simulateQ_bind, StateT.run_bind]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw => ?_
    rw [simulateQ_bind, simulateQ_free, StateT.run_bind]
    simp only [simulateQ_pure, StateT.run_pure]
    rw [bind_pure_comp, prEvent_map]
    refine (prEvent_mono _ _ _ fun r hf => ?_).trans
      (setupTarget_local prims (phase := phase) (setupOpeningTarget (phase := phase) D w.1.sent) (setupOpeningTarget_compared (phase := phase) D w.1.sent) w.2 _
        _ w.2 (isQueryBoundP_setupCompared_post prims (phase := phase) D A step hr _ _ _) ?_)
    · obtain ⟨j, i, rv, c, hj, hi, hc, hsent, hlog⟩ := hf
      refine ⟨.commit phase j i rv, c, ?_, setupKnownPrefix_unlogged (phase := phase) prims D A x w hw j i rv hj hlog, hc⟩
      simp [setupOpeningTarget, hj, hi, hsent]
    · rintro ⟨_, _, _, hb, hs'⟩
      rw [hb] at hs'
      cases hs'
  have hm : step + (C.n * C.n + step) ≤ q + C.n ^ 2 := by
    simp only [setupRounds] at hsum
    nlinarith
  have ht := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top (q + C.n ^ 2))
    (by rw [ThresholdLeanXmssSecurity.card_seed]; norm_num))
    (hkey.trans (ENNReal.div_le_div_right (by exact_mod_cast hm) _))
  refine ht.trans (le_of_eq ?_)
  rw [ThresholdLeanXmssSecurity.card_seed]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  push_cast
  ring

/-- The known half from the two probability bounds. -/
theorem setupKnownMismatch_of_bounds (phase : Phase) (prims : Primitives hs C) (hP : SetupProgramFailBound (phase := phase) (C := C) (E := E) prims)
    (hX : SetupExtractEchoBound (phase := phase) (C := C) (E := E) prims) : SetupKnownMismatch (phase := phase) (C := C) (E := E) prims := by
  intro D A x Z q hq
  have hmono : Pr{let r ← prims.runWorld (setupCommonGame prims phase D A x)}[
      seedGenMixedProjection D r.1 ≠ seedGenIdealProjection D r.1] ≤
      Pr{let r ← prims.runWorld (setupKnownGame prims (phase := phase) D A x)}[SeedGenProgramFail r.1] +
      Pr{let r ← prims.runWorld (setupKnownGame prims (phase := phase) D A x)}[SetupExtractFail prims (phase := phase) D r.1 ∨ SetupEchoCollision (phase := phase) D r.1] := by
    rw [probEvent_runWorld_fst prims (setupCommonGame prims phase D A x)
        (fun r => seedGenMixedProjection D r ≠ seedGenIdealProjection D r),
      probEvent_runWorld_fst prims (setupKnownGame prims (phase := phase) D A x) SeedGenProgramFail,
      probEvent_runWorld_fst prims (setupKnownGame prims (phase := phase) D A x) (fun r => SetupExtractFail prims (phase := phase) D r ∨ SetupEchoCollision (phase := phase) D r),
      simulateQ_setupCommonGame_known, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
      prEvent_map]
    simp only [StateT.run'_eq, prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fun p hp hm => ?_) (prEvent_or_le _ _ _)
    have hr : p.1 ∈ support ((simulateQ (prims.worldAnswer) (setupKnownGame prims (phase := phase) D A x)).run' ∅) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨p, hp, rfl⟩
    rcases setupKnown_bad_of_mismatch (phase := phase) prims D A x p.1 hr hm with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(prEvent_ne_top _), (prEvent_ne_top _)⟩) hmono).trans ?_
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
  refine (add_le_add (hP D A x Z q hq) (hX D A x Z q hq)).trans ?_
  have ha := setupKnown_arith (phase := phase) (C := C) q (seedGenProgrammingCount D) (seedGenProgrammingCount_le D)
  have scale {a b c d : ℝ} (hd : 0 < d) (h : 2 * a + b ≤ c) :
      a / d + b / (d * 2) ≤ c / d / 2 := by
    field_simp
    linarith
  rw [setupHashError, show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ _ _]
  apply scale (pow_pos (by norm_num) 256)
  exact_mod_cast ha

/-- The guessing bound of the programming inputs before the programming (CDG+18). Each counted call
before the programming hits an honest part of a programming input with probability at most
`K / 2^256`, and each pair of programming inputs is equal with probability at most `2^-256`. -/
def SetupProgramAliasBound (phase : Phase) (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (x : C.Party → Unit) 
    (Z : Distinguisher hs C A.State (Tsig.Keys C)) (q : ℕ), IsQueryBounded prims A Z setupRounds q →
    (Pr{let w ← (simulateQ (prims.worldAnswer) (setupKnownPrefix prims phase D A x)).run ∅}[
      SetupProgramAlias prims phase D w.1]).toReal ≤
      ((q * seedGenProgrammingCount D + seedGenProgrammingCount D ^ 2 : ℕ) : ℝ) / 2 ^ 256

theorem setupProgramFailBound_of_alias (phase : Phase) (prims : Primitives hs C) (h : SetupProgramAliasBound (phase := phase) (C := C) (E := E) prims) :
    SetupProgramFailBound (phase := phase) (C := C) (E := E) prims := by
  intro D A x Z q hq
  refine le_trans (ENNReal.toReal_mono (prEvent_ne_top _) ?_) (h D A x Z q hq)
  rw [probEvent_runWorld_fst prims (setupKnownGame prims (phase := phase) D A x) SeedGenProgramFail, StateT.run'_eq, prEvent_map,
    setupKnownGame_eq_prefix, simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun w : SeedGenKnownPre hs C E A.State × hs.QueryCache => ¬ w.1.ok = true) _ (ε := 0)
    (fun w _ hok => le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr hf => by
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, support_bind,
        Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      exact hok (by simpa [SeedGenProgramFail] using hf)))).trans ?_
  rw [add_zero]
  exact prEvent_mono_of_support _ _ _ fun w hw hf =>
    setupKnownPrefix_alias_of_fail (phase := phase) prims D A x w hw (by simpa using hf)

/-- The known half from the programming bound. -/
theorem setupKnownMismatch_of_programFail (phase : Phase) (prims : Primitives hs C) (hP : SetupProgramFailBound (phase := phase) (C := C) (E := E) prims) :
    SetupKnownMismatch (phase := phase) (C := C) (E := E) prims :=
  setupKnownMismatch_of_bounds (phase := phase) prims hP
    (setupExtractEchoBound_of_cache (phase := phase) prims (setupComparedCollisionBound_proof (phase := phase) prims) (setupFreshOpeningBound_proof (phase := phase) prims))

/-- The extraction and echo bound of a setup. -/
theorem setupExtractEchoBound (phase : Phase) : SetupExtractEchoBound (C := C) (E := E) phase prims :=
  setupExtractEchoBound_of_cache phase prims (setupComparedCollisionBound_proof phase prims)
    (setupFreshOpeningBound_proof phase prims)

/-- The distance claim of a setup from the guessing bound of the programming inputs. -/
theorem setupSecurityDistance_of_programAlias (phase : Phase)
    (hA : SetupProgramAliasBound (C := C) (E := E) phase prims) : SetupSecurityDistance (C := C) (E := E) phase prims :=
  setupSecurityDistance_of_known prims phase
    (setupKnownMismatch_of_bounds phase prims (setupProgramFailBound_of_alias phase prims hA)
      (setupExtractEchoBound prims phase))

end Main

end ThresholdLeanXmssSecurity
