module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Ideal
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenKnown
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The coupling of the seed generation of the simulator with the private table

`worldSeedGen_coupling` proves `WorldSeedGenCoupling`, so `seedIdealGeneral` proves
`SeedIdealGeneral`.
`observe` is a computation on the counted copy that returns its log.
The log of `tableNet` has only calls of the class of the seed generation, and
`extractReveal prims .seedGen` reads only such calls.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open SeedPartition SeedEmulation
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned (isPrivate)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## The log of an observed computation -/

/-- A local computation with the log of its calls of `H`. -/
def logImpl : QueryImpl (LocalSpec hs C) (WriterT (CallLog hs) (OracleComp
    (LocalSpec hs C))) := fun t =>
  match t with
  | .inr (.inl q) => do
      let y ← liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q))))
      tell [⟨q, y⟩]
      pure y
  | t => liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))

/-- A local computation that returns the log of its calls of `H`. -/
def logged {α : Type} (oa : OracleComp (LocalSpec hs C) α) : OracleComp (LocalSpec hs C)
    (α × CallLog hs) :=
  (simulateQ logImpl oa).run

/-- The calls of the class of the seed generation in a log. -/
def classLog (log : CallLog hs) : CallLog hs := log.filter fun e => decide (IsSeedGenCell prims e.1)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem observe_eq {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    observe oa = worldRoles.adversary (logged oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [observe, logged]
  | query_bind t k ih =>
    simp only [observe, logged] at ih ⊢
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      WriterT.run_bind, ih, ThresholdLeanXmssSecurity.adversary_bind, adversary_map]
    rcases t with n | q | x
    all_goals congr 1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem logged_bind {α β : Type} (oa : OracleComp (LocalSpec hs C) α) (k : α → OracleComp
    (LocalSpec hs C) β) :
    logged (oa >>= k) = logged oa >>= fun p => (fun r => (r.1, p.2 ++ r.2)) <$> logged (k p.1) := by
  simp [logged, WriterT.run_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem logged_liftComp {α : Type} (p : ProbComp α) :
    logged (liftComp p (LocalSpec hs C)) = (fun a => (a, [])) <$> liftComp p (LocalSpec hs C) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [logged]
  | query_bind n k ih =>
    have e : liftComp (liftM (unifSpec.query n) : ProbComp _) (LocalSpec hs C) =
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C)
            (.inl n)) : OracleComp _ _) := rfl
    rw [liftComp_bind, e, logged_bind]
    simp only [ih]
    simp only [logged, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map,
        logImpl]
    simp [WriterT.run_liftM, map_bind, Functor.map_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem classLog_append (a b : CallLog hs) : classLog prims (a ++ b) = classLog prims a ++ classLog
    prims b := by
  simp [classLog, List.filter_append]

/-- The log of the run of `b` under the private table has the calls of the class of `b`. -/
theorem logged_table (prims : Primitives hs C) {α : Type} (b : OracleComp (LocalSpec hs C) α)
    (T : hs.QueryCache) :
    (fun r => ((r.1.1, r.2), classLog prims r.1.2)) <$>
        (simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
            (logged b)).run T =
      logged ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims
          (seedGenOutside prims)) b).run T) := by
  induction b using OracleComp.inductionOn generalizing T with
  | pure a => simp [logged, classLog]
  | query_bind t k ih =>
    rw [logged_bind]
    simp only [logged] at ih
    have hl : ∀ {β : Type} (p : ProbComp β), (simulateQ logImpl (liftM p : OracleComp
        (LocalSpec hs C) β)).run =
        (fun a => (a, [])) <$> (liftM p : OracleComp (LocalSpec hs C) β) := fun p => by
      rw [← liftComp_eq_liftM]
      exact logged_liftComp p
    rcases t with n | q | x
    · simp [logged, logImpl, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
        WriterT.run_liftM, map_bind]
      refine bind_congr fun a => ?_
      exact ih a T
    · by_cases hq : IsSeedGenCell prims q
      · simp [logged, logImpl, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
          seedGenOutside, hq,
          WriterT.run_liftM,
          WriterT.run_bind, map_bind]
        refine bind_congr fun a => ?_
        rw [← ih a T, Functor.map_map]
        simp [classLog, hq]
      · simp [logged, logImpl, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
          seedGenOutside, hq,
          WriterT.run_liftM,
          WriterT.run_bind, map_bind, hl]
        refine bind_congr fun a => ?_
        rw [← ih a.1 a.2]
        simp [classLog, hq]
    · have hx := seedGenOutside_streamKey prims x.1.2
      simp [logged, logImpl, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate, hx,
          WriterT.run_liftM,
        map_bind, hl]
      refine bind_congr fun a => ?_
      exact ih a.1 a.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `extractReveal` of the seed generation reads only the calls of its class. -/
theorem extractReveal_classLog (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (j i : C.Party) :
    extractReveal prims .seedGen (classLog prims log) sent j i =
      extractReveal prims .seedGen log sent j i := by
  unfold extractReveal
  congr 1
  induction log with
  | nil => rfl
  | cons e log ih =>
    by_cases he : IsSeedGenCell prims e.1
    · simp only [classLog, List.filter_cons, he, decide_true, ite_true, List.findSome?_cons]
      rw [← ih]
      rfl
    · simp only [classLog, List.filter_cons, he, decide_false, Bool.false_eq_true, ite_false,
        List.findSome?_cons]
      simp only [classLog] at ih
      rw [ih]
      rcases hse : setupEntry prims e with _ | ⟨q, out⟩
      · simp
      · have hq : ∀ phase' j' i' reveal, q = .commit phase' j' i' reveal → phase' ≠ .seedGen := by
          rintro phase' j' i' reveal rfl rfl
          exact he ⟨_, rfl, (congrArg Sigma.fst (setupEntry_eq_some prims hse)).symm⟩
        cases q
        all_goals first | rfl | simp [hq _ _ _ _ rfl]

/-- An observed computation of `net` in `streamWorld` on the merged cache. -/
theorem observe_stream (D : C.Coalition) {α : Type} (b : OracleComp (LocalSpec hs C) α)
    (S T : hs.QueryCache)
    (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) (observe b)).run (merge (seedGenOutside prims) S T, H) =
      (fun z => (z.1.1, (merge (seedGenOutside prims) z.2 z.1.2, H))) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary
          ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
              (logged b)).run T))).run S := by
  rw [observe_eq, adversary_coupling (seedGenOutside prims) prims D (logged b) S T H]

/-- The observed computation of `net` under the private table over the world. -/
theorem observe_table {α : Type} (b : OracleComp (LocalSpec hs C) α) (S T : hs.QueryCache) :
    (simulateQ (prims.worldAnswer) (observe ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal
        prims
        (seedGenOutside prims)) b).run T))).run S =
      (fun z => (((z.1.1.1, z.1.2), classLog prims z.1.1.2), z.2)) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary
          ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
              (logged b)).run T))).run S := by
  rw [observe_eq, ← logged_table, adversary_map, simulateQ_map, StateT.run_map]

omit prims [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem run_sequenceFin_lift {β : Type} : ∀ {n : ℕ} (p : Fin n → WriterT (CallLog hs) (OracleComp
    (WorldSpec (RoSpec hs C))) β)
    (q : Fin n → OracleComp (WorldSpec (RoSpec hs C)) β), (∀ i, (p i).run = (fun a =>
        (a, [])) <$> q i) →
      (OverPermutation.sequenceFin p).run = (fun a => (a, [])) <$> OverPermutation.sequenceFin q
  | 0, p, q, _ => by simp [OverPermutation.sequenceFin]
  | n + 1, p, q, h => by
    simp only [OverPermutation.sequenceFin, WriterT.run_bind, h 0, bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [run_sequenceFin_lift (fun i => p i.succ) (fun i => q i.succ) fun i => h i.succ]
    simp [Functor.map_map]

omit prims [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A round of the real network with the observed adversary. -/
theorem stepRound_observed {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    (stepRound observedRoles D A st steps).run =
      observe (A.round st fun c i => if c ∈ D.1 ∧ i ∉ D.1 then
          (steps i).outbox c else none) >>= fun p =>
        (fun steps' => ((p.1.1, steps', p.1.2), p.2)) <$> DkgCorrectnessProof.UsedHit.nextSteps D
            steps p.1.2 := by
  unfold stepRound
  simp only [WriterT.run_bind]
  change observe _ >>= _ = _
  refine bind_congr fun p => ?_
  rw [run_sequenceFin_lift _ (fun j => match steps j with
    | .done out => pure (Step.done out)
    | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
        worldRoles.honest (advance (resume fun k => if k ∈ D.1 then p.1.2 k j else
            (steps k).delivered j))
    | .call _ _ => pure (Step.done none)) fun j => ?_]
  · simp only [DkgCorrectnessProof.UsedHit.nextSteps, WriterT.run_pure, map_pure, Functor.map_map,
      bind_pure_comp,
      List.empty_eq, List.append_nil]
    rfl
  · cases steps j with
    | done out => simp
    | wait outbox resume =>
      by_cases hj : j ∈ D.1
      · simp [hj]
      · simp only [hj, ite_false]
        simp [observedRoles, WriterT.run_liftM]
    | call input resume => exact input.elim

/-! ## The seed generation of the simulator -/

section Coupling

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_sample_worldSafe {α : Type} (p : ProbComp α) :
    AllQueriesSatisfy (free (liftComp p (LocalSpec hs C))) (WorldSafe
        (seedGenOutside prims) prims) := by
  refine free_worldSafe prims (seedGenOutside prims) (seedGenOutside_streamKey prims) ?_
  exact AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
      (fun _ => trivial) p)
    fun t _ => (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inl t) _).2 rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem programSeed_worldSafe (q : SetupQuery C) (v : Seed) (hq : isSeedGenQuery q = true) :
    AllQueriesSatisfy (programSeed prims q v) (WorldSafe (seedGenOutside prims) prims) := by
  unfold programSeed program counted
  rw [simulateQ_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  refine (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C))
    (.inl (.inr ⟨.inl (prims.setupCell q), (prims.setupEquiv q).symm v⟩)) _).2 ?_
  intro t ht
  cases ht
  show (!decide (IsSeedGenCell prims (prims.setupCell q))) = false
  rw [decide_eq_true ⟨q, hq, rfl⟩]
  rfl

omit prims [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem run_eraseLog {σ α γ : Type} (W : QueryImpl (WorldSpec (RoSpec hs C)) (StateT σ ProbComp))
    (X : WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) α) (s : σ) (f :
        (α × CallLog hs) × σ → ProbComp γ)
    (hf : ∀ p, f p = f ((p.1.1, []), p.2)) :
    ((simulateQ W X.run).run s >>= f) = ((simulateQ W (seedGenEraseLog X)).run s >>= fun p => f
        ((p.1, []), p.2)) := by
  simp only [seedGenEraseLog, simulateQ_map, StateT.run_map, bind_map_left]
  exact bind_congr fun p => hf p

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
theorem nextSteps_stepPublic {α : Type} (D : C.Coalition) (steps : C.Party → Step
    (RoSpec hs C) C E RealSpec α)
    (hsteps : ∀ i, StepPublic prims (seedGenOutside prims) (steps i))
        (sent : C.Party → C.Party → Option (Msg E))
    (z : C.Party → Step (RoSpec hs C) C E RealSpec α) (hz : z ∈ support
        (DkgCorrectnessProof.UsedHit.nextSteps D steps sent)) :
    ∀ i, StepPublic prims (seedGenOutside prims) (z i) := by
  intro i
  have hi := mem_support_sequenceFin_oc _ z hz i
  have hpi := hsteps i
  revert hi hpi
  cases steps i with
  | done out =>
    intro hi _
    simp only [support_pure, Set.mem_singleton_iff] at hi
    rw [hi]
    trivial
  | wait outbox resume =>
    intro hi hpi
    dsimp only at hi
    split_ifs at hi
    · simp only [support_pure, Set.mem_singleton_iff] at hi
      rw [hi]
      trivial
    · exact advance_stepPublic prims (seedGenOutside prims) _ (hpi _) _
        (support_simulateQ_subset _ _ hi)
  | call input resume => exact input.elim

/-- A state of `net` with a table as a state of `tableNet net`. -/
def tablePair (net : NetAdversary (RoSpec hs C) C E)
    (p : net.State × hs.QueryCache) : (tableNet prims net).State := p

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The observed start of `tableNet` over the world. -/
theorem observe_tableNet_start (net : NetAdversary (RoSpec hs C) C E)
    (S : hs.QueryCache) :
    (simulateQ (prims.worldAnswer) (observe ((tableNet prims net).start))).run S =
      (fun w => ((tablePair prims net (w.1.1.1, w.1.2), classLog prims w.1.1.2), w.2)) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary
          ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
              (logged
              (net.start))).run ∅))).run S :=
  (congrArg (fun b => (simulateQ (prims.worldAnswer) (observe b)).run S)
      (tableNet_start prims net)).trans
    (observe_table prims _ S ∅)

omit prims [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem observe_map {α β : Type} (f : α → β) (oa : OracleComp (LocalSpec hs C) α) :
    observe (f <$> oa) = (fun p => (f p.1, p.2)) <$> observe oa := by
  rw [observe_eq, observe_eq, ← adversary_map]
  congr 1
  simp [logged, simulateQ_map, WriterT.run_map]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The observed round of `tableNet` over the world. -/
theorem observe_tableNet_round (net : NetAdversary (RoSpec hs C) C E)
    (st : net.State × hs.QueryCache)
    (msgs : C.Party → C.Party → Option (Msg E)) (S : hs.QueryCache) :
    (simulateQ (prims.worldAnswer) (observe ((tableNet prims net).round
        (tablePair prims net st) msgs))).run S =
      (fun w => (((tablePair prims net (w.1.1.1.1, w.1.2), w.1.1.1.2), classLog prims w.1.1.2),
          w.2)) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary
          ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
              (logged
              (net.round st.1 msgs))).run st.2))).run S := by
  have h := tableNet_round prims net st msgs
  have e : observe ((tableNet prims net).round (tablePair prims net st) msgs) =
      (fun p => ((tablePair prims net (p.1.1.1, p.1.2), p.1.1.2), p.2)) <$>
        observe ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims
            (seedGenOutside prims))
            (net.round st.1 msgs)).run st.2) := by
    have hm := observe_map (β := (tableNet prims net).State × (C.Party → C.Party → Option (Msg E)))
      (fun r => ((r.1.1, r.2), r.1.2))
      ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims))
          (net.round st.1 msgs)).run st.2)
    exact (congrArg observe h).trans hm
  rw [e, simulateQ_map, StateT.run_map, observe_table, Functor.map_map]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem worldSeedGen_coupling : WorldSeedGenCoupling (C := C) (E := E) prims := by
  intro D net S H
  unfold worldSeedGen
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [observe_stream, observe_tableNet_start, bind_map_left, bind_map_left]
  apply bind_congr; intro z
  dsimp only
  rw [simulate_frame (seedGenOutside prims) prims D (free_sample_worldSafe prims _), bind_map_left]
  apply bind_congr; intro keyGen
  rw [simulate_frame (seedGenOutside prims) prims D (free_sample_worldSafe prims _), bind_map_left]
  apply bind_congr; intro parts
  rw [simulate_frame (seedGenOutside prims) prims D (startSteps_worldSafe prims D _ fun i =>
      seedGenWith_public prims i
      _),
    bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro steps hsteps
  dsimp only
  simp only [stepRound_observed, simulateQ_bind, StateT.run_bind]
  rw [observe_stream, observe_tableNet_round, bind_map_left, bind_map_left]
  dsimp only
  simp only [bind_assoc]
  apply bind_congr; intro a
  have hpub := startSteps_stepPublic prims D _ (fun i => seedGenWith_public prims i _) _ steps
      hsteps
  rw [simulate_frame (seedGenOutside prims) prims D (allQueries_map _
      (nextSteps_worldSafe prims D _ hpub _)), bind_map_left]
  simp only [simulateQ_map, StateT.run_map, bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro b hb
  rw [simulate_frame (seedGenOutside prims) prims D (free_sample_worldSafe prims _), bind_map_left]
  apply bind_congr; intro high
  dsimp only
  simp only [← classLog_append, extractReveal_classLog]
  rw [simulate_frame (seedGenOutside prims) prims D (programSeed_worldSafe prims _ _ rfl),
      bind_map_left]
  apply bind_congr; intro w1
  rw [simulate_frame (seedGenOutside prims) prims D (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
      (fun T => by
    split
    · exact programSeed_worldSafe prims _ _ rfl
    · exact allQueriesSatisfy_pure _ _) _), bind_map_left]
  apply bind_congr; intro w2
  rw [simulate_frame (seedGenOutside prims) prims D (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
      (fun j => ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
    (fun i => by
      split
      · exact programSeed_worldSafe prims _ _ rfl
      · exact allQueriesSatisfy_pure _ _) _) _), bind_map_left]
  apply bind_congr; intro w3
  have hb' : b.1 ∈ support (DkgCorrectnessProof.UsedHit.nextSteps D steps.1 a.1.1.1.2) :=
    support_simulateQ_run'_subset (prims.worldAnswer) _ a.2 (by
      rw [StateT.run'_eq, support_map]
      exact ⟨b, hb, rfl⟩)
  have hpub' := nextSteps_stepPublic prims D steps.1 hpub _ b.1 hb'
  dsimp only
  rw [run_eraseLog _ _ _ _ fun _ => rfl, run_eraseLog _ _ _ _ fun _ => rfl,
      seedGenEraseLog_executeRounds,
    seedGenEraseLog_executeRounds, executeRounds_coupling prims D net _ _ _ hpub' w3.2 a.1.2 H,
        bind_map_left]
  rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The ideal end of the seed generation claim, general over the rest. -/
theorem seedIdealGeneral (prims : Primitives hs C) : SeedIdealGeneral (C := C) (E := E) prims :=
  seedIdealGeneral_of_coupling prims (worldSeedGen_coupling prims)

end Coupling

end ThresholdLeanXmssSecurity.DkgSecurityProof
