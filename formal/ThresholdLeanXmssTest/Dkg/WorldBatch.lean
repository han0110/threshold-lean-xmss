module

public import ThresholdLeanXmssTest.Dkg.WorldRecords
public import ThresholdLeanXmssDkg.Run

/-!
# One batch of the MPC in the world with a log

One batch of the real run with a record of its check, after calls of the adversary on the counted
copy, in the world with a log of the counted cells.
With the log and the records dropped it is the batch on one copy of the oracles, with the same
answers and the same count.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The log -/

section Log

variable {κ : Type} {spec : OracleSpec κ} {n : Type → Type} [Monad n] {L : Type}

/-- The handler `impl` with a log of the cells `cells t` of each call `t`. -/
def withLog (impl : QueryImpl spec n) (cells : κ → List L) : QueryImpl spec (StateT (List L) n) :=
  fun t => StateT.mk fun log => (fun r => (r, log ++ cells t)) <$> impl t

/-- The log changes no result, no state and no count of `impl`. -/
theorem withLog_run [LawfulMonad n] (impl : QueryImpl spec n) (cells : κ → List L) {α : Type}
    (oa : OracleComp spec α) (log : List L) :
    Prod.fst <$> (simulateQ (withLog impl cells) oa).run log = simulateQ impl oa := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind, withLog, StateT.run_mk, bind_map_left]
    exact bind_congr fun r => ih r _

end Log

/-! ## The calls of the adversary before the batch -/

section Atoms

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)

/-- The cell of a counted call of `H`. -/
def countedCells : (WorldSpec hs).Domain → List ι
  | .inl (.inl (.inr t)) => [t]
  | _ => []

/-- The world with the log of the counted calls of `H`. -/
def loggedWorld : QueryImpl (WorldSpec hs)
    (StateT (List ι) (AddWriterT ℕ (StateT hs.QueryCache ProbComp))) :=
  withLog (world fixed) countedCells

/-- A counted call of `H` pays one outside the table, and the log gets its cell. -/
theorem loggedWorld_counted (t : ι) (log : List ι) :
    (loggedWorld fixed (.inl (.inl (.inr t)))).run log =
      (fun r => (r, log ++ [t])) <$> (do
        AddWriterT.addTell (M := StateT hs.QueryCache ProbComp) (if (fixed t).isSome then 0 else 1)
        liftM (hashAnswer fixed t)) := by
  have h : (loggedWorld fixed (.inl (.inl (.inr t)))).run log =
      (fun r => (r, log ++ [t])) <$> world fixed (.inl (.inl (.inr t))) := rfl
  rw [h, world, QueryImpl.withAddCost_apply]
  rfl

/-- A free call of `H` pays nothing, and the log gets no cell. -/
theorem loggedWorld_free (t : ι) (log : List ι) :
    (loggedWorld fixed (.inr (.inr t))).run log =
      (fun r => (r, log)) <$> (do
        AddWriterT.addTell (M := StateT hs.QueryCache ProbComp) 0
        liftM (hashAnswer fixed t)) := by
  have h : (loggedWorld fixed (.inr (.inr t))).run log =
      (fun r => (r, log ++ [])) <$> world fixed (.inr (.inr t)) := rfl
  rw [h, List.append_nil, world, QueryImpl.withAddCost_apply]
  rfl

/-- A programming call pays one, and the log gets no cell. -/
theorem loggedWorld_program (x : (t : ι) × hs.Range t) (log : List ι) :
    (loggedWorld fixed (.inl (.inr x))).run log =
      (fun r => (r, log)) <$> (do
        AddWriterT.addTell (M := StateT hs.QueryCache ProbComp) 1
        liftM (programAnswer fixed x)) := by
  have h : (loggedWorld fixed (.inl (.inr x))).run log =
      (fun r => (r, log ++ [])) <$> world fixed (.inl (.inr x)) := rfl
  rw [h, List.append_nil, world, QueryImpl.withAddCost_apply]
  rfl

/-- A cell that a call asked gives the same answer to the next call, and the cache stays.
So an honest step reads the answer of an earlier call of the adversary on its cell. -/
theorem hashAnswer_bind_hashAnswer {α : Type} (t : ι)
    (k : hs.Range t → hs.Range t → StateT hs.QueryCache ProbComp α) :
    (hashAnswer fixed t >>= fun v => hashAnswer fixed t >>= k v) =
      hashAnswer fixed t >>= fun v => k v v := by
  refine StateT.ext fun s => ?_
  simp only [StateT.run_bind]
  cases hfix : fixed t with
  | some w => simp [hashAnswer, hfix]
  | none =>
      simp only [hashAnswer, hfix, randomOracle.run_eq]
      cases hst : s t with
      | some w => simp [hst]
      | none => simp

/-- The programming of a cell that a call asked gives `false`, and the cache stays. -/
theorem hashAnswer_bind_programAnswer {α : Type} (t : ι) (u : hs.Range t)
    (k : hs.Range t → Bool → StateT hs.QueryCache ProbComp α) :
    (hashAnswer fixed t >>= fun v => programAnswer fixed ⟨t, u⟩ >>= k v) =
      hashAnswer fixed t >>= fun v => k v false := by
  refine StateT.ext fun s => ?_
  simp only [StateT.run_bind]
  cases hfix : fixed t with
  | some w => simp [hashAnswer, hfix, programAnswer]
  | none =>
      simp only [hashAnswer, hfix, randomOracle.run_eq]
      cases hst : s t with
      | some w => simp [programAnswer, hst]
      | none => simp [programAnswer]

/-- Three calls of the adversary before the batch, on the counted copy.
It asks `H` on the cell `t`, then it programs the cell `t`, then it asks `H` on the cell `t'`.
The cell `t` can be a commit or a derive cell that an honest step uses later, and the cell `t'`
can be a PRF read. -/
def preCalls {σ : Type} (t t' : ι) (u : hs.Range t)
    (f : hs.Range t → Bool → hs.Range t' → σ) : OracleComp (SimulatorSpec hs) σ :=
  OracleComp.lift (OracleSpec.query (spec := SimulatorSpec hs) (.inl (.inr t))) >>= fun v =>
    OracleComp.lift (OracleSpec.query (spec := SimulatorSpec hs) (.inr ⟨t, u⟩)) >>= fun ok =>
      OracleComp.lift (OracleSpec.query (spec := SimulatorSpec hs) (.inl (.inr t'))) >>=
        fun w => pure (f v ok w)

/-- The answers of the three calls in the world.
The programming of the asked cell gives `false` and changes no cell, so the calls are the two
calls of `H` on one copy. -/
theorem simulateQ_worldAnswer_preCalls {σ : Type} (t t' : ι) (u : hs.Range t)
    (f : hs.Range t → Bool → hs.Range t' → σ) :
    simulateQ (worldAnswer fixed) (counted (preCalls t t' u f)) =
      hashAnswer fixed t >>= fun v => hashAnswer fixed t' >>= fun w => pure (f v false w) := by
  have h : simulateQ (worldAnswer fixed) (counted (preCalls t t' u f)) =
      hashAnswer fixed t >>= fun v => programAnswer fixed ⟨t, u⟩ >>= fun ok =>
        hashAnswer fixed t' >>= fun w => pure (f v ok w) := by
    rw [worldAnswer, simulateQ_counted]
    simp only [preCalls, simulateQ_bind, simulateQ_query, simulateQ_pure,
      OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rfl
  rw [h, hashAnswer_bind_programAnswer]

end Atoms

/-! ## One batch with the record of its check -/

section Batch

variable {κ : Type} {G : OracleSpec κ} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The part of `runJobs` before the check, namely the AND layers and `Rerand`.
It gives the tuples of the check and the sharing after `Rerand`. -/
def beforeCheck (buildingBlocks : RunBuildingBlocks hs C E G) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) : RunM hs C E G (List (Tuple C) × Shares C Bit) := do
  let (wires, tuples) ← (List.range (depth jobs)).foldlM (init := (inputs, ([] : List (Tuple C))))
    fun (wires, tuples) layer => do
      let gates := jobs.zipIdx.flatMap fun (job, k) =>
        (job.layers.getD layer []).map fun ab => (k, ab)
      let x : Shares C Bit := fun T g => match gates[g]? with
        | some (k, ab) => ab.1.share (wires.getD k fun _ => []) K.publicTerm T | none => 0
      let y : Shares C Bit := fun T g => match gates[g]? with
        | some (k, ab) => ab.2.share (wires.getD k fun _ => []) K.publicTerm T | none => 0
      let z ← buildingBlocks.mult x y gates.length
      let wires := wires.zipIdx.map fun (w, k) T =>
        w T ++ ((gates.zipIdx.filter (·.1.1 = k)).map fun (_, g) => z T g)
      pure (wires, tuples ++ [⟨x, y, z, gates.length, buildingBlocks.mode⟩])
  let outputs := jobs.zipIdx.flatMap fun (job, k) => job.outputs.map fun a => (k, a)
  let v : Shares C Bit := fun T g => match outputs[g]? with
    | some (k, a) => a.share (wires.getD k fun _ => []) K.publicTerm T | none => 0
  let v' ← buildingBlocks.rerand v outputs.length
  pure (tuples ++ [⟨v, one K, v', outputs.length, .peer⟩], v')

omit [Field E] [Algebra Bit E] in
/-- The part of `runJobs` after the check, namely `OpenRep` of the outputs. -/
def afterCheck (buildingBlocks : RunBuildingBlocks hs C E G) (jobs : List Circuit)
    (v' : Shares C Bit) : RunM hs C E G (List (List Bit)) := do
  let outputs := jobs.zipIdx.flatMap fun (job, k) => job.outputs.map fun a => (k, a)
  let opened ← buildingBlocks.output v' outputs.length
  let widths := jobs.map (·.outputs.length)
  pure (widths.zipIdx.map fun (width, k) =>
    vector width fun g => opened ((widths.take k).sum + g))

/-- A run is its part before the check, the check and its part after the check. -/
theorem runJobs_eq (buildingBlocks : RunBuildingBlocks hs C E G) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    runJobs K buildingBlocks jobs inputs = (do
      let x ← beforeCheck K buildingBlocks jobs inputs
      buildingBlocks.verify x.1
      afterCheck buildingBlocks jobs x.2) := by
  simp only [runJobs, beforeCheck, afterCheck, bind_assoc, pure_bind]
  rfl

end Batch

/-! ## The batch in the world -/

section Real

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- One batch of a ceremony at one operator with the real building blocks, as `ceremonyRun` runs
it, from the counters zero. -/
def batchProgram (ctx : Context C) (jobs : List Job) :
    PartyM hs C E RealSpec (List (List Bit)) := do
  let inputs ← jobs.mapM (inputShares hash ctx)
  let (outputs, _) ← (runJobs K (realRunBuildingBlocks hash K ctx settings.mode)
    (jobs.map (circuits ctx.keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], 0, 0⟩
  pure outputs

/-- An event of the record of one operator, namely the start of the check with its tuples and
the pass of the check. -/
inductive RecEvent (C : Committee) where
  | start (tuples : List (Tuple C))
  | pass

/-- The batch up to the start of its check. -/
def batchStart (ctx : Context C) (jobs : List Job) :
    PartyM hs C E RealSpec ((List (Tuple C) × Shares C Bit) × RunState C) := do
  let inputs ← jobs.mapM (inputShares hash ctx)
  (beforeCheck K (realRunBuildingBlocks hash K ctx settings.mode)
    (jobs.map (circuits ctx.keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], 0, 0⟩

/-- The batch from the start of its check, with the record.
The start is recorded before the check, so an operator that aborts in the check keeps it. -/
def batchCheck (ctx : Context C) (jobs : List Job)
    (x : (List (Tuple C) × Shares C Bit) × RunState C) :
    OracleComp (PartySpec hs C E RealSpec) (Option (List (List Bit)) × List (RecEvent C)) := do
  let c ← (((realRunBuildingBlocks hash K ctx settings.mode).verify x.1.1).run x.2 :
    PartyM hs C E RealSpec (Unit × RunState C)).run
  match c with
  | none => pure (none, [.start x.1.1])
  | some c => do
      let o ← ((afterCheck (realRunBuildingBlocks hash K ctx settings.mode)
        (jobs.map (circuits ctx.keys.publicParam ·.kind)) x.1.2).run c.2 :
          PartyM hs C E RealSpec (List (List Bit) × RunState C)).run
      pure (o.map (·.1), [.start x.1.1, .pass])

/-- The batch with the record of its check. -/
def recBatch (ctx : Context C) (jobs : List Job) :
    OracleComp (PartySpec hs C E RealSpec) (Option (List (List Bit)) × List (RecEvent C)) := do
  let r ← (batchStart hash K circuits settings ctx jobs).run
  match r with
  | none => pure (none, [])
  | some x => batchCheck hash K circuits settings ctx jobs x

/-- Each path from the start of the check has the record of the start, also a path that aborts
in the check. -/
theorem start_mem_of_mem_support_batchCheck (ctx : Context C) (jobs : List Job)
    (x : (List (Tuple C) × Shares C Bit) × RunState C)
    (z : Option (List (List Bit)) × List (RecEvent C))
    (hz : z ∈ support (batchCheck hash K circuits settings ctx jobs x)) :
    RecEvent.start x.1.1 ∈ z.2 := by
  simp only [batchCheck, support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨c, -, hz⟩ := hz
  cases c with
  | none =>
      simp only [support_pure, Set.mem_singleton_iff] at hz
      simp [hz]
  | some c =>
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨o, -, rfl⟩ := hz
      simp

/-- With the record dropped, the batch with the record is the batch. -/
theorem fst_map_recBatch (ctx : Context C) (jobs : List Job) :
    Prod.fst <$> recBatch hash K circuits settings ctx jobs =
      (batchProgram hash K circuits settings ctx jobs).run := by
  simp only [recBatch, batchStart, batchCheck, batchProgram, runJobs_eq, StateT.run_bind,
    OptionT.run_bind, Option.elimM, map_bind, bind_assoc]
  refine bind_congr fun inputs => ?_
  cases inputs with
  | none => simp
  | some inputs =>
      simp only [Option.elim]
      refine bind_congr fun x => ?_
      cases x with
      | none => simp
      | some x =>
          simp only [map_bind]
          refine bind_congr fun c => ?_
          cases c with
          | none => simp
          | some c =>
              simp only [map_bind]
              refine bind_congr fun o => ?_
              cases o <;> simp

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)

/-- The adversary runs `pre` on the counted copy, and then the honest operators run one recorded
batch against `D`. With the log and the records dropped, the run is `pre` in the world and then
the batch on one copy of the oracles, with the same answers, cache and count. -/
theorem fst_map_run_loggedWorld_batch (D : C.Coalition) (A : NetAdversary hs C E) (fuel : ℕ)
    (pre : OracleComp (SimulatorSpec hs) A.State) (ctx : C.Party → Context C) (jobs : List Job)
    (log : List ι) :
    Prod.fst <$> (simulateQ (loggedWorld fixed)
        ((fun r => (r.1, fun i => (r.2 i).output)) <$> (counted pre >>= fun st =>
          executePhaseR worldRoles D A ([] : List (RecEvent C)) fuel st fun i =>
            recBatch hash K circuits settings (ctx i) jobs))).run log =
      simulateQ (world fixed) (counted pre) >>= fun st =>
        executePhase (chargedRoles fixed) D A fuel st fun i =>
          batchProgram hash K circuits settings (ctx i) jobs := by
  have hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
      (worldRoles (hs := hs)).honest (g <$> oa) = g <$> (worldRoles (hs := hs)).honest oa :=
    fun g oa => simulateQ_map _ _ _
  have hp : ∀ i, (OptionT.mk (Prod.fst <$> recBatch hash K circuits settings (ctx i) jobs) :
      PartyM hs C E RealSpec (List (List Bit))) =
        batchProgram hash K circuits settings (ctx i) jobs :=
    fun i => OptionT.ext (fst_map_recBatch hash K circuits settings (ctx i) jobs)
  rw [loggedWorld, withLog_run, map_bind, simulateQ_bind]
  refine bind_congr fun st => ?_
  rw [executePhaseR_erase worldRoles hRo, simulateQ_executePhase, through_worldRoles_world]
  simp only [hp]

end Real

end ThresholdLeanXmss.Dkg
