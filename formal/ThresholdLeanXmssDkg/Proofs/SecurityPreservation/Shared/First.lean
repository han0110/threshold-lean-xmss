module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Start
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Hops
public import ThresholdLeanXmssDkg.Proofs.Correctness.RunsUnion
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameHidden
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameSound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Walk

/-!
# The game with the first record at the recorded run

`passTreeRun` is one run of a tree with the record of a pass, with the shared event of the run, and
`passFirst` is `firstRunOf` at this run. With its records dropped, its block is the plain phase of
`treeProgram`, so the hops of the game with the first record hold at this run.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-! ## The recorded run and its game -/

/-- One recorded run of `tree` from the state `s`, answered by `streamWorld`. It gives the outputs
of the honest operators and the shared event of the run, as `sharedRunWith` computes it. -/
def passTreeRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    RunOf hs C net.State := fun tree s => do
  let before ← get
  let (state, steps) ← simulateQ (streamWorld prims D) (executePhaseR worldRoles D net
    ([] : Record C E) (treeFuel circuits settings) s.adversary fun i =>
      (passTree prims.hash K circuits settings plainShares none i (s.operators i) tree).run.run)
  let after ← get
  let records := fun i => (steps i).record []
  pure ((state, fun i => (steps i).output),
    decide (PassBad K D records ∨ ReusedBefore D before.2 records ∨ GlobalEvent prims after))

/-- The real game with the shared event and the first record. -/
def passFirst (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ProbComp (FirstState hs C A.net.State × StreamState hs C) :=
  firstRunOf prims runLimit D A (passTreeRun prims K circuits settings D A.net) ready

/-- The probability of `event` on the final state of `passFirst`. -/
def passFirstProb (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (event : FirstState hs C A.net.State × StreamState hs C → Prop) : ℝ :=
  (Pr{let r ← passFirst prims K circuits settings runLimit D A ready}[event r]).toReal

/-- The probability that the first record has a world with a collision in the domain `P`. -/
def passCollision (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (P : SetupQuery C → Prop) : ℝ :=
  passFirstProb prims K circuits settings runLimit D A ready fun r =>
    ∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims P world.1

/-! ## The block of the recorded run -/

/-- The recorded block of a run with the record of a pass. -/
def passBlock (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    OracleComp (WorldSpec (RoSpec hs C))
      (net.State × (C.Party → RStep (RoSpec hs C) C E RealSpec TreeOutput (Record C E))) :=
  executePhaseR worldRoles D net ([] : Record C E) (treeFuel circuits settings) s.adversary
    fun i => (passTree prims.hash K circuits settings plainShares none i (s.operators i)
      tree).run.run

/-- The shared event of the recorded block. -/
def passEvent (D : C.Coalition) {σ : Type} (before : StreamState hs C)
    (z : σ × (C.Party → RStep (RoSpec hs C) C E RealSpec TreeOutput (Record C E)))
    (after : StreamState hs C) : Bool :=
  decide (PassBad K D (fun i => (z.2 i).record []) ∨
    ReusedBefore D before.2 (fun i => (z.2 i).record []) ∨ GlobalEvent prims after)

omit [Fintype E] [DecidableEq E] in
/-- The recorded run is the block run of `passBlock` with the shared event. -/
theorem passTreeRun_eq_blockRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    passTreeRun prims K circuits settings D net =
      blockRun prims D (passBlock prims K circuits settings D net)
        (fun z => (z.1, fun i => (z.2 i).output)) (passEvent prims K D) := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- Each query bound of the plain phase of `treeProgram` holds for the recorded block. With its
records dropped, the block is that phase. -/
theorem passBlock_bound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) {p : (WorldSpec (RoSpec hs C)).Domain → Prop} {n : ℕ}
    (h : IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings) s.adversary
      fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree) p n) :
    IsQueryBoundP (passBlock prims K circuits settings D net tree s) p n := by
  rw [treeProgram_eq_drop prims K circuits settings s.operators tree] at h
  rw [executePhaseR_erase worldRoles (fun g oa => worldRoles_honest_map g oa) D net
    ([] : Record C E) (treeFuel circuits settings) s.adversary
    (fun i => (passTree prims.hash K circuits settings plainShares none i (s.operators i)
      tree).run.run), isQueryBoundP_map_iff] at h
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The recorded block keeps the honest budgets of each domain `P` of the class `c`. -/
theorem passBlock_keepsBudget {c : HashClass} {P : SetupQuery C → Prop}
    (hPc : ∀ q, P q → queryClass q = c) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    Collision.KeepsBudget prims K circuits settings c P net
      (passBlock prims K circuits settings D net) := by
  intro seed honestRun hbudget step hround tree s
  refine ⟨(GameCount.bound_iff _ _ _).2 (passBlock_bound prims K circuits settings D net tree s ?_),
    (GameCount.bound_iff _ _ _).2 (passBlock_bound prims K circuits settings D net tree s ?_)⟩
  · exact FirstCounts.isQueryBoundP_add (fun _ => Collision.counted_or prims hPc) _ _ _
      (FirstCounts.ownAdds_executePhase prims c D net step hround _ _ _)
      ((GameCount.bound_iff _ _ _).1 (hbudget.2 D net tree s))
  · exact (noCall_iff _ _).1 (Collision.noProgram_executePhase D net _ _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The recorded block makes at most `treeFuel * step` calls of the network and the honest calls of
the class budget `honestRun` of `Adds c`. -/
theorem passBlock_adds (c : HashClass) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ) (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims c) step)
    (honestRun : Tree → ℕ) (htree : FirstCounts.TreeHonest prims K circuits settings c honestRun)
    (tree : Tree) (s : RealState C net.State) :
    GameCount.Bound (FirstCounts.Adds prims c) (passBlock prims K circuits settings D net tree s)
      (treeFuel circuits settings * step + honestRun tree) :=
  (GameCount.bound_iff _ _ _).2 (passBlock_bound prims K circuits settings D net tree s
    (FirstCounts.isQueryBoundP_add (fun _ => FirstCounts.adds_or prims c) _ _ _
      (FirstCounts.ownAdds_executePhase prims c D net step hround _ _ _)
      ((GameCount.bound_iff _ _ _).1 (htree D net tree s))))

omit [Fintype E] [DecidableEq E] in
/-- Each outcome of the recorded block in `streamWorld` has an outcome of the plain phase of
`treeProgram` with the same world. -/
theorem passBlock_world (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (w : StreamState hs C) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D)
        (passBlock prims K circuits settings D net tree s)).run w),
      ∃ y ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net
        (treeFuel circuits settings) s.adversary fun i =>
          treeProgram prims.hash K circuits settings i (s.operators i) tree)).run w),
        y.2 = z.2 := by
  intro z hz
  refine ⟨((z.1.1, fun i => (z.1.2 i).output), z.2), ?_, rfl⟩
  rw [treeProgram_eq_drop prims K circuits settings s.operators tree, executePhaseR_erase worldRoles
    (fun g oa => worldRoles_honest_map g oa) D net ([] : Record C E) (treeFuel circuits settings)
    s.adversary (fun i => (passTree prims.hash K circuits settings plainShares none i
      (s.operators i) tree).run.run), simulateQ_map, StateT.run_map, support_map]
  exact ⟨z, hz, rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- Each outcome of the recorded run has an outcome of the plain phase of `treeProgram` with the
same world. -/
theorem passTreeRun_world (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (w : StreamState hs C) :
    ∀ x ∈ support ((passTreeRun prims K circuits settings D net tree s).run w),
      ∃ y ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net
        (treeFuel circuits settings) s.adversary fun i =>
          treeProgram prims.hash K circuits settings i (s.operators i) tree)).run w),
        y.2 = x.2 := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := RecordedCache.blockRun_world prims D
    (passBlock prims K circuits settings D net) (fun z => (z.1, fun i => (z.2 i).output))
    (passEvent prims K D) tree s w x hx
  obtain ⟨y, hy, hyz⟩ := passBlock_world prims K circuits settings D net tree s w z hz
  exact ⟨y, hy, hyz.trans hxz.symm⟩

omit [Fintype E] [DecidableEq E] in
/-- The recorded run keeps the provenance of the hidden keys, as the plain phase does. -/
theorem passTreeRun_provenance (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    ProvenanceRun prims D (passTreeRun prims K circuits settings D net) := by
  intro tree s world hw x hx
  obtain ⟨y, hy, he⟩ := passTreeRun_world prims K circuits settings D net tree s world x hx
  rw [← he]
  exact treePhaseProvenance prims K circuits settings D net tree s world hw y hy

/-- The recorded run adds at most `treeSetups tree` keys under each hidden name, as the plain
phase does. -/
theorem passTreeRun_hidden (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    HiddenRun D (passTreeRun prims K circuits settings D net) := by
  intro tree s w m hpar hb x hx
  obtain ⟨y, hy, he⟩ := passTreeRun_world prims K circuits settings D net tree s w x hx
  rw [← he]
  exact treePhase_hiddenKeyBound prims K circuits settings D net tree s w m hpar hb y hy

omit [Fintype E] [DecidableEq E] in
/-- The recorded run has the ledger of the coin keys of one run, as the plain phase does. -/
theorem passTreeRun_sound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .challenge) step) :
    SoundRun prims circuits settings step (passTreeRun prims K circuits settings D net) := by
  intro tree s w seen keys hs x hx
  obtain ⟨y, hy, he⟩ := passTreeRun_world prims K circuits settings D net tree s w x hx
  rw [← he]
  exact treePhase_soundCache prims K circuits settings D net step hround tree s w seen keys hs y hy

/-! ## The hops of the game with the first record -/

/-- The seeds differ after the seed generation, as `SeedsHopW`. The record of the seeds is before
each run. -/
def PassSeedsHop : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop),
    DkgTsigHashBounded circuits settings runLimit A q →
    passFirstProb prims K circuits settings runLimit D A.liftStreams ready
        (fun r => ∃ world, r.1.first = some (.seeds, world)) ≤
      seedGenHashError C q

/-- A collision in the domain `P` at the world of the first record, as `CollisionHopW`. -/
def PassCollisionHop (P : SetupQuery C → Prop) (error : ℕ → ℝ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop),
    DkgTsigHashBounded circuits settings runLimit A q →
    passCollision prims K circuits settings runLimit D A.liftStreams ready P ≤ error q

/-- The bound `ε tree` of a recorded run of `tree` with the shared event and no global event at its
end, from each start that passes the test `ready` and has no flag, as `RunBadW`. -/
def PassRunBad (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (ε : Tree → ℝ) : Prop :=
  ∀ (tree : Tree) (s : RealState C net.State) (world : StreamState hs C), ready s world →
    s.flag = false →
    (Pr{let r ← (passTreeRun prims K circuits settings D net tree s).run world}[
        r.1.2 = true ∧ ¬ GlobalEvent prims r.2]).toReal ≤ ε tree

/-- The union over the runs, as `RunsUnionHopW`. -/
def PassRunsUnion : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (ε : Tree → ℝ),
    (∀ tree, 0 ≤ ε tree) → PassRunBad prims K circuits settings D A.net ready ε →
    passFirstProb prims K circuits settings runLimit D A ready (fun r =>
        ∃ tree index world, r.1.first = some (.run tree index, world) ∧
          ¬ GlobalEvent prims world) ≤
      runLimit * (ε .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), ε (.bottom b))

/-- The readiness of a start for the bound of the shared event. The honest keys are consistent,
the caches are within the ledger, and the hidden keys have their provenance. It is `RunReadyL` of
the library with no clause on the kept top trees. -/
def PassReady (budget : StartBudget) (D : C.Coalition) {σ : Type} (s : RealState C σ)
    (world : StreamState hs C) : Prop :=
  seedsDiffer D (fun i => (s.operators i).keys) = false ∧ LedgerFits prims budget world ∧
    HiddenProvenance prims D world

/-- The readiness of each start up to the first record, as a statement. In the game that tests
`PassReady` at each start of a run, no start is recorded as not ready with no global event. It has
the form of `ReadyHopL`. -/
def PassReadyHop : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    passFirstProb prims K circuits settings runLimit D A.liftStreams
      (PassReady prims (startBudget circuits settings runLimit C q) D)
      (fun r => ∃ tree index world, r.1.first = some (.unready tree index, world) ∧
        ¬ GlobalEvent prims world) = 0

/-- The flag of the real game with the shared event comes with a first record, for each readiness
test, as a statement. It has the form of `FlagFirstHopW`. -/
def PassFlagFirst : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop),
    realProb prims K circuits settings runLimit true D A (fun r => r.2 = true) ≤
      passFirstProb prims K circuits settings runLimit D A ready fun r => r.1.first ≠ none

/-- `PassSeedsHop` is `seedsHopOf` at the recorded run. -/
theorem passSeedsHop : PassSeedsHop prims K circuits settings runLimit :=
  fun D A q ready bounded => seedsHopOf prims circuits settings runLimit D A q _ ready bounded

omit [Fintype E] [DecidableEq E] in
/-- `PassRunsUnion` is `runsUnionHopOf` at the recorded run. -/
theorem passRunsUnion : PassRunsUnion prims K circuits settings runLimit :=
  fun D A ready ε hpos hbad => RunsUnion.runsUnionHopOf prims runLimit D A _ ready ε hpos hbad

omit [Fintype E] [DecidableEq E] in
/-- Two echo hashes collide at the world of the first record with probability at most
`echoError`. -/
theorem passEchoHop :
    PassCollisionHop prims K circuits settings runLimit EchoDomain (echoError runLimit C) :=
  fun D A q ready hA => echoHopOf K circuits settings runLimit prims D A q ready hA
    (passBlock prims K circuits settings D A.liftStreams.net)
    (fun z => (z.1, fun i => (z.2 i).output)) (passEvent prims K D)
    (passBlock_keepsBudget prims K circuits settings echoDomain_class D A.liftStreams.net)

omit [Fintype E] [DecidableEq E] in
/-- Two derived keys collide at the world of the first record with probability at most
`reuseError`. -/
theorem passReuseHop :
    PassCollisionHop prims K circuits settings runLimit DeriveDomain (reuseError runLimit C) :=
  fun D A q ready hA => reuseHopOf K circuits settings runLimit prims D A q ready hA
    (passBlock prims K circuits settings D A.liftStreams.net)
    (fun z => (z.1, fun i => (z.2 i).output)) (passEvent prims K D)
    (passBlock_keepsBudget prims K circuits settings deriveDomain_class D A.liftStreams.net)

omit [Fintype E] [DecidableEq E] in
/-- Two copy hashes collide at the world of the first record with probability at most
`copyError`. -/
theorem passCopyHop :
    PassCollisionHop prims K circuits settings runLimit CopyDomain
      (copyError settings runLimit C) :=
  fun D A q ready hA => copyHopOf K circuits settings runLimit prims D A q ready hA
    (passBlock prims K circuits settings D A.liftStreams.net)
    (fun z => (z.1, fun i => (z.2 i).output)) (passEvent prims K D)
    (passBlock_keepsBudget prims K circuits settings copyDomain_class D A.liftStreams.net)

omit [Fintype E] [DecidableEq E] in
/-- Two history or digest cells collide at the world of the first record with probability at most
`splitError`. -/
theorem passSplitHop :
    PassCollisionHop prims K circuits settings runLimit SplitHashDomain
      (splitError settings runLimit C) :=
  fun D A q ready hA => splitHopOf K circuits settings runLimit prims D A q ready hA
    (passBlock prims K circuits settings D A.liftStreams.net)
    (fun z => (z.1, fun i => (z.2 i).output)) (passEvent prims K D)
    (passBlock_keepsBudget prims K circuits settings splitHashDomain_class D A.liftStreams.net)

end ThresholdLeanXmssSecurity.DkgSecurityProof
