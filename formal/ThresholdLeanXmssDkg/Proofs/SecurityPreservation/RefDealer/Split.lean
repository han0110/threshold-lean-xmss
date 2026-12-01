module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.HopsGlue
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Erasure
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Birthday
public import ThresholdLeanXmssDkg.Proofs.Correctness.MonitorReplay
public import ThresholdLeanXmssDkg.Proofs.Correctness.Readiness

/-!
# The split of `SharedRefDealer`

`RefInv keys D s w` states that each honest operator holds `keys`, and with no flag each kept
honest output is the output of `referenceTree` for each good `H` that agrees with the hash cache.
`RefRunKeeps Th` states that one real recorded run keeps the invariant, from `PassCleanOutput`.
`RefSigning` compares the two signing phases from a state with the invariant.
Together they prove `SharedRefDealer`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_pure)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-! ## The invariant -/

/-- The output of `referenceTree` with `H` fixed to `h`, on the seeds and the parameter of the
keys `keys`. -/
def refOutput (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) (h : (t : ι) → hs.Range t)
    (held : HeldTop) (tree : Tree) : Option TreeOutput :=
  (referenceTree (tsigAt prims h) (Tsig.F (tsigAt prims h) (gameSeeds D keys)) (gameParam D keys)
    held tree).run

/-- The honest keys are consistent, and each kept output of an honest operator is the output of
`referenceTree` on the seeds and the parameter of the game, for each good `h` that agrees with
`cache`. A bottom tree has the kept top tree of its operator. -/
def RefOutputs (D : C.Coalition) {σ : Type} (s : RealState C σ) (cache : hs.QueryCache) : Prop :=
  seedsDiffer D (fun i => (s.operators i).keys) = false ∧
    ∀ i, i ∉ D.1 → ∀ h, Good prims h → Agrees h cache →
      (∀ t, (s.operators i).top = some t → ∃ tree leaves,
        refOutput prims D (fun i => (s.operators i).keys) h emptyHeld .top =
          some (.top tree leaves) ∧ t = ⟨leaves, tree.root⟩ ∧ s.topOutput i = some tree) ∧
      (∀ b bt, (s.operators i).bottom b = some bt → ∃ t, (s.operators i).top = some t ∧
        refOutput prims D (fun i => (s.operators i).keys) h t (.bottom b) = some (.bottom bt))

/-- The invariant of a state of the game. Each operator holds the keys `keys`, the hash cache holds
no input of the table, and with no flag the kept outputs are the reference outputs. -/
def RefInv (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) {σ : Type}
    (s : RealState C σ) (w : LogState hs C) : Prop :=
  (∀ i, (s.operators i).keys = keys i) ∧ NoMpc prims w.1.1 ∧
    (s.flag = false → RefOutputs prims D s w.1.1)

/-! ## The parts -/

/-- One real recorded run of `tree` keeps the invariant. With no flag after the run, no honest
operator kept a wrong output, because a wrong output needs a bad check in the records of the run or a
global event after it. -/
def RefRunKeeps (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
      (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) (s : RealState C net.State)
      (w : LogState hs C), RefInv prims keys D s w →
      ∀ z ∈ support (((sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net
          (fun i => passTree prims.hash K circuits settings plainShares none i (s.operators i) tree)
          tree).run s).run w),
        RefInv prims keys D z.1.2 z.2

/-- The signing phase from a state with the invariant. With the outputs of the operators it wins with
no flag at most as often as with the answers of the dealer on the seeds of the game. -/
def RefSigning (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
      (s : RealState C A.net.State) (w : LogState hs C), RefInv prims keys D s w →
      s.log = ⟨fun _ => none, []⟩ →
      Pr{let z ← ((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          true Mode.real D A (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
          (fun _ => none)).run s).run w}[z.1.1 = true ∧ z.1.2.flag = false] ≤
        Pr{let z ← ((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          false Mode.real D A (gameParam D keys) (gameSeeds D keys)
          (fun i => (keys i).getD noKeys) (fun _ => none)).run s).run w}[
          z.1.1 = true ∧ z.1.2.flag = false]

/-! ## The runs keep the invariant -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A real run of `tree` is the recorded run of `passTree` with the opened sharing of a real run. -/
theorem sharedRun_real {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
    (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    sharedRun prims K circuits settings impl view Mode.real D net publicParam seeds dealt emu tree =
      (get >>= fun s => sharedRunWith prims K circuits settings impl view D net
        (fun i => passTree prims.hash K circuits settings plainShares none i (s.operators i) tree)
        tree) := by
  unfold sharedRun
  simp [Mode.real]

omit [Fintype E] [DecidableEq E] in
/-- The real runs of a tree keep the invariant. -/
theorem sharedRuns_keeps (Th : HashInput → HashOutput) (keeps : RefRunKeeps prims K circuits settings Th)
    (batch : 0 < settings.batchSize) (compute : CircuitsCompute C circuits Th)
    (lanes : LanesAgree prims Th) (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C net.State) (w : LogState hs C), RefInv prims keys D s w →
      ∀ z ∈ support (((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          Mode.real D net publicParam seeds dealt emu tree count).run s).run w),
        RefInv prims keys D z.1.2 z.2
  | 0, s, w, h, z, hz => by
    simp only [sharedRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | count + 1, s, w, h, z, hz => by
    simp only [sharedRuns, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hmay
    · rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [sharedRun_real, StateT.run_bind, StateT.run_get, pure_bind] at hy
      exact sharedRuns_keeps Th keeps batch compute lanes keys D net publicParam seeds dealt emu
        tree count y.1.2 y.2 (keeps batch compute lanes keys D net tree s w h y hy) z hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h

/-! ## The glue -/

/-- An event of a bind is at most as likely as an event of another bind with the same first program,
when it holds on the support of the first program. -/
theorem probEvent_bind_le_of_support {α β γ : Type} (oa : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop)
    (h : ∀ a ∈ support oa, Pr{let z ← f a}[P z] ≤ Pr{let z ← g a}[Q z]) :
    Pr{let z ← oa >>= f}[P z] ≤ Pr{let z ← oa >>= g}[Q z] := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support oa
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [prEvent_eq_zero_of_not_mem_support oa ha, zero_mul, zero_mul]

/-- An outcome in `loggedWorld` with the log dropped is an outcome in `streamWorld`. -/
theorem loggedWorld_support_stream (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (w : LogState hs C)
    (z : α × LogState hs C) (hz : z ∈ support ((simulateQ (loggedWorld prims D) oa).run w)) :
    (z.1, z.2.1) ∈ support ((simulateQ (streamWorld prims D) oa).run w.1) := by
  have hl := withLog_run (streamWorld prims D) countedCells oa w.1 w.2
  rw [show withLog (streamWorld prims D) countedCells = loggedWorld prims D from rfl] at hl
  rw [← hl, support_map]
  exact ⟨z, hz, rfl⟩

/-- A run in `loggedWorld` from a hash cache with no input of the table ends with no such input. -/
theorem loggedWorld_noMpc (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (w : LogState hs C) (hw : NoMpc prims w.1.1) :
    ∀ z ∈ support ((simulateQ (loggedWorld prims D) oa).run w), NoMpc prims z.2.1.1 := fun z hz =>
  streamWorld_noMpc prims D oa w.1 hw _ (loggedWorld_support_stream prims D oa w z hz)

/-- A run in `loggedWorld` only adds cells to the hash cache. -/
theorem loggedWorld_cache_le (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (w : LogState hs C) :
    ∀ z ∈ support ((simulateQ (loggedWorld prims D) oa).run w), w.1.1 ≤ z.2.1.1 := fun z hz =>
  (streamWorld_le prims D oa w.1 _ (loggedWorld_support_stream prims D oa w z hz)).1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The state of the rest after the vote of the seed generation has the invariant with the keys after
the vote. -/
theorem refInv_votedStart {σ : Type} (D : C.Coalition) (state state' : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) (w : LogState hs C)
    (hw : NoMpc prims w.1.1) :
    RefInv prims (committed ok keys) D (votedStart D (startState D state keys) state' ok) w := by
  refine ⟨fun i => rfl, hw, fun hflag => ⟨?_, fun i _ h _ _ => ⟨fun t ht => ?_, fun b bt hb => ?_⟩⟩⟩
  · simp only [votedStart, startState, Bool.or_eq_false_iff] at hflag
    cases ok
    · simp [seedsDiffer, committed, votedStart, startState]
    · exact hflag.1
  · simp [votedStart, startState] at ht
  · simp [votedStart, startState] at hb

section Log

variable (D : C.Coalition)

omit [Fintype E] [DecidableEq E] in
/-- One recorded run on a state with another log is the run with that log. -/
theorem sharedRunWith_log (net : NetAdversary (RoSpec hs C) C E)
    (program : C.Party → RecM (RoSpec hs C) C E TreeOutput) (tree : Tree)
    (s : RealState C net.State) (l : SignLog C) (w : LogState hs C) :
    ((sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net program
        tree).run { s with log := l }).run w =
      (fun z => ((z.1.1, { z.1.2 with log := l }), z.2)) <$>
        ((sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net program
          tree).run s).run w := by
  unfold sharedRunWith inWorld
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, 
    StateT.run_set, map_bind, bind_assoc, StateT.run_pure, map_pure, bind_map_left]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- Real runs of a tree on a state with another log are the runs with that log. -/
theorem sharedRuns_log (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C net.State) (l : SignLog C) (w : LogState hs C),
      ((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real D net
          publicParam seeds dealt emu tree count).run { s with log := l }).run w =
        (fun z => ((z.1.1, { z.1.2 with log := l }), z.2)) <$>
          ((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real D
            net publicParam seeds dealt emu tree count).run s).run w
  | 0, s, l, w => by simp [sharedRuns]
  | count + 1, s, l, w => by
    have hmay : mayRun runLimit D { s with log := l } tree = mayRun runLimit D s tree := by
      cases tree <;> rfl
    simp only [sharedRuns, StateT.run_bind, StateT.run_get, pure_bind, hmay]
    split_ifs
    · rw [sharedRun_real]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, map_bind]
      erw [sharedRunWith_log]
      rw [bind_map_left]
      refine bind_congr fun z => ?_
      exact sharedRuns_log net publicParam seeds dealt emu tree count z.1.2 l z.2
    · simp

omit [Fintype E] [DecidableEq E] in
/-- Real runs of a tree keep the log. -/
theorem sharedRuns_keeps_log (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) (count : ℕ) (s : RealState C net.State) (w : LogState hs C) :
    ∀ z ∈ support (((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net publicParam seeds dealt emu tree count).run s).run w), z.1.2.log = s.log := by
  intro z hz
  have hz' : z ∈ support (((sharedRuns prims K circuits settings runLimit (loggedWorld prims D)
      Prod.fst Mode.real D net publicParam seeds dealt emu tree count).run
        { s with log := s.log }).run w) := hz
  rw [sharedRuns_log prims K circuits settings runLimit D net publicParam seeds dealt emu tree count
    s s.log w, support_map] at hz'
  obtain ⟨z', -, rfl⟩ := hz'
  rfl

end Log

omit [Fintype E] [DecidableEq E] in
/-- `SharedRefDealer` from the two parts. -/
theorem sharedRefDealer_of_parts (Th : HashInput → HashOutput)
    (keeps : RefRunKeeps prims K circuits settings Th)
    (signing : RefSigning prims K circuits settings runLimit Th) :
    SharedRefDealer prims K circuits settings runLimit Th := by
  intro batch compute lanes D A
  unfold realProb
  refine ENNReal.toReal_mono ?_ ?_
  · exact prEvent_ne_top _
  unfold sharedReal sharedRestOf sharedRest
  simp only [inWorld, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, pure_bind,
    bind_assoc]
  refine probEvent_bind_le_of_support _ _ _ _ _ fun p hp => ?_
  refine probEvent_bind_le_of_support _ _ _ _ _ fun v hv => ?_
  have hmpc : NoMpc prims v.2.1.1 :=
    loggedWorld_noMpc prims D _ _ (loggedWorld_noMpc prims D _ _ (noMpc_empty prims) p hp) v hv
  refine probEvent_bind_le_of_support _ _ _ _ _ fun y hy => ?_
  have hinv := sharedRuns_keeps prims K circuits settings runLimit Th keeps batch compute lanes
    (committed v.1.2 p.1.2) D A.liftStreams.net _ _ _ _ .top runLimit _ v.2
    (refInv_votedStart prims D p.1.1 v.1.1 p.1.2 v.1.2 v.2 hmpc) y hy
  rcases hok : v.1.2 with _ | _
  · have htop : topHolder D y.1.2 = none := by
      unfold topHolder
      split
      · next i _ =>
        rw [hinv.1 i, hok]
        rfl
      · rfl
    simp [sharedSigning, htop, Clean]
  · rw [hok] at hinv
    have hlog : y.1.2.log = ⟨fun _ => none, []⟩ :=
      sharedRuns_keeps_log prims K circuits settings runLimit D A.liftStreams.net _ _ _ _ .top
        runLimit _ v.2 y hy
    have h := signing batch compute lanes p.1.2 D A.liftStreams y.1.2 y.2 hinv hlog
    simp only [Clean, StateT.run_pure, bind_pure_comp, prEvent_map, Vote.committed_true]
    exact h

/-! ## One real run -/

/-- The top tree of a run of `tree` at an operator. The top tree runs from `emptyHeld`, and a bottom
tree runs from the kept top tree of the operator. -/
def treeTop (operator : OperatorState C) : Tree → Option HeldTop
  | .top => some emptyHeld
  | .bottom _ => operator.top

/-- The outputs of one real recorded run. From a state whose kept outputs are the reference outputs,
an honest output of a run with no bad check in its records and no global event at its end is the
output of `referenceTree` on the seeds and the parameter of the game, with the top tree of its
operator, for each good `h` that agrees with the end cache. -/
def PassCleanOutput (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
      (s : RealState C net.State) (w : LogState hs C), NoMpc prims w.1.1 →
      RefOutputs prims D s w.1.1 →
      ∀ r ∈ support ((simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net
          ([] : Record C E) (treeFuel circuits settings) s.adversary fun i =>
            (passTree prims.hash K circuits settings plainShares none i (s.operators i)
              tree).run.run)).run w),
        ¬ PassBad K D (fun i => (r.1.2 i).record []) → ¬ GlobalEvent prims r.2.1 →
        ∀ i, i ∉ D.1 → ∀ o, (r.1.2 i).output = some o → ∀ h, Good prims h → Agrees h r.2.1.1 →
          ∃ top, treeTop (s.operators i) tree = some top ∧
            refOutput prims D (fun i => (s.operators i).keys) h top tree = some o

/-- A wrong output of one real recorded run has a bad check in the records of the run. -/
def PassWrongCheck (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
      (s : RealState C net.State) (w : LogState hs C), NoMpc prims w.1.1 →
      RefOutputs prims D s w.1.1 →
      ∀ r ∈ support ((simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net
          ([] : Record C E) (treeFuel circuits settings) s.adversary fun i =>
            (passTree prims.hash K circuits settings plainShares none i (s.operators i)
              tree).run.run)).run w),
        ¬ GlobalEvent prims r.2.1 →
        ∀ i, i ∉ D.1 → ∀ o, (r.1.2 i).output = some o → ∀ h, Good prims h → Agrees h r.2.1.1 →
          ¬ (∃ top, treeTop (s.operators i) tree = some top ∧
            refOutput prims D (fun i => (s.operators i).keys) h top tree = some o) →
          PassBad K D fun i => (r.1.2 i).record []

omit [Fintype E] [DecidableEq E] in
/-- `PassCleanOutput` from `PassWrongCheck`. -/
theorem passCleanOutput_of (Th : HashInput → HashOutput)
    (wrong : PassWrongCheck prims K circuits settings Th) :
    PassCleanOutput prims K circuits settings Th := by
  intro batch compute lanes D net tree s w hmpc hout r hr hbad hglobal i hi o ho h hg ha
  by_contra hnot
  exact hbad (wrong batch compute lanes D net tree s w hmpc hout r hr hglobal i hi o ho h hg ha
    hnot)

omit [Fintype E] [DecidableEq E] in
/-- An outcome of `sharedRunWith` in `loggedWorld` is an outcome of its phase and of its vote, with
the state `afterRun` of the run. -/
theorem sharedRunWith_support (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (program : C.Party → RecM (RoSpec hs C) C E TreeOutput) (tree : Tree)
    (s : RealState C net.State) (w : LogState hs C)
    (z : (PUnit × RealState C net.State) × LogState hs C)
    (hz : z ∈ support (((sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net
      program tree).run s).run w)) :
    ∃ r ∈ support ((simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net
        ([] : Record C E) (treeFuel circuits settings) s.adversary fun i =>
          (program i).run.run)).run w),
      ∃ v ∈ support ((simulateQ (loggedWorld prims D) (voteRound worldRoles D net r.1.1 fun i =>
        ((r.1.2 i).output).bind (treeVote prims.hash tree))).run r.2),
      z.2 = v.2 ∧ z.1.2 = afterRun D s v.1.1 (fun i => (r.1.2 i).output)
        (decide (PassBad K D (fun i => (r.1.2 i).record []) ∨
          ReusedBefore D w.1.2 (fun i => (r.1.2 i).record []) ∨ GlobalEvent prims r.2.1))
        v.1.2 tree := by
  unfold sharedRunWith inWorld at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, StateT.run_map,
    StateT.run_set, bind_assoc, mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨x, ⟨x1, hx1, rfl⟩, r, hr, x2, ⟨x3, hx3, rfl⟩, v, hv, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hx1 hx3
  subst hx1 hx3
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨r, hr, v, hv, rfl, rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- `RefRunKeeps` from the outputs of one run. -/
theorem refRunKeeps_of_clean (Th : HashInput → HashOutput)
    (clean : PassCleanOutput prims K circuits settings Th) :
    RefRunKeeps prims K circuits settings Th := by
  intro batch compute lanes keys D net tree s w hinv z hz
  obtain ⟨r, hr, v, hv, hz2, hz1⟩ :=
    sharedRunWith_support prims K circuits settings D net _ tree s w z hz
  have hkeys : ∀ i, (z.1.2.operators i).keys = (s.operators i).keys := fun i => by
    rw [hz1]
    exact Ready.keep_keys _ _ _
  refine ⟨fun i => (hkeys i).trans (hinv.1 i),
    hz2 ▸ loggedWorld_noMpc prims D _ r.2 (loggedWorld_noMpc prims D _ w hinv.2.1 r hr) v hv,
    fun hflag => ?_⟩
  rw [hz1] at hflag
  simp only [afterRun, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or] at hflag
  obtain ⟨⟨hs₀, hbad, -, hglobal⟩, -⟩ := hflag
  obtain ⟨hsame, hout⟩ := hinv.2.2 hs₀
  have hrv : r.2.1.1 ≤ z.2.1.1 := hz2 ▸ loggedWorld_cache_le prims D _ r.2 v hv
  have hle : w.1.1 ≤ z.2.1.1 := le_trans (loggedWorld_cache_le prims D _ w r hr) hrv
  have hk : (fun i => (z.1.2.operators i).keys) = fun i => (s.operators i).keys := funext hkeys
  refine ⟨by rw [hk]; exact hsame, fun i hi h hg ha => ?_⟩
  have ha' : Agrees h w.1.1 := Agrees.mono hle ha
  have ha'' : Agrees h r.2.1.1 := Agrees.mono hrv ha
  have hnew' : ∀ o, committed v.1.2 (fun i => (r.1.2 i).output) i = some o →
      ∃ top, treeTop (s.operators i) tree = some top ∧
        refOutput prims D (fun i => (s.operators i).keys) h top tree = some o := fun o ho =>
    clean batch compute lanes D net tree s w hinv.2.1 (hinv.2.2 hs₀) r hr hbad hglobal i hi o
      (Vote.committed_eq_some ho) h hg ha''
  obtain ⟨htop, hbottom⟩ := hout i hi h hg ha'
  rw [hk, hz1]
  cases tree with
  | top =>
    refine ⟨fun t ht => ?_, fun b bt hb => ?_⟩
    · simp only [afterRun, OperatorState.keep] at ht
      rcases hst : (s.operators i).top with _ | t'
      · simp only [hst, Option.orElse_eq_orElse, Option.orElse_none] at ht
        rcases hro : committed v.1.2 (fun i => (r.1.2 i).output) i with _ | o
        · rw [hro] at ht
          simp at ht
        · obtain ⟨top, htop', hD⟩ := hnew' o hro
          simp only [treeTop, Option.some.injEq] at htop'
          subst htop'
          rw [hro] at ht
          cases o with
          | top tree leaves =>
            simp only [Option.some.injEq] at ht
            exact ⟨tree, leaves, hD, ht.symm, by simp [afterRun, recordTop, hst, hro]⟩
          | bottom _ => simp at ht
      · simp only [hst, Option.orElse_eq_orElse, Option.orElse_some] at ht
        obtain ⟨tree, leaves, h1, h2, h3⟩ := htop t (hst.trans ht)
        exact ⟨tree, leaves, h1, h2, by simp [afterRun, recordTop, hst, h3]⟩
    · simp only [afterRun, OperatorState.keep] at hb
      obtain ⟨t, ht, hD⟩ := hbottom b bt hb
      exact ⟨t, by simp only [afterRun, OperatorState.keep]; rw [ht]; rfl, hD⟩
  | bottom b₀ =>
    refine ⟨fun t ht => ?_, fun b bt hb => ?_⟩
    · simp only [afterRun, OperatorState.keep] at ht
      obtain ⟨tree, leaves, h1, h2, h3⟩ := htop t ht
      exact ⟨tree, leaves, h1, h2, by simpa [afterRun, recordTop] using h3⟩
    · simp only [afterRun, OperatorState.keep] at hb ⊢
      by_cases hbb : b = b₀
      · subst hbb
        rw [Function.update_self] at hb
        rcases hsb : (s.operators i).bottom b with _ | bt'
        · simp only [hsb, Option.orElse_eq_orElse, Option.orElse_none] at hb
          rcases hro : committed v.1.2 (fun i => (r.1.2 i).output) i with _ | o
          · rw [hro] at hb
            simp at hb
          · obtain ⟨top, htop', hD⟩ := hnew' o hro
            refine ⟨top, htop', ?_⟩
            rw [hD]
            rw [hro] at hb
            cases o with
            | top _ _ => simp at hb
            | bottom bt'' =>
              simp only [Option.some.injEq] at hb
              rw [hb]
        · simp only [hsb, Option.orElse_eq_orElse, Option.orElse_some] at hb
          exact hbottom b bt (hsb.trans hb)
      · rw [Function.update_of_ne hbb] at hb
        exact hbottom b bt hb

omit [Fintype E] [DecidableEq E] in
/-- `SharedRefDealer` from the outputs of one run and the signing phase. -/
theorem sharedRefDealer_of_clean (Th : HashInput → HashOutput)
    (clean : PassCleanOutput prims K circuits settings Th)
    (signing : RefSigning prims K circuits settings runLimit Th) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_parts prims K circuits settings runLimit Th
    (refRunKeeps_of_clean prims K circuits settings Th clean) signing

/-! ## A one-sided coupling for the coupling of the signing phases -/

section Le

variable {A B A' B' A'' B'' : Type}

/-- From inputs related by `P`, the left program `X` and the right program `Y` end in outputs related
by `Q`, for the order of the probabilities of two events after two continuations. Each pair of
continuations whose probabilities are ordered on the outputs with `Q` has ordered probabilities after
`X` and `Y`. -/
def LeArrow (P : A → B → Prop) (X : A → ProbComp A') (Y : B → ProbComp B') (Q : A' → B' → Prop) : Prop :=
  ∀ a b, P a b → ∀ (γ δ : Type) (kT : A' → ProbComp γ) (kF : B' → ProbComp δ) (ET : γ → Prop) (EF : δ → Prop),
    (∀ a' b', Q a' b' → Pr{let z ← kT a'}[ET z] ≤ Pr{let z ← kF b'}[EF z]) →
    Pr{let z ← X a >>= kT}[ET z] ≤ Pr{let z ← Y b >>= kF}[EF z]

theorem le_prEvent_bind_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, ε ≤ Pr{let y ← f a}[q y]) : ε ≤ Pr{let y ← mx >>= f}[q y] := by
  rw [bind_eq_attach_bind mx f]
  exact le_prEvent_bind_of_forall_le _ (OracleComp.prEvent_true_eq_one _) _ q fun a => h a.1 a.2

theorem LeArrow.comp {P : A → B → Prop} {X : A → ProbComp A'} {Y : B → ProbComp B'} {Q : A' → B' → Prop}
    {X' : A' → ProbComp A''} {Y' : B' → ProbComp B''} {R : A'' → B'' → Prop}
    (h₁ : LeArrow P X Y Q) (h₂ : LeArrow Q X' Y' R) :
    LeArrow P (fun a => X a >>= X') (fun b => Y b >>= Y') R := by
  intro a b hab γ δ kT kF ET EF hk
  simp only [bind_assoc]
  exact h₁ a b hab γ δ (fun a' => X' a' >>= kT) (fun b' => Y' b' >>= kF) ET EF fun a' b' hq =>
    h₂ a' b' hq γ δ kT kF ET EF hk

theorem LeArrow.mono {P P' : A → B → Prop} {X : A → ProbComp A'} {Y : B → ProbComp B'} {Q Q' : A' → B' → Prop}
    (h : LeArrow P X Y Q) (hP : ∀ a b, P' a b → P a b) (hQ : ∀ a' b', Q a' b' → Q' a' b') : LeArrow P' X Y Q' :=
  fun a b hab γ δ kT kF ET EF hk => h a b (hP a b hab) γ δ kT kF ET EF fun a' b' hq => hk a' b' (hQ a' b' hq)

/-- The escape. Outputs of the left program keep a property `L` of the inputs, and `L` relates to
each right output. -/
theorem leArrow_escape {L : A → Prop} {L' : A' → Prop} {X : A → ProbComp A'} {Y : B → ProbComp B'}
    (hX : ∀ a, L a → ∀ a' ∈ support (X a), L' a') :
    LeArrow (fun a _ => L a) X Y (fun a' _ => L' a') := by
  intro a b ha γ δ kT kF ET EF hk
  refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ (ε := ⨅ b' ∈ support (Y b),
    Pr{let z ← kF b'}[EF z]) fun a' ha' => le_iInf₂ fun b' _ => hk a' b' (hX a ha a' ha')) ?_
  exact le_prEvent_bind_of_support _ _ _ _ fun b' hb' => iInf₂_le b' hb'

theorem LeArrow.or {P₁ P₂ : A → B → Prop} {X : A → ProbComp A'} {Y : B → ProbComp B'} {Q : A' → B' → Prop}
    (h₁ : LeArrow P₁ X Y Q) (h₂ : LeArrow P₂ X Y Q) : LeArrow (fun a b => P₁ a b ∨ P₂ a b) X Y Q :=
  fun a b hab => hab.elim (h₁ a b) (h₂ a b)

/-- The two programs are maps of one program, and its outcomes give related outputs. -/
theorem leArrow_common {P : A → B → Prop} {X : A → ProbComp A'} {Y : B → ProbComp B'} {Q : A' → B' → Prop}
    (h : ∀ a b, P a b → ∃ (Z : Type) (z : ProbComp Z) (f : Z → A') (g : Z → B'), X a = f <$> z ∧ Y b = g <$> z ∧
      ∀ c ∈ support z, Q (f c) (g c)) : LeArrow P X Y Q := by
  intro a b hab γ δ kT kF ET EF hk
  obtain ⟨Z, z, f, g, hX, hY, hQ⟩ := h a b hab
  rw [hX, hY, bind_map_left, bind_map_left]
  exact probEvent_bind_le_of_support _ _ _ _ _ fun c hc => hk (f c) (g c) (hQ c hc)

/-! ### The signing layer as one state -/

variable {σ : Type}

/-- A program of the signing layer from its three states. -/
def runSig {α : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α)
    (u : TsigState C × RealState C σ × LogState hs C) : ProbComp (α × (TsigState C × RealState C σ × LogState hs C)) :=
  (fun o => (o.1.1.1, (o.1.1.2, o.1.2, o.2))) <$> ((x.run u.1).run u.2.1).run u.2.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runSig_pure {α : Type} (a : α) (u : TsigState C × RealState C σ × LogState hs C) :
    runSig (pure a : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) u = pure (a, u) := by
  simp [runSig]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runSig_bind {α β : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α)
    (f : α → StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) β) (u : TsigState C × RealState C σ × LogState hs C) :
    runSig (x >>= f) u = runSig x u >>= fun o => runSig (f o.1) o.2 := by
  simp [runSig, StateT.run_bind, map_bind, bind_map_left]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A property of the states that each call of the left oracles keeps is kept by each program. -/
theorem keeps_simulateQ {κ : Type} {spec : OracleSpec κ}
    (H : QueryImpl spec (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ)))
    (L : TsigState C × RealState C σ × LogState hs C → Prop)
    (hH : ∀ t u, L u → ∀ o ∈ support (runSig (H t) u), L o.2) {α : Type} (oa : OracleComp spec α) :
    ∀ u, L u → ∀ o ∈ support (runSig (simulateQ H oa) u), L o.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro u hu o ho
    rw [simulateQ_pure, runSig_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact hu
  | query_bind t k ih =>
    intro u hu o ho
    rw [simulateQ_query_bind, runSig_bind, mem_support_bind_iff] at ho
    obtain ⟨o', ho', ho⟩ := ho
    exact ih o'.1 o'.2 (hH t u hu o' ho') o ho

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The one-sided coupling of two oracles up to an escape of the left side. Each call keeps the
relation `G` with equal answers or reaches the escape `L`, and the left oracles keep `L`. -/
theorem leArrow_simulateQ {κ : Type} {spec : OracleSpec κ}
    (HT HF : QueryImpl spec (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ)))
    (L : TsigState C × RealState C σ × LogState hs C → Prop)
    (G : TsigState C × RealState C σ × LogState hs C → TsigState C × RealState C σ × LogState hs C → Prop)
    (hstep : ∀ t, LeArrow G (runSig (HT t)) (runSig (HF t)) fun oT oF => L oT.2 ∨ (oT.1 = oF.1 ∧ G oT.2 oF.2))
    (hL : ∀ t u, L u → ∀ o ∈ support (runSig (HT t) u), L o.2) {α : Type} (oa : OracleComp spec α) :
    LeArrow (fun u v => L u ∨ G u v) (runSig (simulateQ HT oa)) (runSig (simulateQ HF oa))
      fun oT oF => L oT.2 ∨ (oT.1 = oF.1 ∧ G oT.2 oF.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    refine leArrow_common fun u v huv => ⟨Unit, pure (), fun _ => (a, u), fun _ => (a, v), ?_, ?_, ?_⟩
    · simp [runSig_pure]
    · simp [runSig_pure]
    · intro _ _
      exact huv.imp id fun h => ⟨rfl, h⟩
  | query_bind t k ih =>
    have e : ∀ (H : QueryImpl spec (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ))),
        runSig (simulateQ H (liftM (OracleSpec.query t) >>= k)) =
          fun u => runSig (H t) u >>= fun o => runSig (simulateQ H (k o.1)) o.2 := fun H => by
      funext u
      rw [simulateQ_query_bind, runSig_bind]
      rfl
    rw [e HT, e HF]
    refine LeArrow.comp (Q := fun oT oF => L oT.2 ∨ (oT.1 = oF.1 ∧ G oT.2 oF.2)) ?_ ?_
    · refine LeArrow.or ?_ (hstep t)
      exact (leArrow_escape (L := L) (L' := fun o : spec.Range t × (TsigState C × RealState C σ × LogState hs C) => L o.2)
        (Y := runSig (HF t)) (hL t)).mono (fun _ _ h => h) fun _ _ h => Or.inl h
    · refine LeArrow.or ?_ ?_
      · exact (leArrow_escape (L := fun o : spec.Range t × (TsigState C × RealState C σ × LogState hs C) => L o.2)
          (L' := fun o : α × (TsigState C × RealState C σ × LogState hs C) => L o.2)
          (Y := fun o : spec.Range t × (TsigState C × RealState C σ × LogState hs C) => runSig (simulateQ HF (k o.1)) o.2)
          fun o ho o' ho' => keeps_simulateQ HT L hL (k o.1) o.2 ho o' ho').mono (fun _ _ h => h)
            fun _ _ h => Or.inl h
      · rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ ⟨hans, hG⟩
        dsimp only at hans hG ⊢
        subst hans
        exact ih a₁ u₁ u₂ (Or.inr hG)

end Le

/-! ## The flag only grows -/

section FlagUp

variable (D : C.Coalition) {σ : Type}

/-- From each state with the flag, each outcome of `x` has the flag. -/
def FlagUp {α : Type} (x : SharedM C ProbComp (LogState hs C) σ α) : Prop :=
  ∀ s w, s.flag = true → ∀ z ∈ support ((x.run s).run w), z.1.2.flag = true

/-- `FlagUp` from each signing state. -/
def FlagUpT {α : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) : Prop :=
  ∀ st, FlagUp (x.run st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_pure {α : Type} (a : α) : FlagUp (pure a : SharedM C ProbComp (LogState hs C) σ α) := by
  intro s w hs z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem FlagUp.bind {α β : Type} {x : SharedM C ProbComp (LogState hs C) σ α} {f : α → SharedM C ProbComp (LogState hs C) σ β}
    (hx : FlagUp x) (hf : ∀ a, FlagUp (f a)) : FlagUp (x >>= f) := by
  intro s w hs z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact hf y.1.1 y.1.2 y.2 (hx s w hs y hy) z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_get_bind {α : Type} {f : RealState C σ → SharedM C ProbComp (LogState hs C) σ α}
    (hf : ∀ s, FlagUp (f s)) : FlagUp (get >>= f) := by
  intro s w hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s s w hs z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_lift {α : Type} (X : StateT (LogState hs C) ProbComp α) :
    FlagUp (StateT.lift X : SharedM C ProbComp (LogState hs C) σ α) := by
  intro s w hs z hz
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_modify (f : RealState C σ → RealState C σ) (hf : ∀ s, (f s).flag = s.flag) :
    FlagUp (modify f : SharedM C ProbComp (LogState hs C) σ PUnit) := by
  intro s w hs z hz
  simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact (hf s).trans hs

omit [Fintype E] [DecidableEq E] in
theorem flagUp_sharedRunWith (net : NetAdversary (RoSpec hs C) C E) (program : C.Party → RecM (RoSpec hs C) C E TreeOutput)
    (tree : Tree) : FlagUp (sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net program tree) := by
  intro s w hflag z hz
  obtain ⟨r, -, v, -, -, hz1⟩ := sharedRunWith_support prims K circuits settings D net program tree s w z hz
  rw [hz1]
  simp [afterRun, hflag]

omit [Fintype E] [DecidableEq E] in
theorem flagUp_sharedRuns_real (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, FlagUp (sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real D net
      publicParam seeds dealt emu tree count)
  | 0 => flagUp_pure ()
  | count + 1 => by
    unfold sharedRuns
    refine flagUp_get_bind fun s => ?_
    split_ifs
    · rw [sharedRun_real]
      exact FlagUp.bind (flagUp_get_bind fun _ => flagUp_sharedRunWith prims K circuits settings D net _ tree)
        fun _ => flagUp_sharedRuns_real net publicParam seeds dealt emu tree count
    · exact flagUp_pure ()

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUpT_lift {α : Type} {x : SharedM C ProbComp (LogState hs C) σ α} (hx : FlagUp x) :
    FlagUpT (StateT.lift x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) := fun st => by
  simp only [StateT.run_lift]
  exact FlagUp.bind hx fun _ => flagUp_pure _

end FlagUp

/-! ## Facts on the free computations of the dealer -/

section Free

variable (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A run of a handler with a log whose calls add no cell keeps the log. -/
theorem withLog_keeps_log {κ : Type} {spec : OracleSpec κ} {W L : Type}
    (impl : QueryImpl spec (StateT W ProbComp)) (cells : κ → List L) {α : Type}
    (oa : OracleComp spec α) (h : AllQueriesSatisfy oa fun t => cells t = []) (w : W)
    (log : List L) : ∀ z ∈ support ((simulateQ (withLog impl cells) oa).run (w, log)), z.2.2 = log := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    intro z hz
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, withLog, StateT.run_bind, StateT.run_mk, bind_map_left,
      mem_support_bind_iff] at hz
    obtain ⟨y, -, hz⟩ := hz
    rw [h.1, List.append_nil] at hz
    exact ih y.1 (h.2 _) y.2 z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation on the free copy makes no counted call. -/
theorem free_noCount {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    AllQueriesSatisfy (free oa) fun t => countedCells t = [] := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e, allQueriesSatisfy_query_bind_iff]
    exact ⟨rfl, ih⟩

/-- A computation with calls of `H` off the setup cells gives its result again from each cache
that contains its next cache, and it keeps that cache. -/
theorem localRun_replay {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa) :
    ∀ s, ∀ z ∈ support ((simulateQ prims.localAnswer oa).run s), ∀ s', z.2 ≤ s' →
      (simulateQ prims.localAnswer oa).run s' = pure (z.1, s') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz s' _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
    subst hz
    rfl
  | query_bind t k ih =>
    rw [onlySign_iff, allQueriesSatisfy_query_bind_iff] at h
    obtain ⟨ht, hk⟩ := h
    intro s z hz s' hs'
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz ⊢
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | q
    · exact ht.elim
    · have hgrow := (localRun_support (k p.1) p.2 z hz).1
      have e : (prims.localAnswer (.inr q)).run s' = pure (p.1, s') :=
        replays_roAnswer prims q s p hp s' (hgrow.trans hs')
      rw [e, pure_bind]
      exact ih p.1 ((onlySign_iff prims _).2 (hk p.1)) p.2 z hz s' hs'

/-- A free computation with calls of `H` off the setup cells in `loggedWorld` is its run on the
hash cache, with the hidden cache and the log kept. -/
theorem loggedFree_support {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (w : LogState hs C) (z : γ × LogState hs C)
    (hz : z ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w)) :
    ∃ y ∈ support ((simulateQ prims.localAnswer oa).run w.1.1), z = (y.1, ((y.2, w.1.2), w.2)) := by
  have hlog := withLog_keeps_log (streamWorld prims D) countedCells (free oa) (free_noCount oa)
    w.1 w.2 z hz
  have hs := loggedWorld_support_stream prims D _ w z hz
  rw [freeRun_onlySign prims D oa h, support_map] at hs
  obtain ⟨y, hy, hyz⟩ := hs
  refine ⟨y, hy, ?_⟩
  obtain ⟨z₁, ⟨z₂, z₃⟩⟩ := z
  simp only [Prod.mk.injEq] at hyz hlog
  obtain ⟨rfl, rfl⟩ := hyz
  rw [← hlog]

/-- A free computation whose value is fixed by the hash cache gives that value. -/
theorem loggedFree_determined {γ : Type} (oa : OracleComp (LocalSpec hs C) γ)
    (h : OnlySign prims oa) (w : LogState hs C) (hw : NoMpc prims w.1.1) (a : γ)
    (hdet : ∀ hf, Good prims hf → Agrees hf w.1.1 →
      ∀ a' ∈ support (simulateQ (fixedLocal prims hf) oa), a' = a)
    (z : γ × LogState hs C)
    (hz : z ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w)) : z.1 = a := by
  obtain ⟨y, hy, rfl⟩ := loggedFree_support prims D oa h w z hz
  obtain ⟨hle, hmpc, hD⟩ := localRun_support oa w.1.1 y hy
  obtain ⟨hf, hg, ha⟩ := exists_good_agrees prims (hmpc hw)
  exact hdet hf hg (Agrees.mono hle ha) y.1 (hD hf hg ha)

/-- A free computation run again from a larger hash cache gives its first value and keeps the
world. -/
theorem loggedFree_replay {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (w : LogState hs C) (z : γ × LogState hs C)
    (hz : z ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w)) (w' : LogState hs C)
    (hle : z.2.1.1 ≤ w'.1.1) :
    ∀ z' ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w'), z' = (z.1, w') := by
  intro z' hz'
  obtain ⟨y, hy, rfl⟩ := loggedFree_support prims D oa h w z hz
  obtain ⟨y', hy', rfl⟩ := loggedFree_support prims D oa h w' z' hz'
  rw [localRun_replay prims oa h w.1.1 y hy w'.1.1 hle, support_pure,
    Set.mem_singleton_iff] at hy'
  subst hy'
  rfl

end Free

/-! ## The signing phase with the dealer calls as ghosts -/

section Ghost

variable (D : C.Coalition)

/-- The calls of the dealer for a request of bottom tree `b` with no cached tree, as `treeOracle`
of the dealer makes them. The result is dropped. -/
def ghostTree (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (LocalSpec hs C) Unit := do
  let some _ ← Tsig.bottomTree prims.hash.toHash publicParam seeds top b | pure ()
  let _ ← Tsig.F prims.hash.toHash seeds (.randomizer .top (topKey b))
  pure ()

/-- The signing oracles of the real game with the calls of the dealer as ghosts, before a request
of a bottom tree and before a round 2 that builds a bottom tree. -/
def ghostOracles (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) :
    QueryImpl (Tsig.OperatorSpec C) (SharedM C ProbComp (LogState hs C) net.State) :=
  fun request =>
  match request with
  | .tree b => do
      sharedLift (loggedWorld prims D) (ghostTree prims publicParam seeds top b)
      sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real
        D net publicParam seeds dealt (fun _ => none) (.tree b)
  | .round2 i J e message parts => do
      let s ← get
      if (s.operators i).keys.isSome ∧ (s.operators i).top.isSome ∧
          ((s.operators i).bottom (Tsig.treeOf e)).isSome ∧
          ¬ (i ∈ D.1 ∨ i ∉ J.1 ∨ s.log.bound e ≠ some message) then do
        let _ ← sharedLift (loggedWorld prims D)
          (Tsig.bottomTree prims.hash.toHash publicParam seeds top (Tsig.treeOf e))
      sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real
        D net publicParam seeds dealt (fun _ => none) (.round2 i J e message parts)
  | request => sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
      Mode.real D net publicParam seeds dealt (fun _ => none) request

/-- The oracles of the forger in the signing phase with ghosts, as `sharedSigning` with `own`. -/
def ghostImpl (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (SharedM C ProbComp (LogState hs C) A.net.State) := fun t =>
  match t with
  | .inl t => inWorld (loggedWorld prims D)
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t)))
  | .inr (.inl request) =>
      ghostOracles prims K circuits settings runLimit D A.net publicParam seeds dealt top request
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The signing phase of the real game with the calls of the dealer as ghosts. It makes the calls
of the top tree of the dealer first, and the dealer calls of a bottom tree before each request
that builds it. -/
def ghostSigning (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) :
    SharedM C ProbComp (LogState hs C) A.net.State Bool := do
  let s ← get
  match topHolder D s with
  | none => pure false
  | some out => do
    let _ ← sharedLift (loggedWorld prims D) (Tsig.topTree prims.hash.toHash publicParam seeds)
    let forgery ← simulateQ (ghostImpl prims K circuits settings runLimit D A publicParam seeds
      dealt out.top) (A.forge out)
    let s ← get
    sharedLift (loggedWorld prims D) (checkHeld prims.hash.toHash D s out.publicKey forgery)

/-- The forger of the signing phase of the dealer, as `sharedSigning` defines it. -/
def sigForger (σ : Type) :
    QueryImpl (LocalSpec hs C) (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ)) :=
  fun t => StateT.lift (inWorld (loggedWorld prims D)
    (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))

/-- The cell of the state of the adversary, as `sharedSigning` defines it. -/
def sigCell (σ : Type) :
    QueryImpl (StateSpec σ) (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ)) :=
  fun q =>
  match q with
  | .read => StateT.lift ((·.adversary) <$> (get : SharedM C ProbComp (LogState hs C) σ _))
  | .write state => StateT.lift (modify fun s : RealState C σ => { s with adversary := state })

/-- A handler of the game lifted to the signing state, which it keeps. -/
def liftImpl {κ : Type} {spec : OracleSpec κ} {σ : Type}
    (H : QueryImpl spec (SharedM C ProbComp (LogState hs C) σ)) :
    QueryImpl spec (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ)) :=
  fun t => StateT.lift (H t)

end Ghost

/-! ## Facts for the proof of `GhostCouple` -/

section CoupleFacts

variable (D : C.Coalition) {σ : Type}

omit [Fintype E] [DecidableEq E] in
/-- The invariant stays when the hash cache grows with no input of the table. -/
theorem refInv_mono {keys : C.Party → Option (Tsig.Keys C)} {s : RealState C σ}
    {w w' : LogState hs C} (h : RefInv prims keys D s w) (hle : w.1.1 ≤ w'.1.1)
    (hmpc : NoMpc prims w'.1.1) : RefInv prims keys D s w' :=
  ⟨h.1, hmpc, fun hf => ⟨(h.2.2 hf).1, fun i hi hh hg ha =>
    (h.2.2 hf).2 i hi hh hg (Agrees.mono hle ha)⟩⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_get_bind' {α : Type} {f : RealState C σ → SharedM C ProbComp (LogState hs C) σ α}
    (hf : ∀ s, s.flag = true → FlagUp (f s)) : FlagUp (get >>= f) := by
  intro s w hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s hs s w hs z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_set (x : RealState C σ) (hx : x.flag = true) :
    FlagUp (set x : SharedM C ProbComp (LogState hs C) σ PUnit) := by
  intro s w _ z hz
  simp only [StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hx

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_mapGet {β : Type} (f : RealState C σ → β) :
    FlagUp (f <$> (get : SharedM C ProbComp (LogState hs C) σ (RealState C σ))) := by
  intro s w hs z hz
  simp only [StateT.run_map, StateT.run_get, map_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact hs

omit [Fintype E] [DecidableEq E] in
theorem flagUp_ownOracles (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (q : Tsig.Request C) :
    FlagUp (sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
      Mode.real D net publicParam seeds dealt emu q) := by
  unfold sharedOwnOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact flagUp_pure _
  · refine FlagUp.bind (flagUp_sharedRuns_real prims K circuits settings runLimit D net
      publicParam seeds dealt emu _ 1) fun _ => flagUp_get_bind fun s => ?_
    split
    · exact FlagUp.bind (flagUp_lift _) fun _ => flagUp_pure _
    · exact flagUp_pure _
  all_goals
    exact FlagUp.bind (flagUp_modify _ fun _ => rfl) fun _ =>
      flagUp_get_bind' fun s hs => FlagUp.bind (flagUp_lift _) fun p => by
        rcases p with ⟨answer, log⟩
        exact FlagUp.bind (flagUp_set _ hs) fun _ => flagUp_pure _

omit [Fintype E] [DecidableEq E] in
/-- The oracles with ghosts keep the flag. -/
theorem flagUp_ghostImpl (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    FlagUp (ghostImpl prims K circuits settings runLimit D A publicParam seeds dealt top t) := by
  have own := flagUp_ownOracles prims K circuits settings runLimit D A.net publicParam seeds dealt
    (fun _ => none)
  rcases t with t | q | q
  · exact flagUp_lift _
  · change FlagUp (ghostOracles prims K circuits settings runLimit D A.net publicParam seeds dealt
      top q)
    unfold ghostOracles
    rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · exact own _
    · exact FlagUp.bind (flagUp_lift _) fun _ => own (.tree b)
    · exact own _
    · refine flagUp_get_bind fun s => ?_
      dsimp only
      split_ifs
      · exact FlagUp.bind (flagUp_lift _) fun _ => own (.round2 i J e message parts)
      · exact own (.round2 i J e message parts)
  · rcases q with _ | state
    · exact flagUp_mapGet _
    · exact flagUp_modify _ fun _ => rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onlySign_ghostTree (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))
    (hF : ∀ x, OnlySign prims (Tsig.F prims.hash.toHash seeds x)) :
    OnlySign prims (ghostTree prims publicParam seeds top b) := by
  unfold ghostTree
  refine onlySign_bind prims (onlySign_bottomTree prims publicParam seeds top b) fun o => ?_
  cases o with
  | none => exact onlySign_pure prims _
  | some _ => exact onlySign_bind prims (hF _) fun _ => onlySign_pure prims _

end CoupleFacts

/-! ## The handler relation of `GhostCouple` -/

/-- With `H` fixed to each good `h` that agrees with `cache`, the top tree of the dealer on the seeds
and the parameter of the game is `top`. -/
def TopIs (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (top : Tsig.TopTree)
    (cache : hs.QueryCache) : Prop :=
  ∀ h, Good prims h → Agrees h cache →
    (Tsig.topTree (tsigAt prims h) (gameParam D keys) (gameSeeds D keys)).run = top

/-- The relation of the two sides of `GhostCouple` between two calls. The worlds and the game
states are equal besides the left log, which gives the right signing state. The left state has
the invariant and no flag, `top` is the dealer top tree, each cached dealer tree is stable, and
each release is from an honest operator that holds the bottom tree of its leaf. -/
def GhostRel (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) {σ : Type}
    (top : Tsig.TopTree) (uT uF : TsigState C × RealState C σ × LogState hs C) : Prop :=
  uT.2.1 = { uF.2.1 with log := uT.2.1.log } ∧ uT.2.2 = uF.2.2 ∧
    uT.2.1.log.bound = uF.1.bound ∧ uT.2.1.log.released = uF.1.released ∧
    RefInv prims keys D uT.2.1 uT.2.2 ∧ uT.2.1.flag = false ∧
    TopIs prims keys D top uT.2.2.1.1 ∧
    (∀ b r, uF.1.trees b = some r → ∀ z ∈ support ((simulateQ (loggedWorld prims D)
      (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top
        b))).run uT.2.2), z = (r, uT.2.2)) ∧
    uF.1.corrupt = D.1 ∧
    ∀ r ∈ uT.2.1.log.released, r.2.2 ∉ D.1 ∧
      ((uT.2.1.operators r.2.2).bottom (Tsig.treeOf r.1)).isSome

/-- The oracles of the left side of `GhostCouple`. -/
abbrev ghostHandlers (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (top : Tsig.TopTree) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) A.net.State)) :=
  liftImpl (ghostImpl prims K circuits settings runLimit D A (gameParam D keys) (gameSeeds D keys)
    (fun i => (keys i).getD noKeys) top)

/-- The dealer of the right side of `GhostCouple` on the top tree `top`. -/
abbrev coupleDealer (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (top : Tsig.TopTree) : Dealt C (OracleComp (LocalSpec hs C)) :=
  dealtWith prims.hash.toHash (gameParam D keys) (gameSeeds D keys)
    (fun i => (keys i).getD noKeys) top

/-- The oracles of the right side of `GhostCouple`. -/
abbrev dealerHandlers (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (StateT (TsigState C) (SharedM C ProbComp (LogState hs C) A.net.State)) :=
  sigForger prims D A.net.State + (sharedDealerOracles prims K circuits settings runLimit
    (loggedWorld prims D) Prod.fst Mode.real D A.net (gameParam D keys) (gameSeeds D keys)
    (fun i => (keys i).getD noKeys) (fun _ => none) dealer + sigCell (C := C) (hs := hs) A.net.State)

/-- The step of `GhostCouple` for one call of the signing phase. From related states, the call with
ghosts and the call with the answers of the dealer on the top tree `top` give equal answers and
related states, or the left side has the flag. -/
def GhostStep (Th : HashInput → HashOutput) : Prop :=
  RefRunKeeps prims K circuits settings Th → 0 < settings.batchSize →
    CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
      (top : Tsig.TopTree)
      (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain),
      LeArrow (GhostRel prims keys D top)
        (runSig (ghostHandlers prims K circuits settings runLimit keys D A top t))
        (runSig (dealerHandlers prims K circuits settings runLimit keys D A
          (coupleDealer prims keys D top) t))
        fun oT oF => oT.2.2.1.flag = true ∨ (oT.1 = oF.1 ∧ GhostRel prims keys D top oT.2 oF.2)

/-- The win test of `GhostCouple`. From related states and one forgery, the win test of the real
game wins with no flag at most as often as the win test of the dealer. -/
def GhostWin : Prop :=
  ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (σ : Type) (top : Tsig.TopTree)
    (uT uF : TsigState C × RealState C σ × LogState hs C) (forgery : Tsig.Forgery),
    GhostRel prims keys D top uT uF →
    Pr{let z ← ((sharedLift (loggedWorld prims D) (checkHeld prims.hash.toHash D uT.2.1
        ⟨top.root, gameParam D keys⟩ forgery) : SharedM C ProbComp (LogState hs C) σ Bool).run
          uT.2.1).run uT.2.2}[z.1.1 = true ∧ z.1.2.flag = false] ≤
      Pr{let z ← ((sharedLift (loggedWorld prims D) (forgeryWins prims.hash.toHash
          (coupleDealer prims keys D top) uF.1 forgery) :
          SharedM C ProbComp (LogState hs C) σ Bool).run uF.2.1).run uF.2.2}[
          z.1.1 = true ∧ z.1.2.flag = false]

/-- The ghosts change no law. From each state, the signing phase of the real game and the same
phase with the calls of the dealer as ghosts give "win and no flag" with one probability. -/
def GhostErase : Prop :=
  ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) (w : LogState hs C),
    Pr{let z ← ((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        true Mode.real D A (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none)).run s).run w}[z.1.1 = true ∧ z.1.2.flag = false] =
      Pr{let z ← ((ghostSigning prims K circuits settings runLimit D A (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys)).run s).run w}[
        z.1.1 = true ∧ z.1.2.flag = false]

/-- The coupling of the signing phase with ghosts and the signing phase with the answers of the
dealer. Both make the same calls of the world. From a state with the invariant, with no flag each
answer of the dealer is the answer of the operators. -/
def GhostCouple (Th : HashInput → HashOutput) : Prop :=
  RefRunKeeps prims K circuits settings Th → 0 < settings.batchSize →
    CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
      (s : RealState C A.net.State) (w : LogState hs C), RefInv prims keys D s w →
      s.log = ⟨fun _ => none, []⟩ →
      Pr{let z ← ((ghostSigning prims K circuits settings runLimit D A (gameParam D keys)
          (gameSeeds D keys) (fun i => (keys i).getD noKeys)).run s).run w}[
          z.1.1 = true ∧ z.1.2.flag = false] ≤
        Pr{let z ← ((sharedSigning prims K circuits settings runLimit (loggedWorld prims D)
          Prod.fst false Mode.real D A (gameParam D keys) (gameSeeds D keys)
          (fun i => (keys i).getD noKeys) (fun _ => none)).run s).run w}[
          z.1.1 = true ∧ z.1.2.flag = false]

/-! ## The two signing phases with a held top tree -/

section Unfold

variable {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runSig_lift {α : Type} (x : SharedM C ProbComp (LogState hs C) σ α)
    (u : TsigState C × RealState C σ × LogState hs C) :
    runSig (StateT.lift x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) u =
      (fun z => (z.1.1, (u.1, z.1.2, z.2))) <$> (x.run u.2.1).run u.2.2 := by
  simp [runSig, StateT.run_lift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A lifted handler runs as the handler of the game, with the signing state kept. -/
theorem runSig_simulateQ_liftImpl {κ : Type} {spec : OracleSpec κ}
    (H : QueryImpl spec (SharedM C ProbComp (LogState hs C) σ)) {α : Type}
    (oa : OracleComp spec α) (u : TsigState C × RealState C σ × LogState hs C) :
    runSig (simulateQ (liftImpl H) oa) u =
      (fun z => (z.1.1, (u.1, z.1.2, z.2))) <$> ((simulateQ H oa).run u.2.1).run u.2.2 := by
  induction oa using OracleComp.inductionOn generalizing u with
  | pure a => simp [runSig_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, runSig_bind, StateT.run_bind, map_bind, liftImpl, runSig_lift, bind_map_left, ih]

omit [Fintype E] [DecidableEq E] in
/-- The signing phase with the answers of the dealer when a top tree is held. -/
theorem dealerSigning_run_some (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (s : RealState C A.net.State) (w : LogState hs C)
    (out : Tsig.PublicOutput) (htop : topHolder D s = some out) :
    ((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false
        Mode.real D A (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none)).run s).run w =
      ((sharedLift (loggedWorld prims D) (Tsig.topTree prims.hash.toHash (gameParam D keys)
          (gameSeeds D keys)) : SharedM C ProbComp (LogState hs C) A.net.State _).run s).run w >>=
        fun p =>
        (((simulateQ (dealerHandlers prims K circuits settings runLimit keys D A
            (coupleDealer prims keys D p.1.1))
          (A.forge ⟨⟨p.1.1.root, gameParam D keys⟩, p.1.1⟩)).run (tsigStart D.1) >>= fun q =>
            sharedLift (loggedWorld prims D) (forgeryWins prims.hash.toHash
              (coupleDealer prims keys D p.1.1) q.2 q.1)).run p.1.2).run p.2 := by
  unfold sharedSigning sharedDealer
  simp only [StateT.run_bind, StateT.run_get, pure_bind, htop, Bool.false_eq_true, ↓reduceIte,
    bind_assoc]
  refine bind_congr fun p => ?_
  congr 4
  congr 1
  funext t
  rcases t with t | q | q
  · rfl
  · rfl
  · cases q <;> rfl

omit [Fintype E] [DecidableEq E] in
/-- The signing phase with ghosts when a top tree is held. -/
theorem ghostSigning_run_some (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (s : RealState C A.net.State) (w : LogState hs C)
    (out : Tsig.PublicOutput) (htop : topHolder D s = some out) :
    ((ghostSigning prims K circuits settings runLimit D A (gameParam D keys) (gameSeeds D keys)
        (fun i => (keys i).getD noKeys)).run s).run w =
      ((sharedLift (loggedWorld prims D) (Tsig.topTree prims.hash.toHash (gameParam D keys)
          (gameSeeds D keys)) : SharedM C ProbComp (LogState hs C) A.net.State _).run s).run w >>=
        fun p =>
        ((simulateQ (ghostImpl prims K circuits settings runLimit D A (gameParam D keys)
            (gameSeeds D keys) (fun i => (keys i).getD noKeys) out.top) (A.forge out) >>=
          fun forgery => get >>= fun s => sharedLift (loggedWorld prims D)
            (checkHeld prims.hash.toHash D s out.publicKey forgery)).run p.1.2).run p.2 := by
  unfold ghostSigning
  simp only [StateT.run_bind, StateT.run_get, pure_bind, htop]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem topHolder_some {D : C.Coalition} {s : RealState C σ} {out : Tsig.PublicOutput}
    (h : topHolder D s = some out) :
    ∃ i keysT held, i ∉ D.1 ∧ (s.operators i).keys = some keysT ∧
      (s.operators i).top = some held ∧ s.topOutput i = some out.top ∧
      out.publicKey = ⟨held.root, keysT.publicParam⟩ := by
  unfold topHolder at h
  split at h
  · rename_i i hi
    have hi' := List.find?_some hi
    simp only [decide_eq_true_eq] at hi'
    split at h
    · rename_i k t o hk ht ho
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨i, k, t, hi'.1, hk, ht, ho, rfl⟩
    · simp at h
  · simp at h

theorem sharedLift_run_support {γ : Type} (D : C.Coalition) (oa : OracleComp (LocalSpec hs C) γ)
    (s : RealState C σ) (w : LogState hs C) (p : (γ × RealState C σ) × LogState hs C)
    (hp : p ∈ support (((sharedLift (loggedWorld prims D) oa :
      SharedM C ProbComp (LogState hs C) σ γ).run s).run w)) :
    p.1.2 = s ∧ (p.1.1, p.2) ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w) := by
  simp only [sharedLift, inWorld, StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  exact ⟨rfl, hy⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runSig_support {α : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α)
    (u : TsigState C × RealState C σ × LogState hs C)
    (o : α × (TsigState C × RealState C σ × LogState hs C)) (ho : o ∈ support (runSig x u)) :
    ∃ z ∈ support (((x.run u.1).run u.2.1).run u.2.2), o = (z.1.1.1, (z.1.1.2, z.1.2, z.2)) := by
  unfold runSig at ho
  rw [support_map] at ho
  obtain ⟨z, hz, rfl⟩ := ho
  exact ⟨z, hz, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem run_bind_runSig {α β : Type}
    (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α)
    (f : α × TsigState C → SharedM C ProbComp (LogState hs C) σ β) (st : TsigState C)
    (s : RealState C σ) (w : LogState hs C) :
    ((x.run st >>= f).run s).run w =
      runSig x (st, s, w) >>= fun o => ((f (o.1, o.2.1)).run o.2.2.1).run o.2.2.2 := by
  simp [runSig, StateT.run_bind, bind_map_left]

end Unfold

omit [Fintype E] [DecidableEq E] in
/-- `RefSigning` from the erasure of the ghosts and the coupling. -/
theorem refSigning_of_ghosts (Th : HashInput → HashOutput)
    (keeps : RefRunKeeps prims K circuits settings Th)
    (erase : GhostErase prims K circuits settings runLimit)
    (couple : GhostCouple prims K circuits settings runLimit Th) :
    RefSigning prims K circuits settings runLimit Th := by
  intro batch compute lanes keys D A s w hinv hlog
  rw [erase keys D A s w]
  exact couple keeps batch compute lanes keys D A s w hinv hlog

omit [Fintype E] [DecidableEq E] in
/-- `SharedRefDealer` from the outputs of one run, the erasure of the ghosts and the coupling. -/
theorem sharedRefDealer_of_ghosts (Th : HashInput → HashOutput)
    (clean : PassCleanOutput prims K circuits settings Th)
    (erase : GhostErase prims K circuits settings runLimit)
    (couple : GhostCouple prims K circuits settings runLimit Th) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_clean prims K circuits settings runLimit Th clean
    (refSigning_of_ghosts prims K circuits settings runLimit Th
      (refRunKeeps_of_clean prims K circuits settings Th clean) erase couple)

end ThresholdLeanXmssSecurity.DkgSecurityProof
