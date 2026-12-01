module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Budgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Route
public import ThresholdLeanXmssDkg.Proofs.Correctness.RunsUnion

/-!
# The readiness hop at the test `RunReadyL`

Part 1 walks the game for the provenance of the hidden keys (`ProvInv`) and proves
`ProvenanceAtUnready` from the four preservation statements.
Part 2 gives `ReadyHopL` from the budget parts at the test `RunReadyL` (`InvL`).
Part 3 couples the game at `RunReadyL` with the game at `RunReady` (`Coupled`, `Sim`), so the
budget parts at the old test give those at the new test.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open Ready (Keeps keeps_pure keeps_bind keeps_get_bind keeps_get keeps_modify keeps_lift
  keeps_simulateQ)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## Part 1. The provenance through the game -/

/-- The saved snapshot of the first bad record has the provenance. -/
def SnapProvenance (D : C.Coalition) {σ : Type} (s : FirstState hs C σ) : Prop :=
  ∀ stage w, s.first = some (stage, w) → HiddenProvenance prims D w

/-- The invariant of the provenance walk.
The present world and the saved snapshot have the provenance. -/
def ProvInv (D : C.Coalition) {σ : Type} (s : FirstState hs C σ) (world : StreamState hs C) :
    Prop :=
  HiddenProvenance prims D world ∧ SnapProvenance prims D s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_provInv {D : C.Coalition} {σ α : Type} {m : FirstM hs C σ α}
    (hsnap : Keeps (fun s (_ : StreamState hs C) => SnapProvenance prims D s) m)
    (hworld : ∀ s w, HiddenProvenance prims D w →
      ∀ z ∈ support ((m.run s).run w), HiddenProvenance prims D z.2) :
    Keeps (ProvInv prims D) m :=
  fun s w hs z hz => ⟨hworld s w hs.1 z hz, hsnap s w hs.2 z hz⟩

theorem inStream_provInv (D : C.Coalition) {σ β : Type}
    {oa : OracleComp (WorldSpec (RoSpec hs C)) β} (h : KeepsProvenance prims D oa) :
    Keeps (ProvInv prims D) (inStream (σ := σ) prims D oa) := by
  refine keeps_provInv prims (keeps_lift (fun _ _ _ h _ => h) (Ready.simulateQ_le prims D oa))
    fun s w hw z hz => ?_
  simp only [inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact h w hw y hy

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A world with the provenance keeps it when its hash cache grows and its hidden cache stays. -/
theorem hiddenProvenance_of_le {D : C.Coalition} {w w' : StreamState hs C}
    (hw : HiddenProvenance prims D w) (h₁ : w.1 ≤ w'.1) (h₂ : w'.2 = w.2) :
    HiddenProvenance prims D w' := by
  intro name key ρ idx position hname hcell
  rw [h₂] at hcell
  obtain ⟨kind, parts, h⟩ := hw name key ρ idx position hname hcell
  exact ⟨kind, parts, seedAt_mono prims h₁ h⟩

/-- A call of `streamWorld` other than a free `PRG` call keeps the provenance.
Only a free `PRG` call under a hidden name writes the hidden cache. -/
theorem streamWorld_keepsProvenance (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ∀ x, t ≠ .inr (.inr (.inr x))) :
    ∀ w, HiddenProvenance prims D w → ∀ z ∈ support ((streamWorld prims D t).run w),
      HiddenProvenance prims D z.2 := by
  intro w hw z hz
  refine hiddenProvenance_of_le prims hw (Ready.streamWorld_le prims D t w z hz).1 ?_
  rcases t with ((u | y) | (u | q | x))
  · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
    rfl
  · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
    rfl
  · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
    rfl
  · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
    rfl
  · exact absurd rfl (ht x)

/-- A computation of the world with no call of `p` keeps the provenance, when each free `PRG` call
is a call of `p`. -/
theorem keepsProvenance_of_noCall (D : C.Coalition) (p : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (hp : ∀ x, p (.inr (.inr (.inr x)))) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    IsQueryBoundP oa p 0 → KeepsProvenance prims D oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ w hw z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hw
  | query_bind t f ih =>
    intro h w hw z hz
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hpt : ¬ p t := h.1.resolve_right (lt_irrefl 0)
    have hcont : IsQueryBoundP (f y.1) p 0 := by simpa only [hpt, ite_false] using h.2 y.1
    exact ih y.1 hcont y.2
      (streamWorld_keepsProvenance prims D t (fun x hx => hpt (hx ▸ hp x)) w hw y hy) z hz

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- `ProvenanceSeedGen`. The seed generation makes no honest call of the class `stream`. -/
theorem provenanceSeedGen : ProvenanceSeedGen prims (E := E) := fun D A =>
  keepsProvenance_of_noCall prims D (HonestIn prims .stream) (fun _ => rfl) _
    ((GameCount.bound_iff _ _ _).1 (DigestBudgets.seedHonest prims (c := .stream) (by decide) D
      A.net))

/-- `ProvenanceCounted`. A counted call goes to the hash cache. -/
theorem provenanceCounted : ProvenanceCounted prims := fun D _ oa =>
  keepsProvenance_of_noCall prims D (HonestIn prims .stream) (fun _ => rfl) _
    (DigestBudgets.honestIn_adversary prims .stream oa)

/-- `ProvenanceSigning`. The answers and `F` make no call of the class `stream`. -/
theorem provenanceSigning : ProvenanceSigning prims := by
  intro D σ operators operator log request fs x world hw
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [firstLift, inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact keepsProvenance_of_noCall prims D (FirstCounts.Adds prims .stream) (fun _ => rfl) _
      (DigestBudgets.signQuiet prims (c := .stream) (by decide) D operator log request) world hw
      y hy
  · simp only [firstValue, firstLift, inStream, StateT.run_lift, StateT.run_bind,
      mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact keepsProvenance_of_noCall prims D (FirstCounts.Adds prims .stream) (fun _ => rfl) _
      (FirstCounts.free_noAdds prims (c := .stream) (by decide)
        (FirstCounts.onlySign_F prims _ x)) world hw y hy

/-- Each run of the run `run` keeps the provenance of the hidden keys.
`ProvenanceTreeRun` states it for `streamTreeRun`. -/
def ProvenanceRun (D : C.Coalition) {σ : Type} (run : RunOf hs C σ) : Prop :=
  ∀ (tree : Tree) (s : RealState C σ) (world : StreamState hs C), HiddenProvenance prims D world →
    ∀ r ∈ support ((run tree s).run world), HiddenProvenance prims D r.2

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A vote on honest votes keeps the provenance.
Its honest calls are not in the class `stream`, and the adversary makes counted calls. -/
theorem voteRound_keepsProvenance (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed))
    (hinput : ∀ j hashed, input j = some hashed → FirstCounts.IsVote prims hashed) :
    KeepsProvenance prims D (voteRound worldRoles D net state input) :=
  keepsProvenance_of_noCall prims D (HonestIn prims .stream) (fun _ => rfl) _
    (FirstCounts.voteRound_honestIn prims .stream (by decide) D net state input hinput)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem firstTreeRunOf_provInv (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (treeRun : ProvenanceRun prims D run)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    Keeps (ProvInv prims D) (firstTreeRunOf prims D net run ready tree) := by
  intro s world hs z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
    bind_assoc, StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have hafter : HiddenProvenance prims D x.2 := treeRun tree s.real world hs.1 x hx
  refine ⟨voteRound_keepsProvenance prims D net _ _ (fun j hashed hq => by
    obtain ⟨output, -, h⟩ := Option.bind_eq_some_iff.1 hq
    exact FirstCounts.isVote_treeVote prims tree output hashed h) x.2 hafter y hy,
    fun stage w hw => ?_⟩
  change ((s.first <|> if ready s.real world then none
    else some (.unready tree (s.real.runs tree), world)) <|>
      if x.1.2 then some (.run tree (s.real.runs tree), x.2) else none) = some (stage, w) at hw
  cases hfirst : s.first with
  | some v =>
    rw [hfirst, Ready.some_orElse, Ready.some_orElse] at hw
    exact hs.2 stage w (hfirst.trans hw)
  | none =>
    rw [hfirst, Ready.none_orElse] at hw
    by_cases hready : ready s.real world
    · rw [ite_eq_left hready, Ready.none_orElse] at hw
      split_ifs at hw
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      exact hafter
    · rw [ite_eq_right hready, Ready.some_orElse] at hw
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      exact hs.1

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem firstTreeRunsOf_provInv (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (treeRun : ProvenanceRun prims D run)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    ∀ count, Keeps (ProvInv prims D) (firstTreeRunsOf prims runLimit D net run ready tree count)
  | 0 => keeps_pure _
  | count + 1 => by
    unfold firstTreeRunsOf
    refine keeps_get_bind fun s => ?_
    split_ifs
    · exact keeps_bind (firstTreeRunOf_provInv prims D net run treeRun ready tree) fun _ =>
        firstTreeRunsOf_provInv D net run treeRun ready tree count
    · exact keeps_pure _

theorem firstValue_provInv (signing : ProvenanceSigning prims) (D : C.Coalition) {σ : Type}
    (operators : C.Party → OperatorState C) (x : Tsig.Point) :
    Keeps (ProvInv prims D) (firstValue (σ := σ) prims D operators x) :=
  keeps_provInv prims (keeps_lift (fun _ _ _ h _ => h) (Ready.simulateQ_le prims D _))
    fun s w hw z hz =>
      (signing D operators (operators ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩)
        ⟨fun _ => none, []⟩ (.corrupt ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩)
        s x w hw).2 z hz

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem firstTreeRequestOf_provInv (signing : ProvenanceSigning prims) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (run : RunOf hs C net.State)
    (treeRun : ProvenanceRun prims D run)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Keeps (ProvInv prims D) (firstTreeRequestOf prims runLimit D net run ready b) := by
  unfold firstTreeRequestOf
  refine keeps_bind (firstTreeRunsOf_provInv prims runLimit D net run treeRun ready _ 1)
    fun _ => keeps_get_bind fun s => ?_
  split
  · exact keeps_bind (firstValue_provInv prims signing D _ _) fun _ => keeps_pure _
  · exact keeps_pure _

theorem firstSignRequest_provInv (signing : ProvenanceSigning prims) (D : C.Coalition) {σ : Type}
    (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Keeps (ProvInv prims D) (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro s world hs z hz
  simp only [firstSignRequest, firstLift, inStream, StateT.run_bind, StateT.run_modify,
    StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨?_, fun stage w hw => hs.2 stage w hw⟩
  have h := (signing D s.real.operators (s.real.operators i) s.real.log request
    { s with real := { s.real with
        closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } }
    (.randomizer .top (topKey ⟨0, Nat.two_pow_pos _⟩))
    world hs.1).1
  simp only [firstLift, inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  exact h _ ⟨y, hy, rfl⟩

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem firstOraclesOf_provInv (signing : ProvenanceSigning prims) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (run : RunOf hs C net.State)
    (treeRun : ProvenanceRun prims D run)
    (ready : RealState C net.State → StreamState hs C → Prop) (request : Tsig.Request C) :
    Keeps (ProvInv prims D) (firstOraclesOf prims runLimit D net run ready request) := by
  rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
  · exact keeps_pure _
  · exact firstTreeRequestOf_provInv prims runLimit signing D net run treeRun ready b
  · exact firstSignRequest_provInv prims signing D i leafIndex _
  · exact firstSignRequest_provInv prims signing D i leafIndex _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem firstSigningOf_provInv (counted : ProvenanceCounted prims)
    (signing : ProvenanceSigning prims) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State) (treeRun : ProvenanceRun prims D run)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    Keeps (ProvInv prims D) (firstSigningOf prims runLimit D A run ready) := by
  unfold firstSigningOf
  refine keeps_get_bind fun s => ?_
  split
  · exact keeps_pure _
  · refine keeps_bind (keeps_simulateQ _ (fun t => ?_) _) fun _ => keeps_pure _
    rcases t with t | request | _ | state
    · exact inStream_provInv prims D (counted D _)
    · exact firstOraclesOf_provInv prims runLimit signing D A.net run treeRun ready request
    · change Keeps _ ((fun s : FirstState hs C A.net.State => s.real.adversary) <$> get)
      rw [map_eq_bind_pure_comp]
      exact keeps_bind keeps_get fun _ => keeps_pure _
    · exact keeps_modify _ fun s w hs => hs

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The walk of the game for each run that keeps the provenance.
Each final state of `firstRunOf`, for each test, has the provenance in its final world and in its
saved snapshot. -/
theorem firstRunOf_provInv (seedGen : ProvenanceSeedGen prims (E := E))
    (counted : ProvenanceCounted prims) (signing : ProvenanceSigning prims) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (run : RunOf hs C A.net.State)
    (treeRun : ProvenanceRun prims D run)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (firstRunOf prims runLimit D A run ready), ProvInv prims D r.1 r.2 := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, mem_support_bind_iff, pure_bind,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨y, hy, t, ht, x, hx, rfl⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  have hworld : HiddenProvenance prims D world :=
    seedGen D A (∅, ∅) (provenance_empty prims D) _ hy
  have hstart : ProvInv prims D (⟨seedState D t.1.1 keys t.1.2,
      if (seedState D t.1.1 keys t.1.2).flag then some (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    refine ⟨voteRound_keepsProvenance prims D A.net state _ (fun j hashed hq => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact FirstCounts.isVote_voteSeed prims _) world hworld t ht,
      fun stage w hw => ?_⟩
    split_ifs at hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact hworld
  exact keeps_bind (firstTreeRunsOf_provInv prims runLimit D A.net run treeRun ready .top runLimit)
    (fun _ => firstSigningOf_provInv prims runLimit counted signing D A run treeRun ready)
    _ t.2 hstart x (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact hx)

omit [Fintype E] [DecidableEq E] in
/-- The walk of the game.
Each final state of `firstRunWith`, for each test, has the provenance in its final world and in
its saved snapshot. -/
theorem firstRunWith_provInv (seedGen : ProvenanceSeedGen prims (E := E))
    (treeRun : ProvenanceTreeRun prims K circuits settings) (counted : ProvenanceCounted prims)
    (signing : ProvenanceSigning prims) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A ready),
      ProvInv prims D r.1 r.2 :=
  firstRunOf_provInv prims runLimit seedGen counted signing D A _ (treeRun D A.net) ready

omit [Fintype E] [DecidableEq E] in
/-- `ProvenanceAtUnready` from the four preservation statements. -/
theorem provenanceAtUnready_of_keeps (seedGen : ProvenanceSeedGen prims (E := E))
    (treeRun : ProvenanceTreeRun prims K circuits settings) (counted : ProvenanceCounted prims)
    (signing : ProvenanceSigning prims) :
    ProvenanceAtUnready prims K circuits settings runLimit := by
  intro D A q _ r hr tree index w hw _
  exact (firstRunWith_provInv prims K circuits settings runLimit seedGen treeRun counted signing D
    A.liftStreams _ r hr).2 _ w hw

/-! ## Part 2. The readiness hop at the test `RunReadyL` -/

/-- A budget part `part D q w` at each start that `firstRunWith` at the test `RunReadyL` records as
not ready, with no global event. -/
def AtUnreadyL (part : C.Coalition → ℕ → StreamState hs C → Prop) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReadyL prims (startBudget circuits settings runLimit C q) D)),
      ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
        part D q w

/-- `Ready.SplitAtUnready` at the test `RunReadyL`. -/
def SplitAtUnreadyL : Prop :=
  AtUnreadyL prims K circuits settings runLimit fun _ q w =>
    SplitCacheBound (splitRegionCache prims SplitHashDomain w.1)
      (startBudget circuits settings runLimit C q).split

/-- `Ready.SoundAtUnready` at the test `RunReadyL`. -/
def SoundAtUnreadyL : Prop :=
  AtUnreadyL prims K circuits settings runLimit fun _ q w =>
    ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 w.1 seen keys ∧
      seen.card ≤ (startBudget circuits settings runLimit C q).coins ∧
      keys.card ≤ (startBudget circuits settings runLimit C q).keys

/-- `Ready.SaltsAtUnready` at the test `RunReadyL`. -/
def SaltsAtUnreadyL : Prop :=
  AtUnreadyL prims K circuits settings runLimit fun _ q w =>
    ∃ salts : Finset (List Bit), DigestSaltsCovered prims w.1 salts ∧
      salts.card ≤ (startBudget circuits settings runLimit C q).salts

/-- `Ready.HiddenAtUnready` at the test `RunReadyL`. -/
def HiddenAtUnreadyL : Prop :=
  AtUnreadyL prims K circuits settings runLimit fun _ q w =>
    HiddenKeyBound w.2 (startBudget circuits settings runLimit C q).hiddenKeys

/-- Each recorded start that is not ready fails a budget part or the provenance, and its world is
below `world`. -/
def UnreadyFailsL (budget : StartBudget) (D : C.Coalition)
    (first : Option (Stage × StreamState hs C)) (world : StreamState hs C) : Prop :=
  ∀ tree index w, first = some (.unready tree index, w) →
    ¬ (Ready.BudgetPart prims budget w ∧ HiddenProvenance prims D w) ∧ w ≤ world

/-- `Ready.Inv` at the test `RunReadyL`. -/
def InvL (budget : StartBudget) (D : C.Coalition) {σ : Type} (s : FirstState hs C σ)
    (world : StreamState hs C) : Prop :=
  (s.first = none → Ready.Live prims D s.real world) ∧ UnreadyFailsL prims budget D s.first world

theorem invL_grow (budget : StartBudget) (D : C.Coalition) {σ : Type} (s : FirstState hs C σ)
    (w w' : StreamState hs C) (h : InvL prims budget D s w) (hle : w ≤ w') :
    InvL prims budget D s w' := by
  refine ⟨fun hn => ?_, fun tree index w₁ hw => ?_⟩
  · obtain ⟨hseeds, htop⟩ := h.1 hn
    refine ⟨hseeds, fun i hi held hheld => ?_⟩
    obtain ⟨w₀, z, hz, hz1, hz2⟩ := htop i hi held hheld
    exact ⟨w₀, z, hz, hz1, le_trans hz2 hle⟩
  · obtain ⟨hfail, hw₁⟩ := h.2 tree index w₁ hw
    exact ⟨hfail, le_trans hw₁ hle⟩

omit [Fintype E] [DecidableEq E] in
/-- `Ready.firstTreeRun_keeps` at the test `RunReadyL`. -/
theorem firstTreeRunWith_keepsL (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    Keeps (InvL prims budget D) (firstTreeRunWith prims K circuits settings D net
      (RunReadyL prims budget D) tree) := by
  intro s world hs z hz
  unfold firstTreeRunWith at hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
    bind_assoc, StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨hlive, hunready⟩ := hs
  have hvote : x.2 ≤ y.2 := Ready.simulateQ_le prims D _ x.2 y hy
  have hgrow : world ≤ y.2 :=
    le_trans (Ready.streamTreeRun_le prims K circuits settings D net tree s.real world x hx) hvote
  have hkeys : (fun j => ((s.real.operators j).keep (committed y.1.2 x.1.1.2 j) tree).keys) =
      fun j => (s.real.operators j).keys :=
    funext fun j => Ready.keep_keys _ _ _
  refine ⟨fun hn => ?_, fun tree' index w hw => ?_⟩
  · obtain ⟨hn₁, hn₂⟩ := Ready.orElse_eq_none hn
    obtain ⟨hfirst, -⟩ := Ready.orElse_eq_none hn₁
    have hbad : x.1.2 = false := by
      by_contra hb
      simp [hb] at hn₂
    obtain ⟨hseeds, htop⟩ := hlive hfirst
    refine ⟨?_, fun i hi held hheld => ?_⟩
    · change seedsDiffer D (fun j => ((s.real.operators j).keep
        (committed y.1.2 x.1.1.2 j) tree).keys) = false
      rw [hkeys]
      exact hseeds
    · change ((s.real.operators i).keep (committed y.1.2 x.1.1.2 i) tree).top = some held at hheld
      change ∃ w z, z ∈ support (Ready.freeRun prims D (Ready.refTop prims D
          fun j => ((s.real.operators j).keep (committed y.1.2 x.1.1.2 j) tree).keys) w) ∧
          held = ⟨z.1.2, z.1.1.root⟩ ∧ z.2 ≤ y.2
      rw [hkeys]
      have old : (s.real.operators i).top = some held →
          ∃ w z, z ∈ support (Ready.freeRun prims D
            (Ready.refTop prims D fun j => (s.real.operators j).keys) w) ∧
            held = ⟨z.1.2, z.1.1.root⟩ ∧ z.2 ≤ y.2 := fun h => by
        obtain ⟨w₀, z₀, hz₀, hz₀1, hz₀2⟩ := htop i hi held h
        exact ⟨w₀, z₀, hz₀, hz₀1, le_trans hz₀2 hgrow⟩
      cases tree with
      | bottom b => exact old hheld
      | top =>
        cases hold : (s.real.operators i).top with
        | some t =>
          simp only [OperatorState.keep, hold, Ready.some_orElse] at hheld
          exact old (hold.trans hheld)
        | none =>
          simp only [OperatorState.keep, hold, Ready.none_orElse] at hheld
          obtain ⟨w₀, z₀, hz₀, hz₀2, hz₀3⟩ := Ready.streamTreeRun_top prims K circuits settings D
            net s.real world x hx
          rcases hout : committed y.1.2 x.1.1.2 i with _ | (⟨t, leaves⟩ | b)
          · simp [hout] at hheld
          · simp only [hout, Option.some.injEq] at hheld
            have hx' : x.1.1.2 i = some (.top t leaves) := Vote.committed_eq_some hout
            have heq := hz₀3 hbad i hi (by rw [hx']; rfl)
            rw [hx', Option.some.injEq, TreeOutput.top.injEq] at heq
            refine ⟨w₀, z₀, hz₀, ?_, le_trans (le_of_eq hz₀2) hvote⟩
            rw [← hheld, heq.1, heq.2]
          · simp [hout] at hheld
  · cases hfirst : s.first with
    | some v =>
      simp only [hfirst, Ready.some_orElse] at hw
      obtain ⟨hfail, hw'⟩ := hunready tree' index w (hfirst.trans hw)
      exact ⟨hfail, le_trans hw' hgrow⟩
    | none =>
      simp only [hfirst, Ready.none_orElse] at hw
      by_cases hready : RunReadyL prims budget D s.real world
      · simp only [hready, ite_true, Ready.none_orElse] at hw
        split_ifs at hw
        simp at hw
      · simp only [hready, ite_false, Ready.some_orElse] at hw
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
        exact ⟨fun hb => hready ⟨Ready.runReady_of_live prims budget D s.real world
          (hlive hfirst) hb.1, hb.2⟩, hgrow⟩

omit [Fintype E] [DecidableEq E] in
theorem firstTreeRunsWith_keepsL (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ∀ count, Keeps (InvL prims budget D)
      (firstTreeRunsWith prims K circuits settings runLimit D net (RunReadyL prims budget D) tree
        count)
  | 0 => keeps_pure _
  | count + 1 => by
    unfold firstTreeRunsWith firstTreeRunsOf
    refine keeps_get_bind fun s => ?_
    split_ifs
    · exact keeps_bind (firstTreeRunWith_keepsL prims K circuits settings budget D net tree)
        fun _ => firstTreeRunsWith_keepsL budget D net tree count
    · exact keeps_pure _

omit [Fintype E] [DecidableEq E] in
theorem firstTreeRequestWith_keepsL (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Keeps (InvL prims budget D)
      (firstTreeRequestWith prims K circuits settings runLimit D net (RunReadyL prims budget D) b) := by
  unfold firstTreeRequestWith firstTreeRequestOf
  refine keeps_bind (firstTreeRunsWith_keepsL prims K circuits settings runLimit budget D net _ 1)
    fun _ => keeps_get_bind fun s => ?_
  split
  · exact keeps_bind (keeps_lift (invL_grow prims budget D) (Ready.simulateQ_le prims D _))
      fun _ => keeps_pure _
  · exact keeps_pure _

theorem firstSignRequest_keepsL (budget : StartBudget) (D : C.Coalition) {σ : Type} (i : C.Party)
    (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Keeps (InvL prims budget D) (firstSignRequest (σ := σ) prims D i leafIndex request) :=
  Ready.firstSignRequest_keepsG prims D _ (invL_grow prims budget D)
    (fun s s' w hf ho h => by
      unfold InvL Ready.Live Ready.TopCached at *
      rw [hf, ho]
      exact h)
    i leafIndex request

omit [Fintype E] [DecidableEq E] in
theorem firstSigningWith_keepsL (budget : StartBudget) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    Keeps (InvL prims budget D) (firstSigningWith prims K circuits settings runLimit D A
        (RunReadyL prims budget D)) := by
  unfold firstSigningWith firstSigningOf
  refine keeps_get_bind fun s => ?_
  split
  · exact keeps_pure _
  · refine keeps_bind (keeps_simulateQ _ (fun t => ?_) _) fun _ => keeps_pure _
    rcases t with t | request | _ | state
    · exact keeps_lift (invL_grow prims budget D) (Ready.simulateQ_le prims D _)
    · rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
      · exact keeps_pure _
      · exact firstTreeRequestWith_keepsL prims K circuits settings runLimit budget D A.net b
      · exact firstSignRequest_keepsL prims budget D i leafIndex _
      · exact firstSignRequest_keepsL prims budget D i leafIndex _
    · change Keeps _ ((fun s : FirstState hs C A.net.State => s.real.adversary) <$> get)
      rw [map_eq_bind_pure_comp]
      exact keeps_bind keeps_get fun _ => keeps_pure _
    · exact keeps_modify _ fun s w hs => hs

omit [Fintype E] [DecidableEq E] in
/-- `Ready.firstRun_unreadyFails` at the test `RunReadyL`. -/
theorem firstRunWith_unreadyFailsL (budget : StartBudget) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A (RunReadyL prims budget D)),
      UnreadyFailsL prims budget D r.1.first r.2 := by
  intro r hr
  unfold firstRunWith firstRunOf at hr
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, mem_support_bind_iff, pure_bind,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨y, -, t, -, x, hx, rfl⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  have hstart : InvL prims budget D (⟨seedState D t.1.1 keys t.1.2,
      if (seedState D t.1.1 keys t.1.2).flag then some (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    refine ⟨fun hn => ⟨?_, fun i _ held hheld => ?_⟩, fun tree index w hw => ?_⟩
    · have hflag : (seedState D t.1.1 keys t.1.2).flag = false := by
        by_contra hflag
        simp [hflag] at hn
      cases hok : t.1.2
      · simp [seedState, committed, seedsDiffer]
      · simp only [seedState, committed, hok, Bool.or_eq_false_iff] at hflag ⊢
        exact hflag.1
    · simp [seedState] at hheld
    · split_ifs at hw
      simp at hw
  exact (keeps_bind (firstTreeRunsWith_keepsL prims K circuits settings runLimit budget D A.net .top
      runLimit)
    (fun _ => firstSigningWith_keepsL prims K circuits settings runLimit budget D A) _ t.2 hstart x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact hx)).2

omit [Fintype E] [DecidableEq E] in
/-- `ReadyHopL` from the four budget parts at the test `RunReadyL` and `ProvenanceAtUnready`. -/
theorem readyHopL_of_budgets (split : SplitAtUnreadyL prims K circuits settings runLimit)
    (sound : SoundAtUnreadyL prims K circuits settings runLimit)
    (salts : SaltsAtUnreadyL prims K circuits settings runLimit)
    (hidden : HiddenAtUnreadyL prims K circuits settings runLimit)
    (provenance : ProvenanceAtUnready prims K circuits settings runLimit) :
    ReadyHopL prims K circuits settings runLimit := by
  intro D A q bounded
  unfold firstProbWith
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_, ENNReal.toReal_zero]
  rintro ⟨tree, index, w, hw, hglobal⟩
  exact (firstRunWith_unreadyFailsL prims K circuits settings runLimit _ D A.liftStreams r hr tree
    index w hw).1
    ⟨⟨split D A q bounded r hr tree index w hw hglobal, sound D A q bounded r hr tree index w hw
      hglobal, salts D A q bounded r hr tree index w hw hglobal,
      hidden D A q bounded r hr tree index w hw hglobal⟩,
      provenance D A q bounded r hr tree index w hw hglobal⟩

/-! ## Part 3. The game at `RunReadyL` against the game at `RunReady`

The test changes only the record `first`.
`Coupled` relates a state of the game at `RunReadyL` with a state of the game at `RunReady`.
They have one real state.
A clear new record gives a clear old record.
A new `.unready` record is the old record, or its world has the budget parts, because a start that
fails only the provenance passed `RunReady`. -/

/-- A state of the game at `RunReadyL` and a state of the game at `RunReady`. -/
def Coupled (budget : StartBudget) {σ : Type} (s s' : FirstState hs C σ) : Prop :=
  s.real = s'.real ∧ (s.first = none → s'.first = none) ∧
    ∀ tree index w, s.first = some (.unready tree index, w) →
      s'.first = some (.unready tree index, w) ∨ Ready.BudgetPart prims budget w

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem coupled_refl (budget : StartBudget) {σ : Type} (s : FirstState hs C σ) :
    Coupled prims budget s s :=
  ⟨rfl, id, fun _ _ _ h => Or.inl h⟩

/-- From coupled states, `m` and `m'` give one value, one world and coupled states. -/
def Sim (budget : StartBudget) {σ α : Type} (m m' : FirstM hs C σ α) : Prop :=
  ∀ s s' w, Coupled prims budget s s' → ∀ z ∈ support ((m.run s).run w),
    ∃ z' ∈ support ((m'.run s').run w), z.1.1 = z'.1.1 ∧ Coupled prims budget z.1.2 z'.1.2 ∧
      z.2 = z'.2

section Sim

variable {budget : StartBudget} {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_pure {α : Type} (a : α) : Sim prims budget (pure a : FirstM hs C σ α) (pure a) := by
  intro s s' w hc z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨((a, s'), w), by simp, rfl, hc, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_bind {α β : Type} {m m' : FirstM hs C σ α} {f f' : α → FirstM hs C σ β}
    (hm : Sim prims budget m m') (hf : ∀ a, Sim prims budget (f a) (f' a)) :
    Sim prims budget (m >>= f) (m' >>= f') := by
  intro s s' w hc z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨y', hy', h1, h2, h3⟩ := hm s s' w hc y hy
  obtain ⟨z', hz', k1, k2, k3⟩ := hf y.1.1 y.1.2 y'.1.2 y.2 h2 z hz
  refine ⟨z', ?_, k1, k2, k3⟩
  simp only [StateT.run_bind, mem_support_bind_iff]
  exact ⟨y', hy', by rw [← h1, ← h3]; exact hz'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_get_bind {β : Type} {f f' : FirstState hs C σ → FirstM hs C σ β}
    (hf : ∀ s s', Coupled prims budget s s' → Sim prims budget (f s) (f' s')) :
    Sim prims budget (get >>= f) (get >>= f') := by
  intro s s' w hc z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz ⊢
  exact hf s s' hc s s' w hc z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_lift {α : Type} (x : StateT (StreamState hs C) ProbComp α) :
    Sim prims budget (StateT.lift x : FirstM hs C σ α) (StateT.lift x) := by
  intro s s' w hc z hz
  simp only [StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨((y.1, s'), y.2), by simp only [StateT.run_lift, StateT.run_bind, mem_support_bind_iff,
    StateT.run_pure, support_pure, Set.mem_singleton_iff]; exact ⟨y, hy, rfl⟩, rfl, hc, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_modify (f : FirstState hs C σ → FirstState hs C σ)
    (hf : ∀ s s', Coupled prims budget s s' → Coupled prims budget (f s) (f s')) :
    Sim prims budget (modify f : FirstM hs C σ Unit) (modify f) := by
  intro s s' w hc z hz
  simp only [StateT.run_modify] at hz
  subst hz
  exact ⟨(((), f s'), w), by simp, rfl, hf s s' hc, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_set (t t' : FirstState hs C σ) (h : Coupled prims budget t t') :
    Sim prims budget (set t : FirstM hs C σ PUnit) (set t') := by
  intro s s' w _ z hz
  simp only [StateT.run_set] at hz
  subst hz
  exact ⟨((PUnit.unit, t'), w), by simp, rfl, h, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_simulateQ {κ : Type} {spec : OracleSpec κ}
    (impl impl' : QueryImpl spec (FirstM hs C σ)) (h : ∀ q, Sim prims budget (impl q) (impl' q))
    {α : Type} (oa : OracleComp spec α) :
    Sim prims budget (simulateQ impl oa) (simulateQ impl' oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact sim_pure prims _
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact sim_bind prims (h q) ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sim_map_get {β : Type} (f : FirstState hs C σ → β)
    (hf : ∀ s s', Coupled prims budget s s' → f s = f s') :
    Sim prims budget (f <$> get : FirstM hs C σ β) (f <$> get) := by
  rw [map_eq_bind_pure_comp]
  exact sim_get_bind prims fun s s' hc => by
    simp only [Function.comp_apply, hf s s' hc]
    exact sim_pure prims _

end Sim

theorem firstSignRequest_sim (budget : StartBudget) (D : C.Coalition) {σ : Type} (i : C.Party)
    (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Sim prims budget (firstSignRequest (σ := σ) prims D i leafIndex request)
      (firstSignRequest prims D i leafIndex request) := by
  unfold firstSignRequest
  refine sim_bind prims (sim_modify prims _ fun s s' hc => ⟨by rw [hc.1], hc.2⟩) fun _ =>
    sim_get_bind prims fun s s' hc => ?_
  obtain ⟨hreal, hnone, hun⟩ := hc
  rw [hreal]
  refine sim_bind prims (sim_lift prims _) fun r => ?_
  obtain ⟨answer, log⟩ := r
  exact sim_bind prims (sim_set prims _ _ ⟨rfl, hnone, hun⟩) fun _ => sim_pure prims _

omit [Fintype E] [DecidableEq E] in
theorem firstTreeRunWith_sim (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    Sim prims budget (firstTreeRunWith prims K circuits settings D net (RunReadyL prims budget D) tree)
      (firstTreeRunWith prims K circuits settings D net (RunReady prims budget D) tree) := by
  unfold firstTreeRunWith firstTreeRunOf
  refine sim_get_bind prims fun s s' hc => ?_
  obtain ⟨hreal, hnone, hun⟩ := hc
  refine sim_bind prims (sim_lift prims _) fun before => ?_
  rw [hreal]
  refine sim_bind prims (sim_lift prims _) fun res => ?_
  obtain ⟨⟨state, outputs⟩, bad⟩ := res
  refine sim_bind prims (sim_lift prims _) fun after => ?_
  refine sim_bind prims (sim_lift prims _) fun res => ?_
  obtain ⟨state', ok⟩ := res
  refine sim_set prims _ _ ⟨rfl, fun hn => ?_, fun tree' index w' hw => ?_⟩
  · dsimp only at hn ⊢
    obtain ⟨hn₁, hn₂⟩ := Ready.orElse_eq_none hn
    obtain ⟨hfirst, hready⟩ := Ready.orElse_eq_none hn₁
    have hreadyL : RunReadyL prims budget D s'.real before := by
      by_contra h
      simp [h] at hready
    rw [hnone hfirst, Ready.none_orElse, ite_eq_left hreadyL.1, Ready.none_orElse]
    exact hn₂
  · dsimp only at hw ⊢
    cases hfirst : s.first with
    | some v =>
      rw [hfirst, Ready.some_orElse, Ready.some_orElse] at hw
      rcases hun tree' index w' (hfirst.trans hw) with h | h
      · exact Or.inl (by rw [h, Ready.some_orElse, Ready.some_orElse])
      · exact Or.inr h
    | none =>
      rw [hfirst, Ready.none_orElse] at hw
      rw [hnone hfirst, Ready.none_orElse]
      by_cases hreadyL : RunReadyL prims budget D s'.real before
      · rw [ite_eq_left hreadyL, Ready.none_orElse] at hw
        split_ifs at hw
        simp at hw
      · rw [ite_eq_right hreadyL, Ready.some_orElse] at hw
        obtain ⟨hst, hbw⟩ := Prod.mk.inj (Option.some.inj hw)
        by_cases hold : RunReady prims budget D s'.real before
        · exact Or.inr (hbw ▸ hold.2.2)
        · left
          rw [ite_eq_right hold, Ready.some_orElse, hst, hbw]

omit [Fintype E] [DecidableEq E] in
theorem firstTreeRunsWith_sim (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ∀ count,
    Sim prims budget
      (firstTreeRunsWith prims K circuits settings runLimit D net (RunReadyL prims budget D) tree
        count)
      (firstTreeRunsWith prims K circuits settings runLimit D net (RunReady prims budget D) tree
        count)
  | 0 => sim_pure prims _
  | count + 1 => by
    unfold firstTreeRunsWith firstTreeRunsOf
    refine sim_get_bind prims fun s s' hc => ?_
    rw [hc.1]
    split_ifs
    · exact sim_bind prims (firstTreeRunWith_sim prims K circuits settings budget D net tree)
        fun _ => firstTreeRunsWith_sim budget D net tree count
    · exact sim_pure prims _

omit [Fintype E] [DecidableEq E] in
theorem firstTreeRequestWith_sim (budget : StartBudget) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Sim prims budget
      (firstTreeRequestWith prims K circuits settings runLimit D net (RunReadyL prims budget D) b)
      (firstTreeRequestWith prims K circuits settings runLimit D net (RunReady prims budget D) b) := by
  unfold firstTreeRequestWith firstTreeRequestOf
  refine sim_bind prims (firstTreeRunsWith_sim prims K circuits settings runLimit budget D net _ 1)
    fun _ => sim_get_bind prims fun s s' hc => ?_
  rw [hc.1]
  cases heldBottom D s'.real.operators b with
  | none => exact sim_pure prims _
  | some tree => exact sim_bind prims (sim_lift prims _) fun _ => sim_pure prims _

omit [Fintype E] [DecidableEq E] in
theorem firstSigningWith_sim (budget : StartBudget) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    Sim prims budget
      (firstSigningWith prims K circuits settings runLimit D A (RunReadyL prims budget D))
      (firstSigningWith prims K circuits settings runLimit D A (RunReady prims budget D)) := by
  unfold firstSigningWith firstSigningOf
  refine sim_get_bind prims fun s s' hc => ?_
  rw [hc.1]
  cases topHolder D s'.real with
  | none => exact sim_pure prims _
  | some out =>
    refine sim_bind prims (sim_simulateQ prims _ _ (fun t => ?_) _) fun _ => sim_pure prims _
    rcases t with t | request | _ | state
    · exact sim_lift prims _
    · rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
      · exact sim_pure prims _
      · exact firstTreeRequestWith_sim prims K circuits settings runLimit budget D A.net b
      · exact firstSignRequest_sim prims budget D i leafIndex _
      · exact firstSignRequest_sim prims budget D i leafIndex _
    · exact sim_map_get prims _ fun s s' hc => by rw [hc.1]
    · exact sim_modify prims _ fun s s' hc => ⟨by rw [hc.1], hc.2⟩

omit [Fintype E] [DecidableEq E] in
/-- Each final state of the game at `RunReadyL` has a coupled final state of the game at
`RunReady`, with the same world. -/
theorem firstRunWith_coupled (budget : StartBudget) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A (RunReadyL prims budget D)),
      ∃ r' ∈ support (firstRunWith prims K circuits settings runLimit D A
          (RunReady prims budget D)), Coupled prims budget r.1 r'.1 ∧ r.2 = r'.2 := by
  intro r hr
  unfold firstRunWith firstRunOf at hr
  unfold firstRunWith firstRunOf
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, mem_support_bind_iff, pure_bind,
    support_pure, Set.mem_singleton_iff] at hr ⊢
  obtain ⟨y, hy, t, ht, x, hx, rfl⟩ := hr
  have hbody := sim_bind prims
    (firstTreeRunsWith_sim prims K circuits settings runLimit budget D A.net .top runLimit)
    (fun _ => firstSigningWith_sim prims K circuits settings runLimit budget D A) _ _ t.2
    (coupled_refl prims budget _) x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact hx)
  obtain ⟨x', hx', -, hc, hw⟩ := hbody
  rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff] at hx'
  exact ⟨_, ⟨y, hy, t, ht, x', hx', rfl⟩, hc, hw⟩

omit [Fintype E] [DecidableEq E] in
/-- A budget part `part` of the game at `RunReady` at its recorded starts gives the same part at
the recorded starts of the game at `RunReadyL`, when each world with the budget parts has
`part`. -/
theorem atUnreadyL_of_old (part : C.Coalition → ℕ → StreamState hs C → Prop)
    (hbudget : ∀ D q w, Ready.BudgetPart prims (startBudget circuits settings runLimit C q) w →
      part D q w)
    (old : ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
      DkgTsigHashBounded circuits settings runLimit A q →
      ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
          (RunReady prims (startBudget circuits settings runLimit C q) D)),
        ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
          part D q w) :
    AtUnreadyL prims K circuits settings runLimit part := by
  intro D A q bounded r hr tree index w hw hglobal
  obtain ⟨r', hr', hc, -⟩ :=
    firstRunWith_coupled prims K circuits settings runLimit _ D A.liftStreams r hr
  rcases hc.2.2 tree index w hw with h | h
  · exact old D A q bounded r' hr' tree index w h hglobal
  · exact hbudget D q w h

omit [Fintype E] [DecidableEq E] in
theorem splitAtUnreadyL_of_old (h : Ready.SplitAtUnready prims K circuits settings runLimit) :
    SplitAtUnreadyL prims K circuits settings runLimit :=
  atUnreadyL_of_old prims K circuits settings runLimit _ (fun _ _ _ hb => hb.1)
    fun D A q b => h D A q b

omit [Fintype E] [DecidableEq E] in
theorem soundAtUnreadyL_of_old (h : Ready.SoundAtUnready prims K circuits settings runLimit) :
    SoundAtUnreadyL prims K circuits settings runLimit :=
  atUnreadyL_of_old prims K circuits settings runLimit _ (fun _ _ _ hb => hb.2.1)
    fun D A q b => h D A q b

omit [Fintype E] [DecidableEq E] in
theorem saltsAtUnreadyL_of_old (h : Ready.SaltsAtUnready prims K circuits settings runLimit) :
    SaltsAtUnreadyL prims K circuits settings runLimit :=
  atUnreadyL_of_old prims K circuits settings runLimit _ (fun _ _ _ hb => hb.2.2.1)
    fun D A q b => h D A q b

omit [Fintype E] [DecidableEq E] in
theorem hiddenAtUnreadyL_of_old (h : Ready.HiddenAtUnready prims K circuits settings runLimit) :
    HiddenAtUnreadyL prims K circuits settings runLimit :=
  atUnreadyL_of_old prims K circuits settings runLimit _ (fun _ _ _ hb => hb.2.2.2)
    fun D A q b => h D A q b

/-- The split part at the test `RunReadyL`, from the count of the class `digest`. -/
theorem splitAtUnreadyL : SplitAtUnreadyL prims K circuits settings runLimit :=
  splitAtUnreadyL_of_old prims K circuits settings runLimit (Ready.splitAtUnready_of_end prims K
    circuits settings runLimit (FirstCounts.splitAtEnd_of_premises prims K circuits settings
      runLimit (DigestBudgets.seedHonest_digest prims)
      (DigestBudgets.treeHonest_digest prims K circuits settings)
      (DigestBudgets.signQuiet_digest prims)))

/-- The salt part at the test `RunReadyL`, from the count of the class `digest`. -/
theorem saltsAtUnreadyL : SaltsAtUnreadyL prims K circuits settings runLimit :=
  saltsAtUnreadyL_of_old prims K circuits settings runLimit (Ready.saltsAtUnready_of_end prims K
    circuits settings runLimit (FirstCounts.saltsAtEnd_of_premises prims K circuits settings
      runLimit (DigestBudgets.seedHonest_digest prims)
      (DigestBudgets.treeHonest_digest prims K circuits settings)
      (DigestBudgets.signQuiet_digest prims)))

/-- The hidden streams at the end of `firstRunWith` at the test `RunReady` have at most
`gameSetups` keys under each name. -/
def HiddenAtEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      HiddenKeyBound r.2.2 (startBudget circuits settings runLimit C q).hiddenKeys

omit [Fintype E] [DecidableEq E] in
/-- `Ready.HiddenAtUnready` from the bound at the end, as `Ready.soundAtUnready_of_end`. -/
theorem hiddenAtUnready_of_end (h : HiddenAtEnd prims K circuits settings runLimit) :
    Ready.HiddenAtUnready prims K circuits settings runLimit := by
  intro D A q bounded r hr tree index w hw _
  have hle := (Ready.firstRun_unreadyFails prims K circuits settings runLimit _ D A.liftStreams r hr
    tree index w hw).2
  intro name
  obtain ⟨keys, hcard, hcover⟩ := h D A q bounded r hr name
  exact ⟨keys, hcard, fun key ρ idx position hx =>
    hcover key ρ idx position (Ready.cell_ne_none_of_le hle.2 hx)⟩

/-- `ReadyHopL` from the bounds at the end of the game, `Ready.SoundAtEnd` and `HiddenAtEnd`, and
`ProvenanceTreeRun`. -/
theorem readyHopL_of_ends (sound : Ready.SoundAtEnd prims K circuits settings runLimit)
    (hidden : HiddenAtEnd prims K circuits settings runLimit)
    (treeRun : ProvenanceTreeRun prims K circuits settings) :
    ReadyHopL prims K circuits settings runLimit :=
  readyHopL_of_budgets prims K circuits settings runLimit
    (splitAtUnreadyL prims K circuits settings runLimit)
    (soundAtUnreadyL_of_old prims K circuits settings runLimit
      (Ready.soundAtUnready_of_end prims K circuits settings runLimit sound))
    (saltsAtUnreadyL prims K circuits settings runLimit)
    (hiddenAtUnreadyL_of_old prims K circuits settings runLimit
      (hiddenAtUnready_of_end prims K circuits settings runLimit hidden))
    (provenanceAtUnready_of_keeps prims K circuits settings runLimit (provenanceSeedGen prims)
      treeRun (provenanceCounted prims) (provenanceSigning prims))

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
