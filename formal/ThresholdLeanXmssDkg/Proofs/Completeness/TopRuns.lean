module

public import ThresholdLeanXmssDkg.Proofs.Completeness.Hops
public import ThresholdLeanXmssDkg.Proofs.Completeness.VoteHonest

/-!
# The runs of the top tree

The honest runs of a tree in the game, with no corrupt operator and the honest adversary, are the
local computation `localRuns` on the free copy (`treeRuns_run`).
`honestDkg_eq` and `topDealtDkg_eq` give the two first runs of the hops as local computations.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section Bridge

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The local runs of a tree -/

/-- The state of the game in an honest run. -/
abbrev HonestState (hs : OracleSpec ι) (C : Committee) (E : Type) :=
  RealState C (honestNet (hs := hs) (C := C) (E := E)).State

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Field E] [Algebra Bit E] in
/-- `executePhase_honest` for each state of `honestNet`. -/
theorem executePhase_honestNet {G' : Type} {κ : Type} {G : OracleSpec κ} (fuel : ℕ)
    (state : (honestNet (hs := hs) (C := C) (E := E)).State)
    (program : C.Party → PartyM hs C E G G') :
    executePhase worldRoles noCoalition honestNet fuel state program =
      (fun o => (state, o)) <$> free (honestStart program >>= honestRounds fuel) := by
  cases state
  exact executePhase_honest fuel program

/-- One honest run of `tree` with the operators `operators`, as a local computation. -/
def localTreeRun (operators : C.Party → OperatorState C) (tree : Tree) :
    OracleComp (unifSpec + hs) (C.Party → Option TreeOutput) :=
  honestStart (fun i => treeProgram hash K circuits settings i (operators i) tree) >>=
    honestRounds (treeFuel circuits settings)

/-- At most `count` honest runs of `tree`, each with its vote, as a local computation. -/
def localRuns (tree : Tree) :
    ℕ → HonestState hs C E → OracleComp (unifSpec + hs) (HonestState hs C E)
  | 0, s => pure s
  | count + 1, s =>
    if mayRun runLimit noCoalition s tree then
      localTreeRun hash K circuits settings s.operators tree >>= fun outputs =>
        localVote (E := E) (fun i => (outputs i).bind (treeVote hash tree)) >>= fun ok =>
          localRuns tree count (afterRun noCoalition s s.adversary outputs false ok tree)
    else pure s

/-- The honest runs of a tree in the game are the local runs on the free copy. -/
theorem treeRuns_run (tree : Tree) : ∀ (count : ℕ) (s : HonestState hs C E),
    (treeRuns worldRoles hash circuits settings noCoalition runLimit
        (treeProgram hash K circuits settings) honestNet noMonitor tree count).run s =
      (fun s' => ((), s')) <$> free (localRuns hash K circuits settings runLimit tree count s)
  | 0, s => by simp [treeRuns, localRuns]
  | count + 1, s => by
    simp only [treeRuns, localRuns, treeRun, noMonitor, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with h
    · rw [StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
        StateT.run_lift, executePhase_honestNet]
      simp only [localTreeRun, free_bind, map_bind, bind_map_left, bind_assoc, StateT.run_bind,
        StateT.run_lift, pure_bind, StateT.run_set, treeRuns_run tree count, voteRound_honestNet,
        worldRoles_honest, free_pure]
    · simp

/-- The honest seed generation as a local computation. -/
def seedGenLocal : OracleComp (unifSpec + hs) (C.Party → Option (Tsig.Keys C)) :=
  honestStart (fun i => (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))) >>=
    honestRounds setupRounds

/-- `honestDkg b` as a local computation. -/
def honestLocal (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (unifSpec + hs) (SetupOutputs C) :=
  seedGenLocal (E := E) hash >>= fun keys =>
    localVote (E := E) (fun i => (keys i).map fun k => hash.voteSeed k.publicParam) >>= fun ok =>
      localRuns hash K circuits settings runLimit .top runLimit (seedState noCoalition () keys ok)
        >>= fun s => localRuns hash K circuits settings runLimit (.bottom b) runLimit s >>= fun s =>
          pure (setupOutputsOf b s)

/-- `honestDkg b` is `honestLocal b` on the free copy. -/
theorem honestDkg_eq (b : Fin (2 ^ LAYER_HEIGHT)) :
    World.honestDkg (E := E) hash circuits settings runLimit K b =
      free (honestLocal hash K circuits settings runLimit b) := by
  let WM := OracleComp (WorldSpec hs)
  unfold World.honestDkg honestRun honestLocal seedGenLocal
  dsimp only
  erw [executePhase_honestNet]
  rw [bind_map_left (m := WM)]
  conv_rhs => rw [free_bind]
  refine bind_congr (m := WM) fun keys => ?_
  erw [voteRound_honestNet]
  rw [bind_map_left (m := WM)]
  conv_rhs => rw [free_bind]
  refine bind_congr (m := WM) fun ok => ?_
  rw [StateT.run_bind, treeRuns_run, bind_map_left (m := WM), bind_assoc (m := WM)]
  conv_rhs => rw [free_bind]
  refine bind_congr (m := WM) fun s => ?_
  rw [treeRuns_run, bind_map_left (m := WM)]
  conv_rhs => rw [free_bind]
  refine bind_congr (m := WM) fun s' => ?_
  rfl

/-- `dealtTop` as a local computation. -/
def dealtTopLocal (keys : C.Party → Option (Tsig.Keys C)) :
    OracleComp (unifSpec + hs) (Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))) :=
  if ∀ i, (keys i).isSome then
    topPair <$> referenceTree hash.toHash (Tsig.F hash.toHash (gameSeeds noCoalition keys))
      (gameParam noCoalition keys) emptyHeld .top
  else pure none

/-- `topDealtDkg b` as a local computation. -/
def topDealtLocal (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (unifSpec + hs) (SetupOutputs C) :=
  seedGenLocal (E := E) hash >>= fun keys => dealtTopLocal hash keys >>= fun top =>
    localRuns hash K circuits settings runLimit (.bottom b) runLimit (withTop () keys top) >>=
      fun s => pure (setupOutputsOf b s)

omit [Field E] [Algebra Bit E] in
/-- `dealtTop` is `dealtTopLocal` on the free copy. -/
theorem dealtTop_eq (keys : C.Party → Option (Tsig.Keys C)) :
    dealtTop hash keys = free (dealtTopLocal hash keys) := by
  unfold dealtTop dealtTopLocal
  split_ifs <;> simp

/-- `topDealtDkg b` is `topDealtLocal b` on the free copy. -/
theorem topDealtDkg_eq (b : Fin (2 ^ LAYER_HEIGHT)) :
    topDealtDkg (E := E) hash circuits settings runLimit K b =
      free (topDealtLocal hash K circuits settings runLimit b) := by
  unfold topDealtDkg topDealtLocal seedGenLocal
  erw [executePhase_honestNet]
  simp only [treeRuns_run, dealtTop_eq, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, free_bind, free_pure]

/-- With no allowed run, the runs of a tree change nothing. -/
theorem localRuns_of_not_mayRun (tree : Tree) (s : HonestState hs C E)
    (h : ¬ mayRun runLimit noCoalition s tree) :
    ∀ count, localRuns hash K circuits settings runLimit tree count s = pure s
  | 0 => rfl
  | count + 1 => by simp [localRuns, h]

/-- The operators and the recorded top trees after the runs of `tree` depend only on the
operators, the recorded top trees, the closed trees and the runs of `tree` at the start. -/
theorem localRuns_operators_congr (tree : Tree) : ∀ (count : ℕ) (s₁ s₂ : HonestState hs C E),
    s₁.operators = s₂.operators → s₁.topOutput = s₂.topOutput → s₁.closed = s₂.closed →
    s₁.runs tree = s₂.runs tree →
    (fun s : HonestState hs C E => (s.operators, s.topOutput)) <$>
        localRuns hash K circuits settings runLimit tree count s₁ =
      (fun s : HonestState hs C E => (s.operators, s.topOutput)) <$>
        localRuns hash K circuits settings runLimit tree count s₂
  | 0, s₁, s₂, ho, ht, _, _ => by simp [localRuns, ho, ht]
  | count + 1, s₁, s₂, ho, ht, hc, hr => by
    have hmay : mayRun runLimit noCoalition s₁ tree ↔ mayRun runLimit noCoalition s₂ tree := by
      cases tree <;> simp [mayRun, ho, hc, hr]
    simp only [localRuns]
    by_cases h : mayRun runLimit noCoalition s₁ tree
    · simp only [h, hmay.1 h, ↓reduceIte, map_bind]
      rw [ho]
      refine bind_congr fun outputs => bind_congr fun ok =>
        localRuns_operators_congr tree count _ _ ?_ ?_ ?_ ?_
      · simp [afterRun, ho]
      · simp [afterRun, ho, ht]
      · simp [afterRun, hc]
      · simp [afterRun, hr]
    · simp [h, mt hmay.2 h, ho, ht]

/-- The outputs after the runs of `tree` depend only on the operators, the recorded top trees,
the closed trees and the runs of `tree` at the start. -/
theorem localRuns_outputs_congr (tree : Tree) (b : Fin (2 ^ LAYER_HEIGHT)) (count : ℕ)
    (s₁ s₂ : HonestState hs C E) (ho : s₁.operators = s₂.operators)
    (ht : s₁.topOutput = s₂.topOutput) (hc : s₁.closed = s₂.closed)
    (hr : s₁.runs tree = s₂.runs tree) :
    (localRuns hash K circuits settings runLimit tree count s₁ >>= fun st =>
        pure (setupOutputsOf b st)) =
      localRuns hash K circuits settings runLimit tree count s₂ >>= fun st =>
        pure (setupOutputsOf b st) := by
  have h := congrArg (fun x =>
    (fun p : (C.Party → OperatorState C) × (C.Party → Option Tsig.TopTree)
      => fun i => ((p.1 i).keys, (p.2 i).bind fun opened => (p.1 i).top.map fun held =>
        (opened, held.leaves), (p.1 i).bottom b)) <$> x)
    (localRuns_operators_congr hash K circuits settings runLimit tree count s₁ s₂ ho ht hc hr)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h
  exact h

end Bridge

section Local

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- The output of a computation on the free copy in the world is its local run from the empty
cache. -/
theorem fst_runWorld_free (prims : Primitives hs C) {α : Type} (X : OracleComp (LocalSpec hs C) α) :
    Prod.fst <$> prims.runWorld (free X) = (simulateQ prims.localAnswer X).run' ∅ := by
  have h := prims.fst_map_runWorld (free X)
  rw [Primitives.worldAnswer, simulateQ_free] at h
  exact h

/-- A bound on the continuations at each reachable outcome bounds the distance after the prefix. -/
theorem measureTVDist_bind_left_le_of_support {κ : Type} {spec : OracleSpec κ}
    [OracleSpec.AnswerMeasure spec] [∀ t, Finite (spec.Range t)] {α β : Type} [MeasurableSpace β]
    (oa : OracleComp spec α) (f g : α → OracleComp spec β) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a ∈ support oa, measureTVDist (f a) (g a) ≤ δ) :
    measureTVDist (oa >>= f) (oa >>= g) ≤ δ := by
  rw [bind_eq_attach_bind oa f, bind_eq_attach_bind oa g]
  exact measureTVDist_bind_left_le_of_forall_le _ _ _ hδ fun a => h a.1 a.2

/-- Two local continuations of one prefix, at distance at most `δ` from each reachable outcome and
cache of the prefix, give runs at distance at most `δ`. -/
theorem tvDist_bind_le_of_support (prims : Primitives hs C) {α β : Type}
    (m : OracleComp (LocalSpec hs C) β) (f g : β → OracleComp (LocalSpec hs C) α)
    (s : hs.QueryCache) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ support ((simulateQ prims.localAnswer m).run s),
      letI : MeasurableSpace α := ⊤
      measureTVDist ((simulateQ prims.localAnswer (f p.1)).run' p.2)
        ((simulateQ prims.localAnswer (g p.1)).run' p.2) ≤ δ) :
    letI : MeasurableSpace α := ⊤
    measureTVDist ((simulateQ prims.localAnswer (m >>= f)).run' s)
      ((simulateQ prims.localAnswer (m >>= g)).run' s) ≤ δ := by
  let : MeasurableSpace α := ⊤
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact measureTVDist_bind_left_le_of_support _ _ _ hδ fun p hp => by
    simpa [StateT.run'_eq] using h p hp

/-- Each outcome of the honest seed generation from the empty cache gives each operator the honest
keys of one draw of the parts, under the hash of its end cache. -/
theorem seedGen_dealt {E : Type} (prims : Primitives hs C)
    (z : (C.Party → Option (Tsig.Keys C)) × hs.QueryCache)
    (hz : z ∈ support ((simulateQ prims.localAnswer (seedGenLocal (E := E) prims.hash)).run ∅)) :
    ∃ (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C),
      z.1 = fun i => some (honestKeys prims h parts i) := by
  rw [seedGenLocal, support_eq_of_evalDistEq (sameRun_seedGen (E := E) prims ∅)] at hz
  obtain ⟨-, hn, hsupp⟩ := localRun_support _ ∅ z hz
  have hh := hsupp (hashOf prims z.2) (good_hashOf prims z.2)
    (agrees_hashOf prims (hn (noMpc_empty prims)))
  simp only [simulateQ_bind, support_bind, Set.mem_iUnion, simulateQ_fixedLocal_seedGenRest,
    support_pure, Set.mem_singleton_iff] at hh
  obtain ⟨parts, -, hparts⟩ := hh
  exact ⟨hashOf prims z.2, parts, hparts⟩

end Local

end ThresholdLeanXmssSecurity.DkgCompletenessProof
