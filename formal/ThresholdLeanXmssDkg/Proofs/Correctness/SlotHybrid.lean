module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Game

/-!
# The hybrid over the PRSS setup slots

`isPrivate` marks the local calls that touch a private cell, and `tableLocal` answers them from a
table.
`hybridGame j` is `dkgTreeGame` in which each run samples fresh keys for its slots below `j`.
`HybridEnd` states the end of the hybrid, and `hybridStart` proves `HybridStart`, which says that
hybrid `0` is `dkgTreeGame`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash treeRoot_map_monad)

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (Q : ι → Bool)

/-! ## The private domains -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A local call that touches a cell with `Q`. -/
def isPrivate : (LocalSpec hs C).Domain → Bool
  | .inl _ => false
  | .inr (.inl t) => Q t
  | .inr (.inr x) => Q (prims.streamCell x.1.2)

/-- The handler of an emulator on `LocalSpec hs C` alone. -/
def tableLocal :
    QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (LocalSpec hs C))) := fun t =>
  if isPrivate prims Q t then StateT.mk fun table => liftComp ((prims.localAnswer t).run table) _
  else liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

/-! ## The slots -/

section Slots

variable {C : Committee}

/-- The PRSS setups of the runs `runs`.
A run of the top tree has one setup and a run of a bottom tree has two. -/
def setupsBefore (runs : Tree → ℕ) : ℕ :=
  runs .top * treeSetups .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) *
      treeSetups (.bottom b)

/-- The fresh keys of one slot, namely a seed for each term and a key for each pair. -/
abbrev FreshKeys (C : Committee) := (C.Term → Seed) × (C.Pair → Seed)

/-- The fresh keys of one slot, sampled as `seedGenHiddenZ` samples them. -/
def sampleFresh : ProbComp (FreshKeys C) := do
  let seeds ← $ᵗ (C.Term → Seed)
  let pairs ← $ᵗ (C.Pair → Seed)
  pure (seeds, pairs)

/-- Fresh keys for slot `slot` when it is below `j`. -/
def sampleSlot (j slot : ℕ) : ProbComp (Option (FreshKeys C)) :=
  if slot < j then some <$> sampleFresh else pure none

/-- The PRSS keys `prss` of operator `i` with the hidden coordinates of the fresh keys `fresh`.
It is the overlay of `seedGenHiddenZ` on the dealt keys of `fresh`. -/
def prssOverlay (D : C.Coalition) (i : C.Party) (prss : PrssKeys C) (fresh : FreshKeys C) :
    PrssKeys C :=
  let keys := seedGenHiddenOverlay D i ⟨⟨0, 0⟩, prss.term, prss.pair⟩
    (dealtKeys ⟨0, 0⟩ fresh.1 fresh.2 i)
  ⟨keys.seed, keys.pairKey⟩

end Slots

/-! ## The hybrid games -/

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- A local step of a ceremony under the counter of the ceremonies. -/
def counterLift {P : Type → Type} [Monad P] {σ α : Type} (y : StateT σ P α) :
    StateT σ (StateT ℕ P) α :=
  StateT.mk fun s => StateT.lift (y.run s)

/-- The hash calls of the signing side as local steps of a ceremony with the counter of the
ceremonies. -/
def slotHash : Tsig.Hash C (StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec))) :=
  mapHash counterLift (ceremonyHash prims.hash)

/-- One ceremony at operator `i`, as `ceremonyRun` of `newTree`.
The inner state counts the ceremonies of the run.
When `fresh c` has fresh keys for ceremony `c`, the operator replaces the hidden coordinates of its
PRSS keys by them. -/
def slotCeremony (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) (Option (List (List Bit))) := do
  let c ← StateT.lift (get : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) ℕ)
  StateT.lift (set (c + 1) : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) Unit)
  let prss ← StateT.lift (StateT.lift (prssSetup prims.hash i))
  let ctx : Context C := ⟨i, keys, ((fresh c).map (prssOverlay D i prss)).getD prss⟩
  batched settings.batchSize (fun jobs => do
    let (label, k) ← get
    let inputs ← StateT.lift (StateT.lift (jobs.mapM (inputShares prims.hash ctx)))
    let (outputs, state) ← StateT.lift (StateT.lift ((runJobs K
      (realRunBuildingBlocks prims.hash K ctx settings.mode)
      (jobs.map (circuits keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], label, k⟩))
    set (state.label, k + 1)
    pure (some outputs)) jobs

/-- The ceremonies of a tree at operator `i`, as `newTree`, with the fresh keys `fresh`. -/
def slotTree (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput := do
  let some output ← ((ceremonyOutput (slotHash prims) keys.publicParam
      (slotCeremony prims K circuits settings D fresh i keys) held tree).run' (0, 0)).run' 0
    | failure
  pure output

/-- The program of operator `i` in a run of `tree`, as `treeProgram`, with the fresh keys
`fresh`. -/
def slotProgram (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C) : Tree → PartyM (RoSpec hs C) C E RealSpec TreeOutput
  | .top => match operator.keys with
    | some keys => slotTree prims K circuits settings D fresh i keys emptyHeld .top
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some held => slotTree prims K circuits settings D fresh i keys held (.bottom b)
    | _, _ => failure

/-- One run of `tree` in hybrid `j`, as `treeRun`.
The run takes the slots from `setupsBefore s.runs` on, and it samples on the free copy fresh keys
for each of its slots below `j`. -/
def hybridTreeRun (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : WorldM hs C net.State Unit := do
  let s ← get
  let fresh ← StateT.lift (worldRoles.honest (liftComp ((List.range (treeSetups tree)).mapM
    fun c => sampleSlot (C := C) j (setupsBefore s.runs + c)) _))
  let (state, outputs) ← StateT.lift (executePhase worldRoles D net (treeFuel circuits settings)
    s.adversary fun i =>
      slotProgram prims K circuits settings D (fun c => fresh.getD c none) i (s.operators i) tree)
  let bad ← StateT.lift (worldRoles.honest (monitor (fun i => (s.operators i).keys) tree outputs))
  let (state, ok) ← StateT.lift (voteRound worldRoles D net state fun i =>
    (outputs i).bind (treeVote prims.hash tree))
  set (afterRun D s state outputs bad ok tree)

/-- At most `count` runs of `tree` in hybrid `j`, as `treeRuns`. -/
def hybridTreeRuns (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ℕ → WorldM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      hybridTreeRun prims K circuits settings j monitor D net tree
      hybridTreeRuns j monitor D net tree count

/-- A request of bottom tree `b` in hybrid `j`, as `treeRequest`. -/
def hybridTreeRequest (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    WorldM hs C net.State (Option (Tsig.BottomTree × Digest)) := do
  hybridTreeRuns prims K circuits settings runLimit j monitor D net (.bottom b) 1
  let s ← get
  match heldBottom D s.operators b with
  | some tree => do
      let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
        (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))))
      pure (some (tree, opened))
  | none => pure none

/-- The operators in hybrid `j`, as `realOracles`. -/
def hybridOracles (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    QueryImpl (Tsig.OperatorSpec C) (WorldM hs C net.State) := fun request =>
  match request with
  | .corrupt _ => pure none
  | .tree b => hybridTreeRequest prims K circuits settings runLimit j monitor D net b
  | .round1 i J leafIndex message =>
      signRequest worldRoles prims.hash D i leafIndex (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts =>
      signRequest worldRoles prims.hash D i leafIndex (.round2 i J leafIndex message parts)

/-- The oracles of the forger in hybrid `j`, as `forgeImpl`. -/
def hybridForgeImpl (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (WorldM hs C A.net.State) := fun t =>
  match t with
  | .inl t => StateT.lift (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))
  | .inr (.inl request) =>
      hybridOracles prims K circuits settings runLimit j monitor D A.net request
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The signing phase in hybrid `j`, as `signingPhase`. -/
def hybridSigning (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) : WorldM hs C A.net.State Bool := do
  match topHolder D (← get) with
  | none => pure false
  | some out => do
      let forgery ← simulateQ (hybridForgeImpl prims K circuits settings runLimit j monitor D A)
        (A.forge out)
      let s ← get
      StateT.lift (worldRoles.honest (checkHeld prims.hash.toHash D s out.publicKey forgery))

/-- The run of the game in hybrid `j`, as `gameRun`. -/
def hybridRun (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (Bool × Bool × RealState C A.net.State) := do
  let state ← worldRoles.adversary A.net.start
  let (state, keys) ← executePhase worldRoles D A.net setupRounds state fun i =>
    (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound worldRoles D A.net state fun i =>
    (keys i).map fun k => prims.hash.voteSeed k.publicParam
  let (win, s) ← (do
      hybridTreeRuns prims K circuits settings runLimit j monitor D A.net .top runLimit
      hybridSigning prims K circuits settings runLimit j monitor D A).run
        (seedState D state keys ok)
  pure (win, ok, s)

/-- Hybrid `j` of `dkgTreeGame`.
The slots below `j` have fresh hidden keys. -/
def hybridGame (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  (·.2.2.flag) <$> hybridRun prims K circuits settings runLimit j
    (wrongOutput prims.hash.toHash D) D A

/-- `p j`, the probability of `UsedHit` at the end of hybrid `j` in `jointKeyWorld`. -/
def hybridProb (D : C.Coalition) (A : Adversary hs C E) (j : ℕ) : ℝ :=
  usedHitProb prims D (hybridGame prims K circuits settings runLimit j D A.liftStreams)

/-! ## The contract and the end points -/

/-- The standalone real execution of one PRSS setup, as in `SetupHiddenFresh`. -/
abbrev setupExec (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (A.State × (C.Party → Option (Tsig.Keys C))) :=
  realExecution D A setupRounds
    (fun i (_ : Unit) => (setupKeys prims .prss i : PartyM (RoSpec hs C) C E RealSpec
      (Tsig.Keys C))) (fun _ => ())

/-- The end point.
Hybrid `gameSetups runLimit`, in which every slot has fresh hidden keys, has probability at most
`freshKeyError`. -/
def HybridEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
      hybridProb prims K circuits settings runLimit D A (gameSetups runLimit) ≤
        freshKeyError runLimit C q

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash treeRoot_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace HybridStartProof

section Erases

variable {P : Type → Type} [Monad P] [LawfulMonad P] {σ : Type}

/-- The program `x` with an extra counter erases to `y`.
From each state and each counter, the run of `x` with the counter dropped is the run of `y`. -/
def Erases {α : Type} (x : StateT σ (StateT ℕ P) α) (y : StateT σ P α) : Prop :=
  ∀ s n, Prod.fst <$> (x.run s).run n = y.run s

theorem erases_pure {α : Type} (a : α) : Erases (pure a : StateT σ (StateT ℕ P) α) (pure a) := by
  intro s n
  simp

theorem erases_bind {α β : Type} {x : StateT σ (StateT ℕ P) α} {y : StateT σ P α}
    {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β} (hx : Erases x y)
    (hf : ∀ a, Erases (f a) (g a)) : Erases (x >>= f) (y >>= g) := by
  intro s n
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, ← hx s n, bind_map_left, map_bind]
  refine bind_congr fun p => ?_
  exact hf p.1.1 p.1.2 p.2

theorem erases_lift {α : Type} (x : P α) :
    Erases (StateT.lift (StateT.lift x) : StateT σ (StateT ℕ P) α) (StateT.lift x) := by
  intro s n
  simp

theorem erases_get : Erases (get : StateT σ (StateT ℕ P) σ) get := by
  intro s n
  simp

theorem erases_set (s' : σ) : Erases (set s' : StateT σ (StateT ℕ P) PUnit) (set s') := by
  intro s n
  simp

/-- A step of the counter that no later step reads erases. -/
theorem erases_tick {α : Type} {f : ℕ → StateT σ (StateT ℕ P) α} {y : StateT σ P α}
    (hf : ∀ c, Erases (f c) y) :
    Erases (StateT.lift (get : StateT ℕ P ℕ) >>= fun c =>
      StateT.lift (set (c + 1) : StateT ℕ P PUnit) >>= fun _ => f c) y := by
  intro s n
  simpa using hf n s (n + 1)

theorem erases_mapM {α β : Type} {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β}
    (hf : ∀ a, Erases (f a) (g a)) : ∀ l : List α, Erases (l.mapM f) (l.mapM g)
  | [] => by simpa using erases_pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact erases_bind (hf a) fun b => erases_bind (erases_mapM hf l) fun bs => erases_pure _

theorem erases_batched (size : ℕ)
    {run : List Job → StateT σ (StateT ℕ P) (Option (List (List Bit)))}
    {run' : List Job → StateT σ P (Option (List (List Bit)))} (hr : ∀ js, Erases (run js) (run' js))
    (jobs : List Job) : Erases (batched size run jobs) (batched size run' jobs) := by
  unfold batched
  exact erases_bind (erases_mapM hr _) fun _ => erases_pure _

theorem counterLift_pure {α : Type} (a : α) :
    counterLift (pure a : StateT σ P α) = pure a := by
  ext s n
  simp [counterLift]

theorem counterLift_bind {α β : Type} (x : StateT σ P α) (f : α → StateT σ P β) :
    counterLift (x >>= f) = counterLift x >>= fun a => counterLift (f a) := by
  ext s n
  simp [counterLift]

theorem erases_counterLift {α : Type} (y : StateT σ P α) : Erases (counterLift y) y := by
  intro s n
  simp [counterLift]

theorem erases_counterLift_bind {α β : Type} {y : StateT σ P α}
    {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β} (hf : ∀ a, Erases (f a) (g a)) :
    Erases (counterLift y >>= f) (y >>= g) :=
  erases_bind (erases_counterLift y) hf

/-- `ceremonyOutput` keeps the erasure of its runs, with the hash calls under `counterLift`. -/
theorem erases_ceremonyOutput {C : Committee} (hash : Tsig.Hash C (StateT σ P))
    (publicParam : PublicParam)
    {run : List Job → StateT σ (StateT ℕ P) (Option (List (List Bit)))}
    {run' : List Job → StateT σ P (Option (List (List Bit)))} (hr : ∀ js, Erases (run js) (run' js))
    (held : HeldTop) (tree : Tree) :
    Erases (ceremonyOutput (mapHash counterLift hash) publicParam run held tree)
      (ceremonyOutput hash publicParam run' held tree) := by
  have mp : ∀ {β : Type} (b : β), counterLift (pure b : StateT σ P β) = pure b :=
    fun b => counterLift_pure b
  have mb : ∀ {β γ : Type} (x : StateT σ P β) (f : β → StateT σ P γ),
      counterLift (x >>= f) = counterLift x >>= fun b => counterLift (f b) :=
    fun x f => counterLift_bind x f
  have hl : (mapHash counterLift hash).lanes = fun x => counterLift (hash.lanes x) := rfl
  cases tree with
  | top =>
    refine erases_bind (hr _) fun o => ?_
    rcases o with _ | outputs
    · exact erases_pure _
    · dsimp only
      rw [← topOutputOf_map_monad counterLift mp mb, map_eq_bind_pure_comp,
        map_eq_bind_pure_comp]
      exact erases_counterLift_bind fun _ => erases_pure _
  | bottom b =>
    refine erases_bind (hr _) fun o => ?_
    rcases o with _ | outputs
    · exact erases_pure _
    · dsimp only
      rw [← treeRoot_map_monad counterLift mp mb]
      refine erases_counterLift_bind fun root => ?_
      refine erases_counterLift_bind fun base => ?_
      rw [hl, ← findCodeword_map_monad counterLift mp mb]
      refine erases_counterLift_bind fun found => ?_
      rcases found with _ | ⟨randomizer, x⟩
      · exact erases_pure _
      · refine erases_bind (hr _) fun o => ?_
        rcases o with _ | values
        · exact erases_pure _
        · dsimp only
          rw [← heldPath_map_monad counterLift mp mb]
          refine erases_counterLift_bind fun path => ?_
          rw [← layerRoot_map_monad counterLift mp mb]
          refine erases_counterLift_bind fun topRoot => ?_
          split
          · exact erases_pure _
          · exact erases_pure _

end Erases

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no fresh keys, a slot ceremony erases to `ceremonyRun` of `newTree`. -/
theorem erases_slotCeremony (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C))
    (hfresh : ∀ c, fresh c = none) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    Erases (slotCeremony prims K circuits settings D fresh i keys jobs)
      (ceremonyRun prims.hash K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks prims.hash K ctx settings.mode) i keys jobs) := by
  unfold slotCeremony ceremonyRun
  simp only [hfresh, Option.map_none, Option.getD_none]
  exact erases_tick fun _ => erases_bind (erases_lift _) fun prss => erases_batched _ (fun js =>
    erases_bind erases_get fun p => erases_bind (erases_lift _) fun inputs =>
      erases_bind (erases_lift _) fun out => erases_bind (erases_set _) fun _ => erases_pure _) _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no fresh keys, the ceremonies of a tree are `newTree`. -/
theorem slotTree_eq (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C))
    (hfresh : ∀ c, fresh c = none) (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop)
    (tree : Tree) :
    slotTree prims K circuits settings D fresh i keys held tree =
      newTree prims.hash K circuits settings i keys held tree := by
  have key := erases_ceremonyOutput (ceremonyHash prims.hash) keys.publicParam
    (erases_slotCeremony prims K circuits settings D fresh hfresh i keys) held tree (0, 0) 0
  unfold slotTree newTree newTreeWith slotHash
  simp only [StateT.run'_eq, StateT.run_map, ← key, Functor.map_map]
  rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no fresh keys, the program of an operator is `treeProgram`. -/
theorem slotProgram_eq (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C))
    (hfresh : ∀ c, fresh c = none) (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    slotProgram prims K circuits settings D fresh i operator tree =
      treeProgram prims.hash K circuits settings i operator tree := by
  cases tree <;> simp only [slotProgram, treeProgram,
    slotTree_eq prims K circuits settings D fresh hfresh] <;> rfl

/-- Hybrid `0` samples no fresh keys in a slot. -/
theorem sampleSlot_zero (slot : ℕ) : sampleSlot (C := C) 0 slot = pure none := by
  simp [sampleSlot]

theorem mapM_sampleSlot_zero (start : ℕ) (l : List ℕ) :
    l.mapM (fun c => sampleSlot (C := C) 0 (start + c)) = pure (l.map fun _ => none) := by
  simp [sampleSlot_zero]

end HybridStartProof

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
