module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts

/-!
# The cost of the reduction of a bottom slot

The lemmas bound the calls of the class `prssSetup` of the parts of the hybrid game around a bottom
slot, and `bottomSlotPartCosts` proves `BottomSlotPartCosts`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

open SetupBudgets DigestBudgets FirstCounts

/-! ## The bottom runs -/

section Runs

/-- The runs of all bottom trees. -/
def bottomRuns (runs : Tree → ℕ) : ℕ := ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b)

theorem fixedSlot_bottom_eq (runLimit : ℕ) (runs : Tree → ℕ) (b : Fin (2 ^ LAYER_HEIGHT)) :
    fixedSlot runLimit runs (.bottom b) = runLimit + 2 * bottomRuns runs := by
  simp only [fixedSlot, treeSetups, bottomRuns, Finset.mul_sum, Nat.mul_comm]

theorem bottomRuns_update (runs : Tree → ℕ) (b : Fin (2 ^ LAYER_HEIGHT)) :
    bottomRuns (Function.update runs (.bottom b) (runs (.bottom b) + 1)) =
      bottomRuns runs + 1 := by
  have h : ∀ b', Function.update runs (.bottom b) (runs (.bottom b) + 1) (.bottom b') =
      runs (.bottom b') + if b' = b then 1 else 0 := by
    intro b'
    by_cases hb : b' = b
    · subst hb
      simp
    · simp [hb]
  simp only [bottomRuns, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

end Runs

/-! ## The signing calls of the steps of a bottom run -/

section Steps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftComp_pure_ro {β : Type} (b : β) :
    liftComp (pure b : OracleComp (RoSpec hs C) β) (LocalSpec hs C) = pure b :=
  liftComp_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftComp_bind_ro {β γ : Type} (x : OracleComp (RoSpec hs C) β)
    (f : β → OracleComp (RoSpec hs C) γ) :
    liftComp (x >>= f) (LocalSpec hs C) = liftComp x _ >>= fun b => liftComp (f b) _ :=
  liftComp_bind _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The search of a codeword with a lanes hash that calls `H` only off the setup cells calls `H`
only off the setup cells. -/
theorem onlySign_findCodeword_of (L : Array UInt64 → OracleComp (LocalSpec hs C) Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) (publicParam : PublicParam) (layer : Layer)
    (idx : UInt32) (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    GameCount.OnlySign prims (Internal.findCodeword L publicParam layer idx msg base c fuel) := by
  have h := GameCount.allQueries_onlyVal (Internal.findCodeword
    (fun x => (⟨L x, (GameCount.onlySign_iff prims _).1 (hL x)⟩ :
      GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims) _))
    publicParam layer idx msg base c fuel)
  have e := findCodeword_map_monad (m := GameCount.Only (spec := LocalSpec hs C)
    (GameCount.LocalSignCall prims)) GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)
    (fun x => (⟨L x, (GameCount.onlySign_iff prims _).1 (hL x)⟩ :
      GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims) _))
    publicParam layer idx msg base c fuel
  exact (GameCount.onlySign_iff prims _).2 (e ▸ h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A layer root with a lanes hash that calls `H` only off the setup cells calls `H` only off the
setup cells. -/
theorem onlySign_layerRoot_of (L : Array UInt64 → OracleComp (LocalSpec hs C) Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) (publicParam : PublicParam) (layer : Layer)
    (idx : ℕ) (msg : Array UInt64) (sig : LayerSignature) :
    GameCount.OnlySign prims (layerRoot L publicParam layer idx msg sig) := by
  have h := GameCount.allQueries_onlyVal (layerRoot
    (fun x => (⟨L x, (GameCount.onlySign_iff prims _).1 (hL x)⟩ :
      GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims) _))
    publicParam layer idx msg sig)
  have e := layerRoot_map_monad (m := GameCount.Only (spec := LocalSpec hs C)
    (GameCount.LocalSignCall prims)) GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)
    (fun x => (⟨L x, (GameCount.onlySign_iff prims _).1 (hL x)⟩ :
      GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims) _))
    publicParam layer idx msg sig
  exact (GameCount.onlySign_iff prims _).2 (e ▸ h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A tree root of the signing side calls `H` only off the setup cells. -/
theorem onlySign_treeRoot (publicParam : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (e : ℕ) :
    GameCount.OnlySign prims (liftComp (Tsig.treeRoot (roTsig prims) publicParam layer ends e)
      (LocalSpec hs C)) := by
  rw [ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
    (liftComp_pure_ro (C := C)) (liftComp_bind_ro (C := C)), mapHash_liftComp_roTsig,
    GameCount.onlySign_iff, ← treeRoot_withLanes (GameCount.lanesAgree_signLanes prims),
    ← GameCount.mapHash_onlyHash, ← ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad
      (m := GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims))
      GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact GameCount.allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A lanes call of the signing side on an input of the scheme calls `H` only off the setup
cells. -/
theorem onlySign_lanes_thInput (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    GameCount.OnlySign prims (liftComp ((roTsig prims).lanes (thInput publicParam address payload))
      (LocalSpec hs C)) := by
  change GameCount.OnlySign prims (liftComp (roLanes prims _) (LocalSpec hs C))
  rw [← liftStreams_lanes, ← (GameCount.lanesAgree_signLanes prims).thInput_eq]
  exact GameCount.onlySign_signLanes prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The search of a codeword of the signing side calls `H` only off the setup cells. -/
theorem onlySign_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    GameCount.OnlySign prims (liftComp (Internal.findCodeword (roTsig prims).lanes publicParam
      layer e msg base c fuel) (LocalSpec hs C)) := by
  rw [findCodeword_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
    (liftComp_pure_ro (C := C)) (liftComp_bind_ro (C := C))]
  have hl : (fun x => liftComp ((roTsig prims).lanes x) (LocalSpec hs C)) = prims.hash.lanes :=
    funext fun x => (liftStreams_lanes prims x).symm
  rw [hl, ← (GameCount.lanesAgree_signLanes prims).findCodeword_eq]
  exact onlySign_findCodeword_of prims _ (GameCount.onlySign_signLanes prims) _ _ _ _ _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The path of a kept top tree calls `H` only off the setup cells. -/
theorem onlySign_heldPath (publicParam : PublicParam) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    GameCount.OnlySign prims (liftComp (heldPath (roTsig prims) publicParam held b)
      (LocalSpec hs C)) := by
  rw [heldPath_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
    (liftComp_pure_ro (C := C)) (liftComp_bind_ro (C := C)), mapHash_liftComp_roTsig,
    GameCount.onlySign_iff, ← heldPath_withLanes (GameCount.lanesAgree_signLanes prims),
    ← GameCount.mapHash_onlyHash, ← heldPath_map_monad
      (m := GameCount.Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims))
      GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact GameCount.allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A layer root of the signing side calls `H` only off the setup cells. -/
theorem onlySign_layerRoot (publicParam : PublicParam) (layer : Layer) (e : ℕ)
    (msg : Array UInt64) (sig : LayerSignature) :
    GameCount.OnlySign prims (liftComp (layerRoot (roTsig prims).lanes publicParam layer e msg sig)
      (LocalSpec hs C)) := by
  rw [layerRoot_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
    (liftComp_pure_ro (C := C)) (liftComp_bind_ro (C := C))]
  have hl : (fun x => liftComp ((roTsig prims).lanes x) (LocalSpec hs C)) = prims.hash.lanes :=
    funext fun x => (liftStreams_lanes prims x).symm
  rw [hl, ← (GameCount.lanesAgree_signLanes prims).layerRoot_eq]
  exact onlySign_layerRoot_of prims _ (GameCount.onlySign_signLanes prims) _ _ _ _ _

variable {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A lifted step with calls of `H` off the setup cells makes no call of the class `prssSetup`. -/
theorem stepLift_quiet {β : Type} (X : OracleComp (RoSpec hs C) β)
    (hX : GameCount.OnlySign prims (liftComp X (LocalSpec hs C))) :
    StateBound prims .prssSetup (stepLift (E := E) (G := RealSpec) X) 0 :=
  StateBound.lift_zero prims (ClassBound.localStep_zero
    (noCall_of_onlySign prims (c := .prssSetup) (by decide) hX))

end Steps

/-! ## The calls of the class of one operator in a bottom run -/

section Operator

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem batchesWith_classBound (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C)
    (jobs : List Job) :
    StateBound prims .prssSetup (batchesWith prims K circuits settings i keys prss jobs) 0 := by
  unfold batchesWith
  refine StateBound.bind_zero' prims ((StateBound.mapM _ 0 (fun batch => ?_) _).mono (by simp))
    fun _ => StateBound.pure _
  unfold realBatch
  refine StateBound.zero_bind prims StateBound.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine StateBound.zero_bind prims (StateBound.lift_zero prims ((ClassBound.mapM _ 0
    (fun job => ?_) _).mono (by simp))) fun inputs => ?_
  · have h := inputShares_bound (E := E) prims ⟨i, keys, prss⟩ (c := .prssSetup) (by decide) job
    simp only [signHash, inputShares_withLanes] at h
    exact h
  have h := fun s => runJobs_bound prims K ⟨i, keys, prss⟩ (c := .prssSetup) (by decide)
    (by decide) settings.mode (jobs := batch.map (circuits keys.publicParam ·.kind)) inputs s
  simp only [realRunBuildingBlocks_withLanes] at h
  refine StateBound.bind_zero' prims (StateBound.lift ((h _).mono
    (by simp [digestCost, copyCost]))) fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact StateBound.bind_zero prims (StateBound.set _) fun _ => StateBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem firstAfter_classBound (i : C.Party) (keys : Tsig.Keys C) (b : Fin (2 ^ LAYER_HEIGHT))
    (prss : PrssKeys C) :
    StateBound prims .prssSetup (firstAfter prims K circuits settings i keys b prss) 0 := by
  unfold firstAfter
  refine StateBound.zero_bind prims (batchesWith_classBound prims K circuits settings i keys prss _)
    fun o => ?_
  rcases o with _ | outputs
  · exact StateBound.pure _
  dsimp only
  have h1 := onlySign_treeRoot prims keys.publicParam .bottom (unsignedOf outputs).ends b.val
  generalize Tsig.treeRoot (roTsig prims) keys.publicParam .bottom (unsignedOf outputs).ends
    b.val = node at h1 ⊢
  refine StateBound.zero_bind prims (stepLift_quiet prims node h1) fun root => ?_
  have h2 := onlySign_lanes_thInput prims keys.publicParam (.rnd .top (topKey b))
    ((bottomOpened outputs).2.2.toArray ++ root.toArray)
  generalize (roTsig prims).lanes (thInput keys.publicParam (.rnd .top (topKey b))
    ((bottomOpened outputs).2.2.toArray ++ root.toArray)) = call at h2 ⊢
  refine StateBound.zero_bind prims (stepLift_quiet prims call h2) fun lanes => ?_
  have h3 := onlySign_findCodeword prims keys.publicParam .top (topKey b) root.toArray
    (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS
  generalize Internal.findCodeword (roTsig prims).lanes keys.publicParam .top (topKey b)
    root.toArray (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS = search at h3 ⊢
  refine StateBound.zero_bind prims (stepLift_quiet prims search h3) fun g => ?_
  rcases g with _ | ⟨randomizer, x⟩
  · exact StateBound.pure _
  · exact StateBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem secondAfter_classBound (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (prss : PrssKeys C) :
    StateBound prims .prssSetup (secondAfter prims K circuits settings i keys held b x prss) 0 := by
  unfold secondAfter
  refine StateBound.zero_bind prims (batchesWith_classBound prims K circuits settings i keys prss _)
    fun o => ?_
  rcases o with _ | values
  · exact StateBound.pure _
  dsimp only
  refine StateBound.zero_bind prims (stepLift_quiet prims _ (onlySign_heldPath prims _ _ _))
    fun path => ?_
  refine StateBound.zero_bind prims (stepLift_quiet prims _ (onlySign_layerRoot prims _ _ _ _ _))
    fun topRoot => ?_
  split_ifs
  · exact StateBound.pure _
  · exact StateBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head of a bottom run makes the calls of the class of one PRSS setup. -/
theorem headWith_classBound (D : C.Coalition) (fresh : Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    PBound (InClass prims .prssSetup) (headWith prims K circuits settings D fresh i operator b)
      (4 * C.n + termCount C) := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  unfold headWith
  split
  · refine (PBound.bind (prssSetup_classBound prims i) (m := 0) fun prss => ?_).mono
      (Nat.add_zero _).le
    refine (PBound.bind (m := 0) (PBound.of_class prims hp
      (firstAfter_classBound prims K circuits settings _ _ _ _ _)) fun p => ?_).mono
        (Nat.zero_add _).le
    rcases p with ⟨_ | x, st⟩
    · exact isQueryBoundP_pure _ _ _
    · exact PBound.pure _
  · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The tail of a bottom run makes the calls of the class of one PRSS setup. -/
theorem bottomTail_classBound [Fintype E] [DecidableEq E] (i : C.Party)
    (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (r : (List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) × (ℕ × ℕ)) :
    PBound (InClass prims .prssSetup) (CheckTiming.bottomTail prims K circuits settings i operator b r)
      (4 * C.n + termCount C) := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  unfold CheckTiming.bottomTail
  split
  · refine (PBound.bind (m := 0) ?_ fun p => ?_).mono (Nat.add_zero _).le
    · unfold CheckTiming.secondPart
      refine PState.bind_le (ceremonyRun_pbound K circuits settings prims hp _
        (prssSetup_classBound prims) i _ _) (m := 0) (fun o => ?_) (Nat.add_zero _).le _
      rcases o with _ | values
      · exact PState.pure _
      dsimp only
      refine PState.of_class prims hp ?_
      refine StateBound.zero_bind prims (stepLift_quiet prims _ (onlySign_heldPath prims _ _ _))
        fun path => ?_
      refine StateBound.zero_bind prims
        (stepLift_quiet prims _ (onlySign_layerRoot prims _ _ _ _ _)) fun topRoot => ?_
      split_ifs
      · exact StateBound.pure _
      · exact StateBound.pure _
    · rcases p with ⟨_ | out, st⟩
      · exact isQueryBoundP_pure _ _ _
      · exact PBound.pure _
  · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of a bottom run after its first setup makes the calls of the class of one PRSS
setup. -/
theorem afterFirstSetup_classBound [Fintype E] [DecidableEq E] (i : C.Party)
    (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) (out : Option (Tsig.Keys C)) :
    PBound (InClass prims .prssSetup) (afterFirstSetup prims K circuits settings i operator b out)
      (4 * C.n + termCount C) := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  unfold afterFirstSetup
  split
  · refine (PBound.bind (n := 0) (PBound.of_class prims hp
      (firstAfter_classBound prims K circuits settings _ _ _ _ _)) fun p => ?_).mono
        (Nat.zero_add _).le
    rcases p with ⟨_ | x, st⟩
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · exact bottomTail_classBound prims K circuits settings i operator b _
  · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of a bottom run after its second setup makes no call of the class. -/
theorem afterSecondSetup_classBound [Fintype E] [DecidableEq E] (i : C.Party)
    (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) (head : Option HeadOut)
    (out : Option (Tsig.Keys C)) :
    PBound (InClass prims .prssSetup)
      (afterSecondSetup prims K circuits settings i operator b head out) 0 := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  unfold afterSecondSetup
  split
  · refine (PBound.bind (n := 0) (PBound.of_class prims hp
      (secondAfter_classBound prims K circuits settings _ _ _ _ _ _ _)) fun p => ?_).mono
        (Nat.zero_add _).le
    rcases p with ⟨_ | x, st⟩
    · exact isQueryBoundP_pure _ _ _
    · exact PBound.pure _
  · exact isQueryBoundP_pure _ _ _

end Operator

/-! ## The calls of the class in the parts of the game around a bottom slot -/

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The budget of the bottom runs that remain is the cost of the bottom runs that remain, when
each tree has at most `runLimit` runs. -/
theorem remaining_bottomCost_eq (step : ℕ) (runs : Tree → ℕ) (hle : ∀ t, runs t ≤ runLimit) :
    remaining runLimit (bottomCost (C := C) circuits settings step) runs =
      (runLimit * 2 ^ LAYER_HEIGHT - bottomRuns runs) *
        ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) := by
  unfold remaining bottomRuns
  simp only [bottomCost, Nat.mul_zero, Nat.zero_add]
  rw [← Finset.sum_mul, Finset.sum_tsub_distrib _ fun b _ => hle _]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The program of an operator in a bottom run starts with its first PRSS setup, or fails at once
without keys or top tree. -/
theorem slotProgram_bottom_split (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C))
    (i : C.Party) (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∃ k : PrssKeys C → PartyM (RoSpec hs C) C E RealSpec TreeOutput,
      slotProgram prims K circuits settings D fresh i operator (.bottom b) =
        (match operator.keys, operator.top with
          | some _, some _ => prssSetup prims.hash i
          | _, _ => failure) >>= k := by
  rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
  · exact ⟨fun _ => failure, by simp only [slotProgram, hk, failure_bind]⟩
  · exact ⟨fun _ => failure, by simp only [slotProgram, hk, failure_bind]⟩
  · exact ⟨fun _ => failure, by simp only [slotProgram, hk, ht, failure_bind]⟩
  · simp only [slotProgram, hk, ht, slotTree, ceremonyOutput, slotCeremony, StateT.run'_eq,
      StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_map, map_bind,
      bind_assoc, pure_bind]
    exact ⟨_, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A run of `tree` whose phase is a phase of programs with at most `R` calls of the class each,
for each choice of fresh keys. -/
theorem fixedTreeRun_adds_of (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (tree : Tree) (s : RealState C net.State) (R : ℕ)
    (hphase : ∀ fresh : ℕ → Option (FreshKeys C),
      ∃ prog : C.Party → PartyM (RoSpec hs C) C E RealSpec TreeOutput,
      (∀ i, PBound (InClass prims .prssSetup) (prog i) R) ∧
      executePhase worldRoles D net (treeFuel circuits settings) s.adversary
          (fun i => slotProgram prims K circuits settings D fresh i (s.operators i) tree) =
        executePhase worldRoles D net (treeFuel circuits settings) s.adversary prog) :
    IsQueryBoundP ((fixedTreeRun prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net tree).run s)
      (Adds prims .prssSetup) ((treeFuel circuits settings + 1) * step + C.n * R) := by
  unfold fixedTreeRun
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set]
  refine (isQueryBoundP_bind (n := 0) (free_prob_adds prims _ _) fun fresh _ => ?_).mono
    (Nat.zero_add _).le
  obtain ⟨prog, hprog, e⟩ := hphase fun c => fresh.getD c none
  rw [e]
  refine (isQueryBoundP_bind (phase_adds prims D net step hround _ _ _ _ hprog) (m := step)
    fun r _ => ?_).mono (by rw [Nat.add_one_mul]; omega)
  refine (isQueryBoundP_bind (n := 0) (m := step) (wrongOutput_adds prims D _ tree r.2)
    fun b _ => ?_).mono (Nat.zero_add _).le
  refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_adds prims .prssSetup (by decide) D
    net step hround _ _ fun j q hq => ?_) fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl
  obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
  exact isVote_treeVote prims tree o q ho

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A run of a bottom tree with an honest operator without keys or top tree makes the calls of
the class of one PRSS setup at each operator. The operators stop at the first round of the
setup. -/
theorem deadRun_adds (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (hdead : ¬ AliveAtStart D s) :
    IsQueryBoundP ((fixedTreeRun prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net (.bottom b)).run s)
      (Adds prims .prssSetup) ((treeFuel circuits settings + 1) * step + setupClassCalls C) := by
  obtain ⟨i₀, hi₀, hd₀⟩ : ∃ i, i ∉ D.1 ∧
      ¬ ((s.operators i).keys.isSome ∧ (s.operators i).top.isSome) := by
    unfold AliveAtStart at hdead
    push Not at hdead
    obtain ⟨i, hi, h⟩ := hdead
    exact ⟨i, hi, fun h' => absurd (h h'.1) (by simp [h'.2])⟩
  let X : C.Party → PartyM (RoSpec hs C) C E RealSpec (PrssKeys C) := fun i =>
    match (s.operators i).keys, (s.operators i).top with
    | some _, some _ => prssSetup prims.hash i
    | _, _ => failure
  have hX₀ : X i₀ = failure := by
    simp only [X]
    rcases hk : (s.operators i₀).keys with _ | keys <;>
      rcases ht : (s.operators i₀).top with _ | top
    all_goals first | rfl | simp [hk, ht] at hd₀
  refine fixedTreeRun_adds_of prims K circuits settings runLimit j D net step hround _ s
    (4 * C.n + termCount C) fun fresh => ⟨fun i => X i >>= fun _ => failure, fun i => ?_, ?_⟩
  · refine (PBound.bind (m := 0) ?_ fun _ => isQueryBoundP_pure _ _ _).mono (Nat.add_zero _).le
    simp only [X]
    split
    · exact prssSetup_classBound prims i
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · choose k hk using fun i =>
      slotProgram_bottom_split prims K circuits settings D fresh i (s.operators i) b
    rw [executePhase_congr_honest D net _ _ _ _ fun i _ => hk i]
    refine executePhase_dead_congr D net _ _ X _ _ i₀ hi₀ hX₀ fun i _ => ?_
    simp only [X]
    split
    · exact startsWithRound_prssSetup prims i
    · exact startsWithRound_failure

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The rest of `forge` with the oracles of hybrid `j` from a state `s` makes at most its calls of
the class and the budget of the bottom runs that remain. -/
theorem signingImpl_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) (n : ℕ)
    (h : IsQueryBoundP oa (LiftedForgeIn prims .prssSetup) n) (s : RealState C A.net.State) :
    IsQueryBoundP ((simulateQ (signingImpl prims K circuits settings runLimit j D A) oa).run s)
      (Adds prims .prssSetup)
      (n * 1 + remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) := by
  refine simulateQ_pot _ (LiftedForgeIn prims .prssSetup) (Adds prims .prssSetup)
    (fun s : RealState C A.net.State =>
      remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) 1 ?_ oa n h s
  intro t s'
  rcases t with t | q | q
  · simp only [signingImpl, fixedForgeImpl]
    rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
      OracleComp.lift (OracleSpec.query t) from rfl]
    exact forger_step prims (fun s => remaining runLimit
      (bottomCost (C := C) circuits settings step) s.runs) t s'
  · simp only [LiftedForgeIn, ↓reduceIte, signingImpl, fixedForgeImpl]
    exact fixedOracles_step prims K circuits settings runLimit j D A.net step hround q s'
  · simp only [LiftedForgeIn, ↓reduceIte, signingImpl, fixedForgeImpl]
    rcases q with _ | state
    · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
      change r ∈ support (pure (s'.adversary, s') :
        OracleComp (WorldSpec (RoSpec hs C)) _) at hr
      obtain rfl : r = (s'.adversary, s') := hr
      exact le_rfl
    · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
      change r ∈ support (pure (PUnit.unit, { s' with adversary := state }) :
        OracleComp (WorldSpec (RoSpec hs C)) _) at hr
      obtain rfl : r = (PUnit.unit, { s' with adversary := state }) := hr
      exact le_rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A bound of a continuation of `forge` in its own spec is a bound in the lifted spec. -/
theorem liftedForgeIn_of_local {σ : Type}
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec σ)) Tsig.Forgery)
    (n : ℕ) (h : IsQueryBoundP oa (LocalForgeInClass prims .prssSetup) n) :
    IsQueryBoundP oa (LiftedForgeIn prims .prssSetup) n :=
  h.of_imp fun t ht => by
    rcases t with t | t
    · exact ht
    · exact ht.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The game after the run of a pause, from the state `s` after the run, makes at most the calls
of the rest of `forge` and the budget of the bottom runs that remain. -/
theorem resumeAfter_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (p : BottomPause hs C A.net.State)
    (hnext : ∀ a, IsQueryBoundP (p.next a) (LocalForgeInClass prims .prssSetup) forge)
    (s : RealState C A.net.State) :
    IsQueryBoundP (resumeAfter prims K circuits settings runLimit j D A p s) (Adds prims .prssSetup)
      (forge + remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) := by
  unfold resumeAfter
  obtain ⟨hb, hs⟩ := requestRest_adds prims D p.b s
  refine (isQueryBoundP_bind (n := 0)
    (m := forge + remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) hb
    fun r hr => ?_).mono (Nat.zero_add _).le
  obtain ⟨answer, s'⟩ := r
  obtain rfl : s' = s := hs _ hr
  refine (isQueryBoundP_bind (signingImpl_adds prims K circuits settings runLimit (j + 1) D A step
    hround _ forge (liftedForgeIn_of_local prims _ _ (hnext answer)) s') (m := 0)
      fun q _ => ?_).mono (by omega)
  obtain ⟨forgery, s''⟩ := q
  exact isQueryBoundP_bind (n := 0) (m := 0) (by
    rw [worldRoles_honest]
    exact free_noAdds prims (c := .prssSetup) (by decide) (onlySign_checkHeld prims D _ _ _))
    fun _ _ => isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The head of a bottom run and one setup fit in the fuel of a run, for each parameter. -/
theorem headRounds_add_le (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT)) :
    CheckTiming.firstRounds circuits settings parameter (.bottom b) + setupRounds ≤
      treeFuel circuits settings := by
  have h := bottomRounds_le circuits settings parameter b (Vector.replicate V (digit 0))
  rw [CheckTiming.firstRounds, CheckTiming.firstJobs, ← CheckTiming.batchesRounds_eq]
  unfold Fuel.batchesRounds treeFuel
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The pause makes, for the second setup, the calls of the first setup and the head of the
run. -/
theorem pauseAt_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (p : BottomPause hs C A.net.State) :
    IsQueryBoundP (pauseAt prims K circuits settings runLimit j D A p) (Adds prims .prssSetup)
      (slotParity runLimit j * ((treeFuel circuits settings + 1) * step + setupClassCalls C)) := by
  unfold pauseAt
  split_ifs with halive hc
  all_goals try exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · have h1 : slotParity runLimit j = 1 := by
      unfold slotParity at hc ⊢
      omega
    rw [h1, one_mul]
    refine (isQueryBoundP_bind (n := 0) (free_prob_adds prims _ _) fun fresh _ => ?_).mono
      (Nat.zero_add _).le
    refine (isQueryBoundP_bind (phase_adds prims D A.net step hround _ _ _ _ fun i =>
      headWith_classBound prims K circuits settings D _ i _ p.b) (m := 0) fun r _ => ?_).mono ?_
    · obtain ⟨adversary, heads⟩ := r
      dsimp only
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · have := headRounds_add_le circuits settings (stateParameter D p.state) p.b
      have hle : headRounds circuits settings D p * step ≤ (treeFuel circuits settings + 1) * step :=
        Nat.mul_le_mul_right _ (by unfold headRounds; omega)
      simp only [setupClassCalls]
      omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The game after the run of a pause from a state with one more run of the tree of the pause. -/
theorem resumeRun_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (p : BottomPause hs C A.net.State) (hp : PauseInRange prims runLimit forge j p)
    (s : RealState C A.net.State)
    (hs : s.runs = Function.update p.state.runs (.bottom p.b) (p.state.runs (.bottom p.b) + 1)) :
    IsQueryBoundP (resumeAfter prims K circuits settings runLimit j D A p s) (Adds prims .prssSetup)
      (forge + (runLimit * 2 ^ LAYER_HEIGHT - (bottomRuns p.state.runs + 1)) *
        ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)) := by
  obtain ⟨_, hle, hlt, hnext⟩ := hp
  refine (resumeAfter_adds prims K circuits settings runLimit j D A step forge hround p hnext
    s).mono (le_of_eq ?_)
  rw [remaining_bottomCost_eq circuits settings runLimit step _ fun t => ?_, hs, bottomRuns_update]
  rw [hs]
  by_cases ht : t = .bottom p.b
  · subst ht
    simp only [Function.update_self]
    omega
  · rw [Function.update_of_ne ht]
    exact hle t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- Under the guard the pause belongs to bottom run `(j - runLimit) / 2`. -/
theorem bottomRuns_of_pauseInRange {σ : Type} (forge j : ℕ) (p : BottomPause hs C σ)
    (hp : PauseInRange prims runLimit forge j p) : bottomRuns p.state.runs = (j - runLimit) / 2 := by
  have h := hp.1
  rw [fixedSlot_bottom_eq] at h
  unfold slotParity at h
  omega

/-- The arithmetic of the distinguisher of a bottom slot. -/
theorem bottomRest_arith (a x y forge N k k' c : ℕ) (hk : k = k') (ha : a ≤ x + y) :
    a + (forge + (N - (k + 1)) * c) ≤ forge + x + y + (N - k' - 1) * c := by
  subst hk
  rw [Nat.sub_sub]
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A phase of the run of a pause, the end of the run with its vote and the game after it. -/
theorem phaseRest_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (p : BottomPause hs C A.net.State) (hp : PauseInRange prims runLimit forge j p)
    (X : OracleComp (WorldSpec (RoSpec hs C)) (A.net.State × (C.Party → Option TreeOutput)))
    (n : ℕ) (hX : IsQueryBoundP X (Adds prims .prssSetup) n) :
    IsQueryBoundP (X >>= fun r => finishRun prims D A.net p r >>= fun s =>
        resumeAfter prims K circuits settings runLimit j D A p s)
      (Adds prims .prssSetup)
      (n + step + (forge + (runLimit * 2 ^ LAYER_HEIGHT - (bottomRuns p.state.runs + 1)) *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C))) := by
  refine (isQueryBoundP_bind hX fun r _ => ?_).mono (Nat.add_assoc _ _ _).ge
  unfold finishRun
  simp only [bind_assoc, pure_bind]
  refine (isQueryBoundP_bind (n := 0) (wrongOutput_adds prims D _ (.bottom p.b) r.2)
    fun bad _ => ?_).mono (Nat.zero_add _).le
  refine isQueryBoundP_bind (voteRound_adds prims .prssSetup (by decide) D A.net step hround _ _
    fun j q hq => ?_) fun v _ => ?_
  · obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
    exact isVote_treeVote prims _ o q ho
  exact resumeRun_adds prims K circuits settings runLimit j D A step forge hround p hp _ rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A dead run of a pause in hybrid `h` and the game after it. -/
theorem deadRest_adds (h j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (p : BottomPause hs C A.net.State) (hp : PauseInRange prims runLimit forge j p)
    (hdead : ¬ AliveAtStart D p.state) :
    IsQueryBoundP ((fixedTreeRun prims K circuits settings runLimit h
        (wrongOutput prims.hash.toHash D) D A.net (.bottom p.b)).run p.state >>=
        fun x => resumeAfter prims K circuits settings runLimit j D A p x.2)
      (Adds prims .prssSetup)
      ((treeFuel circuits settings + 1) * step + setupClassCalls C +
        (forge + (runLimit * 2 ^ LAYER_HEIGHT - (bottomRuns p.state.runs + 1)) *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C))) := by
  refine isQueryBoundP_bind (deadRun_adds prims K circuits settings runLimit h D A.net step hround
    p.b p.state hdead) fun r hr => ?_
  exact resumeRun_adds prims K circuits settings runLimit j D A step forge hround p hp r.2
    (fixedTreeRun_runs prims K circuits settings runLimit h D A.net _ p.state _ hr)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The game after a bottom slot, under the guard. -/
theorem bottomRest_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (place : BottomPlace hs C A.net.State) (hg : PlaceGuard prims runLimit forge j D place)
    (out : C.Party → Option (Tsig.Keys C)) :
    IsQueryBoundP (bottomRest prims K circuits settings runLimit j D A place out)
      (Adds prims .prssSetup)
      (forge + (treeFuel circuits settings + 1) * step + setupClassCalls C +
        (runLimit * 2 ^ LAYER_HEIGHT - (j - runLimit) / 2 - 1) *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)) := by
  cases place with
  | finished => exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  | dead p =>
    have hp : PauseInRange prims runLimit forge j p := hg.1
    have hdead : ¬ AliveAtStart D p.state := hg.2
    simp only [bottomRest]
    generalize j + 1 = J
    exact (deadRest_adds prims K circuits settings runLimit J j D A step forge hround p hp
      hdead).mono (bottomRest_arith _ _ _ _ _ _ _ _
        (bottomRuns_of_pauseInRange prims runLimit forge j p hp) le_rfl)
  | live p adversary heads =>
    have hp : PauseInRange prims runLimit forge j p := hg
    simp only [bottomRest]
    split_ifs
    · refine (phaseRest_adds prims K circuits settings runLimit j D A step forge hround p hp _ _
        (phase_adds prims D A.net step hround _ _ _ _ fun i =>
          afterFirstSetup_classBound prims K circuits settings i _ p.b _)).mono
        (bottomRest_arith _ _ _ _ _ _ _ _
          (bottomRuns_of_pauseInRange prims runLimit forge j p hp) ?_)
      have : (treeFuel circuits settings - setupRounds) * step + step ≤
          (treeFuel circuits settings + 1) * step := by
        rw [Nat.add_one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      simp only [setupClassCalls]
      omega
    · refine (phaseRest_adds prims K circuits settings runLimit j D A step forge hround p hp _ _
        (phase_adds prims D A.net step hround _ _ _ _ fun i =>
          afterSecondSetup_classBound prims K circuits settings i _ p.b _ _)).mono
        (bottomRest_arith _ _ _ _ _ _ _ _
          (bottomRuns_of_pauseInRange prims runLimit forge j p hp) ?_)
      have : (treeFuel circuits settings - headRounds circuits settings D p - setupRounds) * step +
          step ≤ (treeFuel circuits settings + 1) * step := by
        rw [Nat.add_one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      omega
  | skip p adversary heads =>
    have hp : PauseInRange prims runLimit forge j p := hg
    simp only [bottomRest]
    refine (phaseRest_adds prims K circuits settings runLimit j D A step forge hround p hp _ _
      (phase_adds prims D A.net step hround _ _ _ (4 * C.n + termCount C) fun i => ?_)).mono
      (bottomRest_arith _ _ _ _ _ _ _ _
        (bottomRuns_of_pauseInRange prims runLimit forge j p hp) ?_)
    · rcases heads i with _ | x
      · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
      · exact bottomTail_classBound prims K circuits settings i _ p.b x
    · have : (treeFuel circuits settings - headRounds circuits settings D p) * step + step ≤
          (treeFuel circuits settings + 1) * step := by
        rw [Nat.add_one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      simp only [setupClassCalls]
      omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A step with a potential that is `0` at the runs `s.runs` and `2` elsewhere keeps the runs. -/
theorem keep_of_step {σ β : Type} (s : RealState C σ) (e : ℕ) (he : e ≤ 1)
    (X : OracleComp (WorldSpec (RoSpec hs C)) (β × RealState C σ))
    (h : ∃ d, d ≤ (fun s' : RealState C σ => if s'.runs = s.runs then 0 else 2) s + e ∧
      IsQueryBoundP X (Adds prims .prssSetup) d ∧
      ∀ r ∈ support X, (fun s' : RealState C σ => if s'.runs = s.runs then 0 else 2) r.2 + d ≤
        (fun s' : RealState C σ => if s'.runs = s.runs then 0 else 2) s + e) :
    IsQueryBoundP X (Adds prims .prssSetup) e ∧ ∀ r ∈ support X, r.2.runs = s.runs := by
  obtain ⟨d, hd, hb, hs⟩ := h
  simp only [↓reduceIte, Nat.zero_add] at hd hs
  refine ⟨hb.mono hd, fun r hr => ?_⟩
  by_contra hne
  have := hs r hr
  simp only [hne, ↓reduceIte] at this
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A call of `forge` that is not a request of a tree, with the oracles of hybrid `j`, makes its
call of the class and keeps the runs. -/
theorem signingImpl_quiet (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (ht : ∀ b, t ≠ .inr (.inl (.tree b))) (s : RealState C A.net.State) :
    IsQueryBoundP ((signingImpl prims K circuits settings runLimit j D A t).run s)
        (Adds prims .prssSetup) (if LiftedForgeIn prims .prssSetup t then 1 else 0) ∧
      ∀ r ∈ support ((signingImpl prims K circuits settings runLimit j D A t).run s),
        r.2.runs = s.runs := by
  rcases t with t | q | q
  · simp only [signingImpl, fixedForgeImpl]
    rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
      OracleComp.lift (OracleSpec.query t) from rfl]
    exact keep_of_step prims s _ (by split_ifs <;> simp) _
      (forger_step prims (fun s' => if s'.runs = s.runs then 0 else 2) t s)
  · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · refine ⟨isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
      change r ∈ support (pure (none, s) : OracleComp (WorldSpec (RoSpec hs C)) _) at hr
      obtain rfl : r = (none, s) := hr
      rfl
    · exact absurd rfl (ht b)
    · simp only [signingImpl, fixedForgeImpl, fixedOracles, LiftedForgeIn, ↓reduceIte]
      exact signRequest_quiet prims D i e (.round1 i J e message) s
    · simp only [signingImpl, fixedForgeImpl, fixedOracles, LiftedForgeIn, ↓reduceIte]
      exact signRequest_quiet prims D i e (.round2 i J e message parts) s
  · simp only [signingImpl, fixedForgeImpl, LiftedForgeIn, ↓reduceIte]
    rcases q with _ | state
    · refine ⟨isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
      change r ∈ support (pure (s.adversary, s) : OracleComp (WorldSpec (RoSpec hs C)) _) at hr
      obtain rfl : r = (s.adversary, s) := hr
      rfl
    · refine ⟨isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
      change r ∈ support (pure (PUnit.unit, { s with adversary := state }) :
        OracleComp (WorldSpec (RoSpec hs C)) _) at hr
      obtain rfl : r = (PUnit.unit, { s with adversary := state }) := hr
      rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A request of bottom tree `b` before the run of slot `j` takes one bottom run from the budget of
the `k` bottom runs before that run. -/
theorem fixedTreeRequest_walk (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (k : ℕ)
    (hk : mayRun runLimit D s (.bottom b) → bottomRuns s.runs < k) :
    ∃ d, d ≤ (k - bottomRuns s.runs) *
        ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) ∧
      IsQueryBoundP ((fixedTreeRequest prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net b).run s) (Adds prims .prssSetup) d ∧
      ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net b).run s),
        (bottomRuns s.runs ≤ k → bottomRuns r.2.runs ≤ k) ∧
        d + (k - bottomRuns r.2.runs) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) ≤
          (k - bottomRuns s.runs) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) := by
  unfold fixedTreeRequest
  rw [StateT.run_bind]
  by_cases hm : mayRun runLimit D s (.bottom b)
  · have hlt := hk hm
    refine ⟨(treeFuel circuits settings + 1) * step + 2 * setupClassCalls C, ?_, ?_, ?_⟩
    · have e : k - bottomRuns s.runs = (k - (bottomRuns s.runs + 1)) + 1 := by omega
      rw [e, Nat.add_one_mul (k - (bottomRuns s.runs + 1))]
      omega
    · have hrun := fixedTreeRun_adds prims K circuits settings runLimit j D net step hround
        (.bottom b) s
      simp only [treeSetups] at hrun
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte]
      rw [bind_assoc]
      refine (isQueryBoundP_bind hrun (m := 0) fun r _ => ?_).mono (by simp)
      simp only [StateT.run_pure, pure_bind]
      exact (requestRest_adds prims D b r.2).1
    · intro r hr
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        bind_assoc, StateT.run_pure, mem_support_bind_iff] at hr
      obtain ⟨x, hx, hy⟩ := hr
      rw [(requestRest_adds prims D b x.2).2 r hy,
        fixedTreeRun_runs prims K circuits settings runLimit j D net _ s x hx, bottomRuns_update]
      refine ⟨fun _ => by omega, ?_⟩
      have e : k - bottomRuns s.runs = (k - (bottomRuns s.runs + 1)) + 1 := by omega
      rw [e, Nat.add_one_mul (k - (bottomRuns s.runs + 1))]
      omega
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        StateT.run_pure]
      exact (requestRest_adds prims D b s).1
    · intro r hr
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        StateT.run_pure] at hr
      rw [(requestRest_adds prims D b s).2 r hr]
      exact ⟨id, by omega⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The walk of `forge` up to the request of the run of slot `j`. The bottom runs before it are at
most `(j - runLimit) / 2`, and the pause adds the head of the run for the second setup. -/
theorem forgeWalk_adds (j : ℕ) (hj : runLimit ≤ j) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    ∀ n, IsQueryBoundP oa (LiftedForgeIn prims .prssSetup) n → ∀ (s : RealState C A.net.State),
      bottomRuns s.runs ≤ (j - runLimit) / 2 →
      IsQueryBoundP ((forgeWalk prims K circuits settings runLimit j D A out oa).run s)
        (Adds prims .prssSetup)
        (n + ((j - runLimit) / 2 - bottomRuns s.runs) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) +
          slotParity runLimit j * ((treeFuel circuits settings + 1) * step + setupClassCalls C)) := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    intro n _ s _
    change IsQueryBoundP ((forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.pure forgery)).run s) _ _
    simp only [forgeWalk, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      StateT.run_pure, bind_assoc]
    exact (isQueryBoundP_bind (n := 0) (m := 0) (by
      rw [worldRoles_honest]
      exact free_noAdds prims (c := .prssSetup) (by decide) (onlySign_checkHeld prims D _ _ _))
      fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  | query_bind t next ih =>
    intro n hn s hs
    rw [isQueryBoundP_query_bind_iff] at hn
    obtain ⟨hn0, hnext⟩ := hn
    change IsQueryBoundP ((forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.liftBind t next)).run s) _ _
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      have hQ : ¬ LiftedForgeIn prims .prssSetup (σ := A.net.State) (.inr (.inl (.tree b))) :=
        fun h => h
      simp only [hQ, ↓reduceIte] at hnext
      simp only [forgeWalk, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs with hc
      · simp only [StateT.run_lift]
        exact (isQueryBoundP_bind (pauseAt_adds prims K circuits settings runLimit j D A step
          hround _) (m := 0) fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
      · have hk : mayRun runLimit D s (.bottom b) → bottomRuns s.runs < (j - runLimit) / 2 := by
          intro hm
          have hne : fixedSlot runLimit s.runs (.bottom b) + slotParity runLimit j ≠ j :=
            fun h => hc ⟨hm, h⟩
          rw [fixedSlot_bottom_eq] at hne
          unfold slotParity at hne
          omega
        obtain ⟨d, hd, hb, hsupp⟩ := fixedTreeRequest_walk prims K circuits settings runLimit j D
          A.net step hround b s ((j - runLimit) / 2) hk
        simp only [signingImpl, fixedForgeImpl, fixedOracles]
        refine (isQueryBoundP_bind hb (m := n + ((j - runLimit) / 2 - bottomRuns s.runs) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) - d +
              slotParity runLimit j * ((treeFuel circuits settings + 1) * step +
                setupClassCalls C)) fun y hy => ?_).mono ?_
        · obtain ⟨hle, hcost⟩ := hsupp y hy
          exact (ih y.1 n (hnext y.1) y.2 (hle hs)).mono (by omega)
        · omega
    · have hstep : IsQueryBoundP ((signingImpl prims K circuits settings runLimit j D A t >>=
          fun a => forgeWalk prims K circuits settings runLimit j D A out (next a)).run s)
          (Adds prims .prssSetup)
          (n + ((j - runLimit) / 2 - bottomRuns s.runs) *
              ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) +
            slotParity runLimit j * ((treeFuel circuits settings + 1) * step +
              setupClassCalls C)) := by
        obtain ⟨hb, hkeep⟩ := signingImpl_quiet prims K circuits settings runLimit j D A t
          (fun b h => ht ⟨b, h⟩) s
        rw [StateT.run_bind]
        refine (isQueryBoundP_bind hb (m := (if LiftedForgeIn prims .prssSetup t then n - 1
            else n) + ((j - runLimit) / 2 - bottomRuns s.runs) *
              ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) +
            slotParity runLimit j * ((treeFuel circuits settings + 1) * step +
              setupClassCalls C)) fun r hr => ?_).mono ?_
        · have e := hkeep r hr
          refine (ih r.1 _ (hnext r.1) r.2 (e ▸ hs)).mono ?_
          rw [e]
        · by_cases hq : LiftedForgeIn prims .prssSetup (σ := A.net.State) t
          · simp only [hq, ↓reduceIte, not_true_eq_false, false_or] at hn0 ⊢
            omega
          · simp only [hq, ↓reduceIte]
            omega
      rcases t with u | (q | q)
      · simpa only [forgeWalk] using hstep
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · simpa only [forgeWalk] using hstep
        · exact absurd ⟨b, rfl⟩ ht
        · simpa only [forgeWalk] using hstep
        · simpa only [forgeWalk] using hstep
      · simpa only [forgeWalk] using hstep

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem bottomRuns_update_top (runs : Tree → ℕ) (v : ℕ) :
    bottomRuns (Function.update runs .top v) = bottomRuns runs := by
  unfold bottomRuns
  exact Finset.sum_congr rfl fun b _ => Function.update_of_ne (by simp) _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The top runs keep the bottom runs. -/
theorem fixedTreeRuns_top_bottomRuns (j : ℕ) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    ∀ (m : ℕ) (s : RealState C net.State),
      ∀ r ∈ support ((fixedTreeRuns prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net .top m).run s),
        bottomRuns r.2.runs = bottomRuns s.runs
  | 0, s, r, hr => by
    simp only [fixedTreeRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | m + 1, s, r, hr => by
    simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split_ifs at hr
    · rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨x, hx, hr⟩ := hr
      rw [fixedTreeRuns_top_bottomRuns j D net m x.2 r hr,
        fixedTreeRun_runs prims K circuits settings runLimit j D net .top s x hx,
        bottomRuns_update_top]
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The prefix of hybrid `j` up to bottom slot `j`. -/
theorem bottomPrefix_adds (j : ℕ) (hj : runLimit ≤ j) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (start step forge : ℕ)
    (hstart : IsQueryBoundP A.net.start (InClass prims .prssSetup) start)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge) :
    IsQueryBoundP (bottomPrefix prims K circuits settings runLimit j D A) (Adds prims .prssSetup)
      ((start + setupRounds * step + 0) + (step +
        (runLimit * ((treeFuel circuits settings + 1) * step + setupClassCalls C) +
          (forge + ((j - runLimit) / 2 - 0) *
              ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) +
            slotParity runLimit j * ((treeFuel circuits settings + 1) * step +
              setupClassCalls C)) + 0))) := by
  unfold bottomPrefix
  refine (isQueryBoundP_bind (m := (setupRounds * step + C.n * 0) + (step +
      (runLimit * ((treeFuel circuits settings + 1) * step + setupClassCalls C) +
        (forge + ((j - runLimit) / 2 - 0) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) +
          slotParity runLimit j * ((treeFuel circuits settings + 1) * step +
            setupClassCalls C)) + 0)))
    (adversary_adds prims _ _ hstart) fun st _ => ?_).mono (le_of_eq (by ring))
  refine isQueryBoundP_bind (phase_adds prims D A.net step hround _ _ _ 0 fun i =>
    seedGen_bound prims (c := .prssSetup) (by decide) i) fun p _ => ?_
  obtain ⟨state, keys⟩ := p
  refine isQueryBoundP_bind (voteRound_adds prims .prssSetup (by decide) D A.net step hround _ _
    fun j q hq => ?_) fun v _ => ?_
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact isVote_voteSeed prims _
  obtain ⟨state, ok⟩ := v
  dsimp only
  refine isQueryBoundP_bind ?_ fun q _ => isQueryBoundP_pure _ _ _
  rw [StateT.run_bind]
  have hruns := fixedTreeRuns_adds prims K circuits settings runLimit j D A.net step hround .top
    runLimit (seedState D state keys ok)
  simp only [treeSetups, one_mul] at hruns
  refine isQueryBoundP_bind hruns fun q hq => ?_
  have h0 : bottomRuns q.2.runs = 0 := by
    rw [fixedTreeRuns_top_bottomRuns prims K circuits settings runLimit j D A.net runLimit _ q hq]
    simp [bottomRuns, seedState]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · refine (forgeWalk_adds prims K circuits settings runLimit j hj D A step hround _ _ forge
      (hforge _) q.2 (by rw [h0]; exact Nat.zero_le _)).mono (le_of_eq ?_)
    rw [h0]

end Game

/-! ## The leaf -/

section Leaf

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The arithmetic of the start of the reduction of a bottom slot. -/
theorem bottomStart_arith (j start step forge F h : ℕ) (hj : runLimit ≤ j) :
    (start + setupRounds * step + 0) + (step + (runLimit * (F * step + h) +
      (forge + ((j - runLimit) / 2 - 0) * (F * step + 2 * h) +
        slotParity runLimit j * (F * step + h)) + 0)) =
      start + (setupRounds + 1 + (runLimit + (j - runLimit) / 2 + slotParity runLimit j) * F) *
        step + forge + j * h := by
  obtain ⟨m, rfl⟩ : ∃ m, j = runLimit + m := ⟨j - runLimit, by omega⟩
  simp only [slotParity, Nat.add_sub_cancel_left, Nat.sub_zero, Nat.add_zero]
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 2 ∧ m = 2 * k + c :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hdiv : (2 * k + c) / 2 = k := by omega
  have hmod : (2 * k + c) % 2 = c := by omega
  rw [hdiv, hmod]
  ring

/-- `BottomSlotPartCosts`. The start, each round and the distinguisher of the reduction of a
bottom slot stay within their budgets in the class `prssSetup`. -/
theorem bottomSlotPartCosts : BottomSlotPartCosts prims K circuits settings runLimit := by
  intro D A start step forge hs hr hf j hlo _
  have hs' : IsQueryBoundP A.liftStreams.net.start (InClass prims .prssSetup) start :=
    isQueryBoundP_liftStreams_inClass prims .prssSetup _ _ hs
  have hr' : ∀ st sent, IsQueryBoundP (A.liftStreams.net.round st sent)
      (InClass prims .prssSetup) step := fun st sent =>
    isQueryBoundP_liftStreams_inClass prims .prssSetup _ _ (hr st sent)
  have hf' : ∀ out, IsQueryBoundP (A.liftStreams.forge out) (LiftedForgeIn prims .prssSetup)
      forge := fun out => isQueryBoundP_forge_liftStreams prims .prssSetup A out forge (hf out)
  refine ⟨?_, fun st sent => ?_, fun r => ?_⟩
  · simp only [bottomReduction]
    rw [isQueryBoundP_map_iff]
    refine slotHandler_bound prims D _ _ ((bottomPrefix_adds prims K circuits settings runLimit j hlo D
      A.liftStreams start step forge hs' hr' hf').mono (le_of_eq ?_)) _
    exact bottomStart_arith runLimit j start step forge _ _ hlo
  · rcases st with ⟨priv, place⟩
    cases place with
    | live p adversary heads =>
      simp only [bottomReduction]
      rw [isQueryBoundP_map_iff]
      exact slotHandler_bound prims D _ _ (adversary_adds prims _ _ (hr' _ _)) _
    | finished => exact isQueryBoundP_pure _ _ _
    | dead p => exact isQueryBoundP_pure _ _ _
    | skip p adversary heads => exact isQueryBoundP_pure _ _ _
  · unfold bottomDistinguisher
    split_ifs with hg
    · rw [isQueryBoundP_map_iff]
      exact slotHandler_bound prims D _ _ (bottomRest_adds prims K circuits settings runLimit j D
        A.liftStreams step forge hr' _ hg _) _
    · exact isQueryBoundP_pure _ _ _

end Leaf

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
