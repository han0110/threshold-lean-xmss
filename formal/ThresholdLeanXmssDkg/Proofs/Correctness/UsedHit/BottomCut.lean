module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopLaws

/-!
# The cut of a bottom run at its second setup

`slotProgram_bottom_cut` proves `BottomSlotProgramCut`.
The counter of `slotCeremony` is `0` in the first ceremony and `1` in the second, so the first
ceremony reads `fresh 0` and the second reads `fresh 1`.
`BottomHeadSplit` states the split of a bottom run at the end of its head.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open ThresholdLeanXmss.Reduction.MapMonad (mapHash treeRoot_map_monad)

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

/-! ## Programs with a counter at known values -/

section Pin

variable {P : Type → Type} [Monad P] [LawfulMonad P] {σ : Type}

/-- From counter `n`, the run of `x` ends at counter `n'` and drops to the run of `y`. -/
def Pins {α : Type} (n n' : ℕ) (x : StateT σ (StateT ℕ P) α) (y : StateT σ P α) : Prop :=
  ∀ s, (x.run s).run n = (fun p => (p, n')) <$> y.run s

/-- From counter `n`, the run of `x` with the counter dropped is the run of `y`. -/
def ErasesAt {α : Type} (n : ℕ) (x : StateT σ (StateT ℕ P) α) (y : StateT σ P α) : Prop :=
  ∀ s, Prod.fst <$> (x.run s).run n = y.run s

theorem pins_pure {α : Type} (n : ℕ) (a : α) : Pins n n (pure a : StateT σ (StateT ℕ P) α)
    (pure a) := by
  intro s
  simp

theorem pins_bind {α β : Type} {n n' n'' : ℕ} {x : StateT σ (StateT ℕ P) α} {y : StateT σ P α}
    {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β} (hx : Pins n n' x y)
    (hf : ∀ a, Pins n' n'' (f a) (g a)) : Pins n n'' (x >>= f) (y >>= g) := by
  intro s
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, hx s, bind_map_left, map_bind]
  exact bind_congr fun p => hf p.1 p.2

theorem pins_lift {α : Type} (n : ℕ) (x : P α) :
    Pins n n (StateT.lift (StateT.lift x) : StateT σ (StateT ℕ P) α) (StateT.lift x) := by
  intro s
  simp

theorem pins_get (n : ℕ) : Pins n n (get : StateT σ (StateT ℕ P) σ) get := by
  intro s
  simp

theorem pins_set (n : ℕ) (s' : σ) : Pins n n (set s' : StateT σ (StateT ℕ P) PUnit) (set s') := by
  intro s
  simp

theorem pins_mapM {α β : Type} (n : ℕ) {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β}
    (hf : ∀ a, Pins n n (f a) (g a)) : ∀ l : List α, Pins n n (l.mapM f) (l.mapM g)
  | [] => by simpa using pins_pure (P := P) (σ := σ) n ([] : List β)
  | a :: l => by
    simp only [List.mapM_cons]
    exact pins_bind (hf a) fun b => pins_bind (pins_mapM n hf l) fun bs => pins_pure n _

theorem pins_counterLift {α : Type} (n : ℕ) (y : StateT σ P α) :
    Pins n n (counterLift y) y := by
  intro s
  simp [counterLift]

theorem erasesAt_of_pins {α β : Type} {n n' : ℕ} {x : StateT σ (StateT ℕ P) α} {y : StateT σ P α}
    {f : α → StateT σ (StateT ℕ P) β} {g : α → StateT σ P β} (hx : Pins n n' x y)
    (hf : ∀ a, ErasesAt n' (f a) (g a)) : ErasesAt n (x >>= f) (y >>= g) := by
  intro s
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, hx s, bind_map_left, map_bind]
  exact bind_congr fun p => hf p.1 p.2

theorem erasesAt_pure {α : Type} (n : ℕ) (a : α) : ErasesAt n (pure a : StateT σ (StateT ℕ P) α)
    (pure a) := by
  intro s
  simp

end Pin

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The tail of a bottom run in the hybrid.
It is the second setup with the fresh keys `fresh` and the signature ceremony, as
`CheckTiming.bottomTail` with the overlay. -/
def tailWith (D : C.Coalition) (fresh : Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (x : HeadOut) : PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match operator.keys, operator.top with
  | some keys, some held => prssSetup prims.hash i >>= fun prss =>
      (secondAfter prims K circuits settings i keys held b x.1 (withFresh D i fresh prss)).run x.2
        >>= fun p => p.1.elim failure pure
  | _, _ => failure

/-- The cut of the program of a bottom run at its second setup, in the hybrid.
It follows `CheckTiming.treeProgram_bottom` and the erasure of `HybridStartProof`. -/
def BottomSlotProgramCut : Prop :=
  ∀ (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party) (operator : OperatorState C)
    (b : Fin (2 ^ LAYER_HEIGHT)),
    slotProgram prims K circuits settings D fresh i operator (.bottom b) =
      headWith prims K circuits settings D (fresh 0) i operator b >>=
        tailWith prims K circuits settings D (fresh 1) i operator b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony of a slot from counter `n` reads `fresh n` and ends at counter `n + 1`. -/
theorem slotCeremony_pins (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) (n : ℕ) :
    Pins n (n + 1) (slotCeremony prims K circuits settings D fresh i keys jobs)
      (StateT.lift (prssSetup prims.hash i) >>= fun prss =>
        batchesWith prims K circuits settings i keys (withFresh D i (fresh n) prss) jobs) := by
  have hrest : Pins (n + 1) (n + 1)
      ((StateT.lift (StateT.lift (prssSetup prims.hash i)) : StateT (ℕ × ℕ) (StateT ℕ (PartyM
          (RoSpec hs C) C E RealSpec)) _) >>= fun prss =>
        batched settings.batchSize (fun jobs => do
          let (label, k) ← get
          let inputs ← StateT.lift (StateT.lift (jobs.mapM
            (inputShares prims.hash ⟨i, keys, ((fresh n).map (prssOverlay D i prss)).getD prss⟩)))
          let (outputs, state) ← StateT.lift (StateT.lift ((runJobs K
            (realRunBuildingBlocks prims.hash K
              ⟨i, keys, ((fresh n).map (prssOverlay D i prss)).getD prss⟩ settings.mode)
            (jobs.map (circuits keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], label, k⟩))
          set (state.label, k + 1)
          pure (some outputs)) jobs)
      (StateT.lift (prssSetup prims.hash i) >>= fun prss =>
        batchesWith prims K circuits settings i keys (withFresh D i (fresh n) prss) jobs) := by
    refine pins_bind (pins_lift _ _) fun prss => ?_
    unfold batched batchesWith
    refine pins_bind (pins_mapM _ (fun batch => ?_) _) fun _ => pins_pure _ _
    unfold realBatch
    refine pins_bind (pins_get _) fun lk => ?_
    obtain ⟨label, k⟩ := lk
    exact pins_bind (pins_lift _ _) fun inputs => pins_bind (pins_lift _ _) fun r =>
      pins_bind (pins_set _ _) fun _ => pins_pure _ _
  intro s
  have h := hrest s
  unfold slotCeremony
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, bind_assoc,
      pure_bind] at h ⊢
  exact h

/-- `ceremonyOutput` of a bottom tree with the run `run₁` for the first ceremony and `run₂` for the
second. -/
def bottomOutputTwo {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (run₁ run₂ : List Job → m (Option (List (List Bit)))) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) : m (Option TreeOutput) := do
  let some outputs ← run₁ (bottomJobs b) | pure none
  let (cpk, commitments, ρ) := bottomOpened outputs
  let unsigned : Tsig.BottomTree :=
    ⟨cpk, commitments, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate
        LAYER_HEIGHT ⟨0, 0⟩⟩⟩
  let root ← Tsig.treeRoot hash publicParam .bottom unsigned.ends b.val
  let base := halfOf 0 (← hash.lanes (thInput publicParam (.rnd .top (topKey b))
      (ρ.toArray ++ root.toArray)))
  let some (randomizer, x) ← Internal.findCodeword hash.lanes publicParam .top
      (topKey b) root.toArray base 0
      MAX_RANDOMIZER_TRIALS | pure none
  let some values ← run₂ (signJobs b x) | pure none
  let path ← heldPath hash publicParam held b
  let signature : LayerSignature := ⟨randomizer, Vector.ofFn fun l => digestAt
      (values.getD l.val []) 0, path⟩
  let topRoot ← layerRoot hash.lanes publicParam .top b.val root.toArray signature
  if topRoot ≠ some held.root then pure none else
  pure (some (.bottom ⟨cpk, commitments, root, signature⟩))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a bottom tree with the counter dropped.
The first reads `fresh 0` and the second reads `fresh 1`. -/
theorem slotTree_bottom_erasesAt (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT)) :
    ErasesAt 0 (ceremonyOutput (slotHash prims) keys.publicParam
        (slotCeremony prims K circuits settings D fresh i keys) held (.bottom b))
      (bottomOutputTwo (ceremonyHash prims.hash) keys.publicParam
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i (fresh 0) prss) jobs)
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i (fresh 1) prss) jobs)
        held b) := by
  have mp : ∀ {β : Type} (x : β), counterLift
      (pure x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) β) = pure x :=
    fun x => HybridStartProof.counterLift_pure x
  have mb : ∀ {β γ : Type} (x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) β)
      (f : β → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) γ),
      counterLift (x >>= f) =
        counterLift x >>= fun y => counterLift (f y) :=
    fun x f => HybridStartProof.counterLift_bind x f
  have hl : (mapHash (fun {β : Type} => counterLift)
      (ceremonyHash (E := E) (G := RealSpec) prims.hash)).lanes =
      fun x => counterLift ((ceremonyHash prims.hash).lanes x) := rfl
  unfold ceremonyOutput bottomOutputTwo
  refine erasesAt_of_pins (slotCeremony_pins prims K circuits settings D fresh i keys _ 0)
    fun o => ?_
  rcases o with _ | outputs
  · exact erasesAt_pure _ _
  dsimp only
  unfold slotHash
  rw [← treeRoot_map_monad counterLift mp mb]
  refine erasesAt_of_pins (pins_counterLift _ _) fun root => ?_
  refine erasesAt_of_pins (pins_counterLift _ _) fun base => ?_
  rw [hl, ← findCodeword_map_monad counterLift mp mb]
  refine erasesAt_of_pins (pins_counterLift _ _) fun g => ?_
  rcases g with _ | ⟨randomizer, x⟩
  · exact erasesAt_pure _ _
  refine erasesAt_of_pins (slotCeremony_pins prims K circuits settings D fresh i keys _ 1)
    fun o => ?_
  rcases o with _ | values
  · exact erasesAt_pure _ _
  dsimp only
  rw [← heldPath_map_monad counterLift mp mb]
  refine erasesAt_of_pins (pins_counterLift _ _) fun path => ?_
  rw [← layerRoot_map_monad counterLift mp mb]
  refine erasesAt_of_pins (pins_counterLift _ _) fun topRoot => ?_
  split
  · exact erasesAt_pure _ _
  · exact erasesAt_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bottomOutputTwo_eq (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) (f₁ f₂ : Option (FreshKeys C)) (D : C.Coalition) :
    bottomOutputTwo (ceremonyHash prims.hash) keys.publicParam
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i f₁ prss) jobs)
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i f₂ prss) jobs) held b =
      (StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          firstAfter prims K circuits settings i keys b (withFresh D i f₁ prss)) >>=
        fun o => o.elim (pure none) fun x =>
          StateT.lift (prssSetup prims.hash i) >>= fun prss =>
            secondAfter prims K circuits settings i keys held b x (withFresh D i f₂ prss) := by
  rw [ceremonyHash_eq_roTsig]
  have hml : (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      stepLift (E := E) (G := RealSpec) oa) (roTsig prims)).lanes =
      fun x => stepLift (E := E) (G := RealSpec) ((roTsig prims).lanes x) := rfl
  simp only [bottomOutputTwo, firstAfter, bind_assoc]
  refine bind_congr fun prss => bind_congr fun o => ?_
  rcases o with _ | outputs
  · simp only [pure_bind, Option.elim]
  · simp only [← treeRoot_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => stepLift (E := E) (G := RealSpec) oa)
      stepLift_pure stepLift_bind, ← heldPath_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => stepLift (E := E) (G := RealSpec) oa)
      stepLift_pure stepLift_bind, findCodeword_stepLift, layerRoot_stepLift]
    simp only [hml, bind_assoc]
    refine bind_congr fun root => bind_congr fun lanes => bind_congr fun g => ?_
    rcases g with _ | ⟨randomizer, x⟩
    · simp only [pure_bind, Option.elim]
    · simp only [pure_bind, Option.elim, secondAfter]
      rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `BottomSlotProgramCut`. -/
theorem slotProgram_bottom_cut : BottomSlotProgramCut prims K circuits settings := by
  intro D fresh i operator b
  unfold headWith tailWith slotProgram
  rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | held <;>
    simp only [failure_bind]
  have h := slotTree_bottom_erasesAt prims K circuits settings D fresh i keys held b (0, 0)
  have h' : (fun x => x.1.1) <$> ((ceremonyOutput (slotHash prims) keys.publicParam
      (slotCeremony prims K circuits settings D fresh i keys) held (.bottom b)).run (0, 0)).run 0 =
      Prod.fst <$> (bottomOutputTwo (ceremonyHash prims.hash) keys.publicParam
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i (fresh 0) prss) jobs)
        (fun jobs => StateT.lift (prssSetup prims.hash i) >>= fun prss =>
          batchesWith prims K circuits settings i keys (withFresh D i (fresh 1) prss) jobs)
        held b).run (0, 0) := by
    rw [← h, Functor.map_map]
  unfold slotTree
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [h', bottomOutputTwo_eq]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, map_bind, pure_bind]
  refine bind_congr fun prss => bind_congr fun p => ?_
  rcases p with ⟨_ | x, st⟩
  · simp [Option.elim]
  · dsimp only [Option.elim]
    simp only [StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
    refine bind_congr fun prss2 => ?_
    rw [bind_map_left]
    refine bind_congr fun q => ?_
    rcases q with ⟨_ | out, st'⟩ <;> rfl

/-- The split of a bottom run at its second setup in `jointKeyWorld`, for honest operators with one
parameter.
It is `WorldSplit.executePhase_split` with `jointKeyWorld` in place of `streamWorld`. -/
def BottomHeadSplit : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (st : net.State)
      (fresh : ℕ → Option (FreshKeys C))
    (operators : C.Party → OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) (w : KeyJointState hs C)
    (parameter : PublicParam),
    (∀ i, i ∉ D.1 → ∀ keys, (operators i).keys = some keys → keys.publicParam = parameter) →
      (simulateQ (jointKeyWorld prims D false) (executePhase worldRoles D net
          (treeFuel circuits settings) st
          fun i => slotProgram prims K circuits settings D fresh i (operators i) (.bottom b))).run w
        =ᵈ
        (simulateQ (jointKeyWorld prims D false) (executePhase worldRoles D net
          (CheckTiming.firstRounds circuits settings parameter (.bottom b)) st
          (fun i => headWith prims K circuits settings D (fresh 0) i (operators i) b) >>= fun r =>
            executePhase worldRoles D net
              (treeFuel circuits settings - CheckTiming.firstRounds circuits settings parameter
                  (.bottom b)) r.1
              fun i => (r.2 i).elim failure (tailWith prims K circuits settings D (fresh 1) i
                  (operators i) b))).run w

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
