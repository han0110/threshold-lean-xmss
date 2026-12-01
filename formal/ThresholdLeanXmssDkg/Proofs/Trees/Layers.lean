module

public import ThresholdLeanXmssDkg.Proofs.Trees.CheckSteps

/-!
# The layers of a tree ceremony

The honest AND layers, `Rerand`, the check and `OpenRep` of a real batch, from its input sharings
to the outputs in the clear.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Collector

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) (K : Constants C E)
    {κ : Type} {G : OracleSpec κ}

/-- The running values after `record` of a reshare in `mode` at operator `i`. -/
def recordMode (mode : ReshareMode) (i : C.Party) (h : C.Term → List Bit) (z : Shares C Bit)
    (count : ℕ) :
    C.Term → List Bit := fun T =>
  if i ∈ C.holders T then
    h T ++ ((List.range count).filter fun g => (filler K mode T g).isSome).flatMap
        ((fun b : Bit => [b]) ∘ z T)
  else h T

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem reshareCollector_run (ctx : Context C) (r : Shares C Bit) (Zs : C.Party → ℕ → Bit)
    (v : ℕ → Bit)
    (count : ℕ) (st : RunState C) :
    (reshareCollector prims.hash (G := G) K ctx (r, Zs) v count).run st =
      exchange (colOut1 K ctx.self r Zs v count) >>= fun inbox =>
        exchange (colOut2 K ctx.self r Zs v count inbox) >>= fun forward =>
          pure (colZ K ctx.self r Zs v count inbox forward,
            ⟨recordMode K .collector ctx.self st.history (colZ K ctx.self r Zs v count inbox
                forward) count,
              st.label, st.tag⟩) := by
  unfold reshareCollector
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun inbox => ?_)
  refine congrArg (_ >>= ·) (funext fun forward => ?_)
  simp only [record, StateT.run_modify, StateT.run_pure, pure_bind]
  rfl

variable (rr : C.Term → ℕ → Bit) (zz : C.Pair → ℕ → Bit) (v : C.Party → ℕ → Bit)

/-- The sharing that an honest collector reshare gives, before the restriction to the held terms. -/
def colShare (T : C.Term) (g : ℕ) : Bit :=
  if T = (K.collector g).1 then ∑ j, colU K j (honestR rr j) (honestZ zz j) (v j) g else rr T g

theorem sum_colShare (g : ℕ) : ∑ T, colShare K rr zz v T g = ∑ i, v i g := by
  set star := (K.collector g).1
  have hpairs : ∑ j : C.Party, ∑ k ∈ Finset.univ.erase j, honestZ zz j k g = 0 := by
    have := sum_pairs_eq_zero (R := Bit) (C := C) Finset.univ fun p => zz p g
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [dite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp only [honestZ, dite_eq_right hki, dite_eq_right (Ne.symm hki)]
  have hown : ∑ j : C.Party, ∑ T ∈ Finset.univ.filter (fun T => T ≠ star ∧ K.owner T = j), honestR
      rr j T g =
      ∑ T ∈ Finset.univ.filter (· ≠ star), rr T g := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (· ≠ star))
      (t := Finset.univ) (g := K.owner) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := (Finset.mem_filter.mp hT).2
    simp only [honestR, ite_eq_left (hT'.2 ▸ K.owner_held T)]
  have hu : ∑ j, colU K j (honestR rr j) (honestZ zz j) (v j) g =
      ∑ i, v i g + ∑ T ∈ Finset.univ.filter (· ≠ star), rr T g := by
    simp only [colU, Finset.sum_add_distrib, hpairs, add_zero]
    exact congrArg (_ + ·) hown
  unfold colShare
  rw [Finset.sum_ite, Finset.filter_eq' Finset.univ star, ite_eq_left
      (Finset.mem_univ _), Finset.sum_singleton, hu,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Each honest operator gets its held terms of `colShare`. -/
theorem colZ_honest (count : ℕ) (i : C.Party) (T : C.Term) (g : ℕ) :
    colZ K i (honestR rr i) (honestZ zz i) (v i) count
        (fun k => colOut1 K k (honestR rr k) (honestZ zz k) (v k) count i)
        (fun k => colOut2 K k (honestR rr k) (honestZ zz k) (v k) count
          (fun k' => colOut1 K k' (honestR rr k') (honestZ zz k') (v k') count k) i) T g =
      if i ∈ C.holders T ∧ g < count then colShare K rr zz v T g else 0 := by
  have hsum : ∀ κ g, g < count → (K.collector g).2 = κ →
      colSum K κ (honestR rr κ) (honestZ zz κ) (v κ) count
        (fun k' => colOut1 K k' (honestR rr k') (honestZ zz k') (v k') count κ) g =
        ∑ j, colU K j (honestR rr j) (honestZ zz j) (v j) g := by
    intro κ g hg hκ
    have hmem : g ∈ collectedBy K count κ := List.mem_filter.2 ⟨List.mem_range.2 hg, by simp [hκ]⟩
    unfold colSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ κ)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjκ : j ≠ κ := Finset.ne_of_mem_erase hj
    simp only [colOut1, ne_eq, Ne.symm hjκ, not_false_eq_true, ite_true, Msg.bitAt]
    exact ThresholdLeanXmssSecurity.getD_map_idxOf hmem _
  unfold colZ
  by_cases hiT : i ∈ C.holders T
  · by_cases hg : g < count
    · have h1 : ¬ (i ∉ C.holders T ∨ count ≤ g) := by simp [hiT]; omega
      rw [ite_eq_right h1, ite_eq_left (show i ∈ C.holders T ∧ g < count from ⟨hiT, hg⟩)]
      unfold colShare
      by_cases hT : T = (K.collector g).1
      · rw [ite_eq_left hT, ite_eq_left hT]
        by_cases hκ : (K.collector g).2 = i
        · rw [ite_eq_left hκ, hsum i g hg hκ]
        · rw [ite_eq_right hκ]
          have hmem : g ∈ forwardedTo K count (K.collector g).2 i :=
            List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_range.2 hg, by simp⟩, by simpa [← hT]
                using hiT⟩
          simp only [colOut2, ne_eq, Ne.symm hκ, not_false_eq_true, ite_true, Msg.bitAt]
          rw [ThresholdLeanXmssSecurity.getD_map_idxOf hmem, hsum _ g hg rfl]
      · rw [ite_eq_right hT, ite_eq_right hT]
        simp [honestR, hiT]
    · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right (by tauto)]
  · rw [ite_eq_left (Or.inl hiT), ite_eq_right (by tauto)]

theorem isAbort_colOut1 (i : C.Party) (r : Shares C Bit) (Zs : C.Party → ℕ → Bit) (v' : ℕ → Bit)
    (count : ℕ)
    (j : C.Party) : Msg.isAbort (colOut1 (E := E) K i r Zs v' count j) = false := by
  unfold colOut1; split_ifs <;> rfl

theorem isAbort_colOut2 (i : C.Party) (r : Shares C Bit) (Zs : C.Party → ℕ → Bit) (v' : ℕ → Bit)
    (count : ℕ)
    (inbox : Mail C E) (j : C.Party) : Msg.isAbort (colOut2 K i r Zs v' count inbox j) = false := by
  unfold colOut2; split_ifs <;> rfl

end Collector

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section MultSteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realMult_run {κ : Type} {G : OracleSpec κ} (ctx : Context C) (mode : ReshareMode)
    (x y : Shares C Bit)
    (count : ℕ) (st : RunState C) {β : Type} (f : Shares C Bit × RunState C → PartyM
        (RoSpec hs C) C E G β) :
    ((realRunBuildingBlocks prims.hash K ctx mode).mult x y count).run st >>= f =
      oracleStep (prssDraw ctx roPrgBits st.label 0 count) >>= fun o =>
        (reshareWith prims.hash K ctx mode o (mulRep K ctx x y) count).run (nextLabel st) >>= f := by
  simp only [realRunBuildingBlocks]
  rw [prssRandomness_run _ _ roPrgBits (bitDraw_prgHash prims), bind_assoc]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realRerand_run {κ : Type} {G : OracleSpec κ} (ctx : Context C) (mode : ReshareMode)
    (v : Shares C Bit)
    (count : ℕ) (st : RunState C) {β : Type} (f : Shares C Bit × RunState C → PartyM
        (RoSpec hs C) C E G β) :
    ((realRunBuildingBlocks prims.hash K ctx mode).rerand v count).run st >>= f =
      oracleStep (prssDraw ctx roPrgBits st.label 0 count) >>= fun o =>
        (reshare K ctx (bitCodec prims.hash (E := E)) o (ownerSum K ctx v) count).run
            (nextLabel st) >>= f := by
  simp only [realRunBuildingBlocks]
  rw [prssRandomness_run _ _ roPrgBits (bitDraw_prgHash prims), bind_assoc]

/-- An honest real multiplication in `mode`.
Every operator continues with its held terms of one sharing of the sum of the `MulRep` shares. -/
theorem mult_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (mode : ReshareMode)
    (X Y : C.Party → Shares C Bit) (n : ℕ) (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i,
        (st i).label = lab)
    (g : C.Party → Shares C Bit × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (z : Shares C Bit), (∀ k, ∑ T, z T k = ∑ i, mulRep K (localContext i) (X i) (Y i) k) →
      ∀ (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let y ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((fun T k => if i ∈ C.holders T ∧ k < n then z T k else 0),
          ⟨recordMode K mode i (st i).history (fun T k => if i ∈ C.holders T ∧ k < n then z T k
              else 0) n,
            lab + 1, (st i).tag⟩)) >>= hybridHonestRounds F reply fuel)).run' s'}[event y] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((realRunBuildingBlocks prims.hash K (prssCtx keys kT kP i) mode).mult (X i)
          (Y i) n).run (st i) >>=
        g i) >>= hybridHonestRounds F reply (fuel + mode.rounds))).run' s}[event z] ≤ ε := by
  simp only [realMult_run, hL]
  refine draw_step prims F reply _ _ (fun i => FrameR.prssDraw _ _ ThresholdLeanXmssSecurity.FrameR.prgBits _ _ _) _ event s
      hn ε
    fun h₀ s' _ _ hn' hle hfr => ?_
  simp only [D_prssDraw]
  set rr := fun T => D prims h₀ (roPrgBits (.term T) (kT T) lab 0 n)
  set zz := fun p => D prims h₀ (roPrgBits (.pair p) (kP p) lab 0 n)
  cases mode with
  | peer =>
    simp only [reshareWith, reshare_run, bind_assoc, pure_bind, ReshareMode.rounds]
    rw [honestRounds_exchange F reply fuel (fun i => reshareOut K (prssCtx keys kT kP i) (bitCodec prims.hash)
      (honestR rr i) (honestZ zz i) (mulRep K (prssCtx keys kT kP i) (X i) (Y i)) n) _
      fun k j => isAbort_reshareOut K _ (bitCodec_roundTrip prims.hash) _ _ _ _ _ _]
    set Z := honestShare K (prssCtx keys kT kP) rr zz (fun i => mulRep K (prssCtx keys kT kP i)
        (X i) (Y i))
    have hz : ∀ i, reshareZ K (prssCtx keys kT kP i) (bitCodec prims.hash) (honestR rr i) (honestZ zz i)
        (mulRep K (prssCtx keys kT kP i) (X i) (Y i)) n
          (fun k => reshareOut K (prssCtx keys kT kP k) (bitCodec prims.hash) (honestR rr k) (honestZ zz k)
            (mulRep K (prssCtx keys kT kP k) (X k) (Y k)) n i) =
        fun T k => if i ∈ C.holders T ∧ k < n then Z T k else 0 := fun i => funext fun T => funext
            fun k =>
      reshareZ_honest K (prssCtx keys kT kP) rr zz _ (bitCodec prims.hash) (bitCodec_roundTrip prims.hash)
          (fun _ => rfl) n i T k
    simp only [hz, nextLabel, hL, prssCtx_self]
    exact h Z (fun k => sum_honestShare K (prssCtx keys kT kP) rr zz _
        (fun _ => rfl) k) s' hn' hle hfr
  | collector =>
    simp only [reshareWith, reshareCollector_run, bind_assoc, pure_bind, ReshareMode.rounds,
        prssCtx_self]
    rw [show fuel + 2 = (fuel + 1) + 1 from rfl]
    rw [honestRounds_exchange F reply (fuel + 1) (fun i => colOut1 K i (honestR rr i) (honestZ zz i)
      (mulRep K (prssCtx keys kT kP i) (X i) (Y i)) n) _ fun k j => isAbort_colOut1 K _ _ _ _ _ _]
    rw [honestRounds_exchange F reply fuel (fun i => colOut2 K i (honestR rr i) (honestZ zz i)
      (mulRep K (prssCtx keys kT kP i) (X i) (Y i)) n
        (fun k' => colOut1 K k' (honestR rr k') (honestZ zz k') (mulRep K (prssCtx keys kT kP k')
            (X k') (Y k')) n i))
      _ fun k j => isAbort_colOut2 K _ _ _ _ _ _ _]
    have hz : ∀ j, colZ K j (honestR rr j) (honestZ zz j) (mulRep K (prssCtx keys kT kP j) (X j)
        (Y j)) n
        (fun k => colOut1 K k (honestR rr k) (honestZ zz k) (mulRep K (prssCtx keys kT kP k) (X k)
            (Y k)) n j)
        (fun k => colOut2 K k (honestR rr k) (honestZ zz k) (mulRep K (prssCtx keys kT kP k) (X k)
            (Y k)) n
          (fun k' => colOut1 K k' (honestR rr k') (honestZ zz k') (mulRep K (prssCtx keys kT kP k')
              (X k') (Y k')) n k)
          j) = fun T k => if j ∈ C.holders T ∧ k < n then
            colShare K rr zz (fun i => mulRep K (prssCtx keys kT kP i) (X i) (Y i)) T k else 0 :=
      fun j => funext fun T => funext fun k =>
        colZ_honest K rr zz (fun i => mulRep K (prssCtx keys kT kP i) (X i) (Y i)) n j T k
    simp only [hz, nextLabel, hL]
    exact h _ (fun k => sum_colShare K rr zz _ k) s' hn' hle hfr

end MultSteps

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal
open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section ReplaySteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

/-- A run of a computation of `H` and `PRG` gives the value under every `H` that agrees with a later
cache. -/
theorem replay_D {β : Type} {n : ℕ} (oa : Fin n → OracleComp (RoSpec hs C) β) (s : hs.QueryCache)
    (z) (hz : z ∈ support ((simulateQ (prims.localAnswer)
      (OverPermutation.sequenceFin fun i => liftComp (oa i) (LocalSpec hs C))).run s))
    (h : (t : ι) → hs.Range t) (hg : Good prims h) (s' : hs.QueryCache) (hle : z.2 ≤ s')
        (ha : Agrees h s') :
    ∀ i, z.1 i = D prims h (oa i) := by
  obtain ⟨-, -, hsupp⟩ := localRun_support _ s z hz
  have := hsupp h hg (ha.mono hle)
  rw [simulateQ_sequenceFin] at this
  simp only [simulateQ_fixedLocal_liftComp] at this
  rw [sequenceFin_pure] at this
  simp only [support_pure, Set.mem_singleton_iff] at this
  intro i
  rw [this]

/-- `draw_step` whose continuation knows the values under every later `H`. -/
theorem draw_step_later {β : Type} (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (oa : C.Party → OracleComp (RoSpec hs C) β) (hframe : ∀ i, FrameR prims (oa i))
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (w : C.Party → β) (s' : hs.QueryCache), (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h'
        s'' →
        ∀ i, w i = D prims h' (oa i)) → NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (w i)) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤
            ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => oracleStep (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  refine probEvent_honest_local prims F reply fuel oa g event s ε fun z hz => ?_
  obtain ⟨hle, hn', -⟩ := localRun_D prims oa s hn z hz
  have hfr := FrameL.sequenceFin (prims := prims) (fun i => liftComp (oa i) (LocalSpec hs C))
    (fun i => FrameL.liftComp (hframe i)) s z hz
  exact h z.1 z.2 (fun h' s'' hg hle' ha => replay_D prims oa s z hz h' hg s'' hle' ha) hn' hle hfr

end ReplaySteps

section RepSteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_roSetup (h : (t : ι) → hs.Range t) (q : SetupQuery C) :
    D prims h (roSetup prims q) = seedOf prims h q := by
  rw [roSetup, D_map, D_hashQuery]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_copies {κ : Type} {G : OracleSpec κ} (f : C.Term → List Bit) :
    localStep (G := G) (E := E) (C.terms.mapM fun T => prims.hash.copy (f T)) =
      oracleStep (C.terms.mapM fun T => roSetup prims (.copy (f T))) := by
  rw [oracleStep, liftComp_mapM]
  congr 1
  refine congrArg (List.mapM · C.terms) (funext fun T => ?_)
  exact liftStreams_setupCall prims (.copy (f T)) rfl

theorem FrameR.copyHashes (count : ℕ) (v : Shares C Bit) :
    FrameR prims (C.terms.mapM fun T =>
      ThresholdLeanXmssSecurity.roSetup prims (.copy (vector count (v T)))) :=
  FrameR.mapM _ (fun _ => FrameR.roSetup (by
    rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases prims.setupCell_injective h)) _

theorem isAbort_repOutbox (i : C.Party) (v : Shares C Bit) (count : ℕ) (ds : List Seed)
    (j : C.Party) :
    Msg.isAbort (repOutbox (E := E) K i v count ds j) = false := by
  unfold repOutbox; split_ifs <;> rfl

/-- An honest `OpenRep`.
Each operator opens the shared value at the positions below `count`. -/
theorem openRep_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (vr : C.Party → Shares C Bit) (w : Shares C Bit) (count : ℕ)
    (hvr : ∀ i T g, i ∈ C.holders T → g < count → vr i T g = w T g)
    (f : C.Party → (ℕ → Bit) → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (V : C.Party → ℕ → Bit), (∀ i g, g < count → V i g = ∑ T, w T g) →
      ∀ (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => f i (V i)) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤
            ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => openRep prims.hash K (localContext i) (vr i) count >>= f i) >>=
        hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε := by
  simp only [openRep_eq, bind_assoc, localStep_copies]
  refine draw_step_later prims F reply (fuel + 1) _ (fun i => FrameR.copyHashes prims count
      (vr i)) _ event s hn ε
    fun ds s₁ hds hn₁ hle₁ hfr₁ => ?_
  rw [honestRounds_exchange F reply fuel (fun i => repOutbox (E := E) K i (vr i) count (ds i)) _
    fun k j => isAbort_repOutbox K _ _ _ _ _]
  have hcopy : ∀ i T, vector count (repCopy K i (vr i) count (fun k => repOutbox (E := E) K k
      (vr k) count (ds k) i) T) =
      vector count (w T) := fun i T => vector_congr' _ _ _ fun g hg => openCopy_eq K i _ w vr hvr
          ds T g hg
  simp only [hcopy]
  refine draw_step_later prims F reply fuel (fun i => C.terms.mapM fun T =>
      roSetup prims (.copy (vector count (w T))))
    (fun i => FrameR.copyHashes prims count w) _ event s₁ hn₁ ε fun cs s₂ hcs hn₂ hle₂ hfr₂ => ?_
  obtain ⟨h₂, hg₂, ha₂⟩ : ∃ h₂, Good prims h₂ ∧ Agrees h₂ s₂ := ⟨hashOf prims s₂, good_hashOf prims
      s₂,
    agrees_hashOf prims hn₂⟩
  have hcs' : ∀ i, cs i = C.terms.map fun T => seedOf prims h₂ (.copy (vector count (w T))) :=
    fun i => by rw [hcs h₂ s₂ hg₂ le_rfl ha₂ i, D_mapM]; simp only [D_roSetup]
  have hds' : ∀ i, ds i = C.terms.map fun T => seedOf prims h₂ (.copy (vector count (vr i T))) :=
    fun i => by rw [hds h₂ s₂ hg₂ hle₂ ha₂ i, D_mapM]; simp only [D_roSetup]
  have hcheck : ∀ i, repCheck K i (fun k => repOutbox (E := E) K k (vr k) count (ds k) i)
      (cs i) := fun i => by
    rw [hcs' i]
    refine repCheck_honest K i count vr ds (fun T => seedOf prims h₂ (.copy (vector count (w T))))
        (fun j => by simp [hds' j])
      fun j T hj => ?_
    rw [hds' j, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem
        (mem_terms T))]
    simp only [Option.map_some, List.getElem_idxOf]
    rw [vector_congr' count _ _ fun g hg => hvr j T g hj hg]
  simp only [require_bind_of (hcheck _), pure_bind]
  refine h _ (fun i g hg => Finset.sum_congr rfl fun T _ => openCopy_eq K i _ w vr hvr ds T g hg)
      s₂ hn₂
    (hle₁.trans hle₂) fun q hq => (hfr₂ q hq).trans (hfr₁ q hq)

end RepSteps

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RerandStep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

/-- An honest real `Rerand`, a peer reshare of the owner sums. -/
theorem rerand_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (mode : ReshareMode)
    (V : C.Party → Shares C Bit) (n : ℕ) (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i,
        (st i).label = lab)
    (g : C.Party → Shares C Bit × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (z : Shares C Bit), (∀ k, ∑ T, z T k = ∑ i, ownerSum K (localContext i) (V i) k) →
      ∀ (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let y ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((fun T k => if i ∈ C.holders T ∧ k < n then z T k else 0),
          ⟨recordMode K .peer i (st i).history (fun T k => if i ∈ C.holders T ∧ k < n then z T k
              else 0) n,
            lab + 1, (st i).tag⟩)) >>= hybridHonestRounds F reply fuel)).run' s'}[event y] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => ((realRunBuildingBlocks prims.hash K (prssCtx keys kT kP i) mode).rerand (V i) n).run
              (st i) >>=
        g i) >>= hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε := by
  simp only [realRerand_run, hL]
  refine draw_step prims F reply _ _ (fun i => FrameR.prssDraw _ _ ThresholdLeanXmssSecurity.FrameR.prgBits _ _ _) _ event s
      hn ε
    fun h₀ s' _ _ hn' hle hfr => ?_
  simp only [D_prssDraw]
  set rr := fun T => D prims h₀ (roPrgBits (.term T) (kT T) lab 0 n)
  set zz := fun p => D prims h₀ (roPrgBits (.pair p) (kP p) lab 0 n)
  simp only [reshare_run, bind_assoc, pure_bind]
  rw [honestRounds_exchange F reply fuel (fun i => reshareOut K (prssCtx keys kT kP i) (bitCodec prims.hash)
    (honestR rr i) (honestZ zz i) (ownerSum K (prssCtx keys kT kP i) (V i)) n) _
    fun k j => isAbort_reshareOut K _ (bitCodec_roundTrip prims.hash) _ _ _ _ _ _]
  set Z := honestShare K (prssCtx keys kT kP) rr zz (fun i => ownerSum K (prssCtx keys kT kP i)
      (V i))
  have hz : ∀ i, reshareZ K (prssCtx keys kT kP i) (bitCodec prims.hash) (honestR rr i) (honestZ zz i)
      (ownerSum K (prssCtx keys kT kP i) (V i)) n
        (fun k => reshareOut K (prssCtx keys kT kP k) (bitCodec prims.hash) (honestR rr k) (honestZ zz k)
          (ownerSum K (prssCtx keys kT kP k) (V k)) n i) =
      fun T k => if i ∈ C.holders T ∧ k < n then Z T k else 0 := fun i => funext fun T => funext
          fun k =>
    reshareZ_honest K (prssCtx keys kT kP) rr zz (fun i => ownerSum K (prssCtx keys kT kP i)
        (V i)) (bitCodec prims.hash)
      (bitCodec_roundTrip prims.hash) (fun _ => rfl) n i T k
  simp only [hz, nextLabel, hL, prssCtx_self]
  exact h Z (fun k => sum_honestShare K (prssCtx keys kT kP) rr zz
    (fun i => ownerSum K (prssCtx keys kT kP i) (V i)) (fun _ => rfl) k) s' hn' hle hfr

/-- The owner sums of views that agree on the held terms sum to the shared value. -/
theorem sum_ownerSum (Vv : C.Party → Shares C Bit) (W : Shares C Bit)
    (hV : ∀ i T, i ∈ C.holders T → Vv i T = W T)
    (k : ℕ) : ∑ i, ownerSum K (localContext i) (Vv i) k = shareValue W k := by
  unfold ownerSum shareValue
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := K.owner)
    (fun _ _ => Finset.mem_univ _) (f := fun T => W T k)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun T hT => ?_
  · ext T; rw [Finset.mem_filter, Finset.mem_filter]; simp [localContext]
  · have hT' : K.owner T = i := by simpa [localContext] using (Finset.mem_filter.mp hT).2
    rw [hV i T (hT' ▸ K.owner_held T)]

end RerandStep

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Lifted

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

theorem liftedPart_nil (part : Tuple C → Shares C Bit) (T : C.Term) (k : ℕ) :
    liftedPart (E := E) [] part T k = 0 := by
  simp [liftedPart]

theorem liftedPart_cons (τ : Tuple C) (Ts : List (Tuple C)) (part : Tuple C → Shares C Bit)
    (T : C.Term) (k : ℕ) :
    liftedPart (E := E) (τ :: Ts) part T k =
      if k < τ.count then algebraMap Bit E (part τ T k) else liftedPart Ts part T
          (k - τ.count) := by
  unfold liftedPart
  rw [List.flatMap_cons]
  split_ifs with hk
  · rw [getD_append_of_lt _ _ _ _ (by simp [vector]; exact hk)]
    simp [vector, List.getD_eq_getElem?_getD, hk]
  · rw [getD_append_of_le _ _ _ _ (by simp [vector]; omega)]
    simp [vector]

/-- Tuples that agree at the held terms give the same lifted vectors there. -/
theorem liftedPart_agree' (i : C.Party) : ∀ (vs Ts : List (Tuple C)) (hlen : vs.length = Ts.length),
    (∀ m (hm : m < Ts.length), TupleAgrees i (vs[m]'(by rw [hlen]; exact hm)) Ts[m]) →
    ∀ T, i ∈ C.holders T → liftedPart (E := E) vs (·.x) T = liftedPart Ts (·.x) T ∧
      liftedPart (E := E) vs (·.y) T = liftedPart Ts (·.y) T ∧ liftedPart (E := E) vs
          (·.z) T = liftedPart Ts (·.z) T
  | [], [], _, _, T, _ => ⟨rfl, rfl, rfl⟩
  | v :: vs, τ :: Ts, hlen, hag, T, hT => by
    have h0 := hag 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨hxyz, hc, -⟩ := h0
    obtain ⟨hx, hy, hz⟩ := hxyz T hT
    obtain ⟨ihx, ihy, ihz⟩ := liftedPart_agree' i vs Ts (by simpa using hlen)
      (fun m hm => by have := hag (m + 1) (by simpa using hm); simpa [List.getElem_cons_succ] using
          this) T hT
    refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩ <;>
      simp only [liftedPart_cons, hc, hx, hy, hz, ihx, ihy, ihz]

/-- Products give lifted vectors whose shared values multiply. -/
theorem liftedPart_product : ∀ (Ts : List (Tuple C)), (∀ τ ∈ Ts, IsProduct τ) → ∀ k,
    ∑ T, liftedPart (E := E) Ts (·.z) T k = (∑ T, liftedPart (E := E) Ts
        (·.x) T k) * ∑ T, liftedPart (E := E) Ts (·.y) T k
  | [], _, k => by simp [liftedPart_nil]
  | τ :: Ts, hp, k => by
    simp only [liftedPart_cons]
    split_ifs with hk
    · have := hp τ (List.mem_cons_self ..) k hk
      unfold shareValue at this
      rw [← map_sum, ← map_sum, ← map_sum, this, map_mul]
    · exact liftedPart_product Ts (fun τ' h => hp τ' (List.mem_cons_of_mem _ h)) _

end Lifted

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section CheckAny

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem check_zero_run {κ : Type} {G : OracleSpec κ} (ctx : Context C)
    (buildingBlocks : CheckBuildingBlocks (RoSpec hs C) C E G)
    (tuples : List (Tuple C)) (h0 : (tuples.map (·.count)).sum = 0) (st : RunState C) :
    (check prims.hash K ctx buildingBlocks tuples).run st = pure ((), st) := by
  simp [check, h0]

/-- An honest real check of correct tuples, with no tuple or with some tuples. -/
theorem real_check_any [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R)
    (tuples : C.Party → List (Tuple C)) (cnt : ℕ) (hcnt : ∀ i, ((tuples i).map (·.count)).sum = cnt)
    (LX LY LZ : Shares C E)
    (hag : ∀ i T, i ∈ C.holders T → liftedPart (E := E) (tuples i) (·.x) T = LX T ∧
      liftedPart (E := E) (tuples i) (·.y) T = LY T ∧ liftedPart (E := E) (tuples i) (·.z) T = LZ T)
    (hprod : ∀ k, ∑ T, LZ T k = (∑ T, LX T k) * ∑ T, LY T k)
    (hist : C.Party → C.Term → List Bit) (hh : HistAgree hist) (lab tg Lk c : ℕ) (Ks : Finset Seed)
    (hLk : Lk ≤ lab) (hKs : Ks.card ≤ c) (s : hs.QueryCache) (hn : NoMpc prims s)
        (hcs : CacheOK prims Ks Lk s) (fuel : ℕ)
    (g : C.Party → Unit × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ) (ε : ℝ≥0∞)
    (h : ∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ c + checkKeys cnt → CacheOK prims Ks' (lab + checkLabels cnt) s' → NoMpc prims s'
          → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((), ⟨hist' i, lab + checkLabels cnt, tg⟩)) >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => (check prims.hash K (prssCtx keys kT kP i) (realCheckBuildingBlocks prims.hash K
              (prssCtx keys kT kP i))
        (tuples i)).run ⟨hist i, lab, tg⟩ >>= g i) >>=
          hybridHonestRounds F reply (fuel + checkLabels cnt))).run' s}[event z] ≤ δ * checkCost E
              c cnt Ks.card + ε := by
  by_cases hpos : cnt = 0
  · have h0 : ∀ i, ((tuples i).map (·.count)).sum = 0 := fun i => by rw [hcnt i, hpos]
    simp only [check_zero_run _ _ _ _ _ (h0 _), pure_bind, checkCost, checkLabels, checkKeys,
        ite_eq_left hpos, mul_zero, zero_add,
      Nat.add_zero] at h ⊢
    exact h hist Ks s (by omega) (hcs.mono_label hLk) hn le_rfl
  · simp only [checkCost, checkLabels, checkKeys, ite_eq_right hpos] at h ⊢
    rw [mul_add δ _ (chalErr E (c + 1) (halvings cnt + 1)), add_assoc]
    exact real_check_bound prims K keys kT kP F reply tuples cnt hcnt hpos LX LY LZ hag hprod hist
        hh lab tg Lk c Ks
      hLk hKs s hn hcs fuel (fun i st => g i ((), st)) event δ hδ ε h

end CheckAny

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Tail

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [Fintype E] [DecidableEq E] in
theorem histAgree_recordMode (mode : ReshareMode) (h : C.Party → C.Term → List Bit)
    (hh : HistAgree h)
    (zv : C.Party → Shares C Bit) (Z : Shares C Bit) (n : ℕ)
    (hz : ∀ i T g, i ∈ C.holders T → g < n → zv i T g = Z T g) :
    HistAgree (fun i => recordMode K mode i (h i) (zv i) n) := by
  intro T i hi j hj
  simp only [recordMode, ite_eq_left hi, ite_eq_left hj, hh T i hi j hj]
  congr 1
  refine List.flatMap_congr fun g hg => ?_
  have hg' : g < n := List.mem_range.1 (List.mem_filter.1 hg).1
  simp only [Function.comp_apply, hz i T g hi hg', hz j T g hj hg']

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem openRep_prssCtx {κ : Type} {G : OracleSpec κ} (i : C.Party) :
    openRep prims.hash (G := G) K (prssCtx keys kT kP i) = openRep prims.hash K (localContext i) := rfl

theorem map_count_of_agree (i : C.Party) (vs Ts : List (Tuple C)) (hlen : vs.length = Ts.length)
    (hag : ∀ m (hm : m < Ts.length), TupleAgrees i (vs[m]'(by rw [hlen]; exact hm)) Ts[m]) :
    vs.map (·.count) = Ts.map (·.count) :=
  List.ext_getElem (by simp [hlen]) fun m h₁ h₂ => by
    simp only [List.getElem_map]
    exact (hag m (by simpa using h₂)).2.1

/-- The tail of an honest real batch: `Rerand`, the check and `OpenRep`.
Every operator gets the outputs of the circuits. -/
theorem tail_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (mode : ReshareMode)
    (jobs : List Circuit) (x : C.Party → List (C.Term → List Bit))
    (p : C.Party → List (C.Term → List Bit) × List (Tuple C)) (W : List (C.Term → List Bit))
        (Ts : List (Tuple C))
    (hinv : LayerInv jobs x (depth jobs) p W Ts) (cnt : ℕ)
    (hcnt : (Ts.map (·.count)).sum + (outputsOf jobs).length = cnt)
    (hist : C.Party → C.Term → List Bit) (hh : HistAgree hist) (lab tg Lk c : ℕ) (Ks : Finset Seed)
    (hLk : Lk ≤ lab) (hKs : Ks.card ≤ c) (s : hs.QueryCache) (hn : NoMpc prims s)
        (hcs : CacheOK prims Ks Lk s) (fuel : ℕ)
    (g : C.Party → List (List Bit) × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ) (ε : ℝ≥0∞)
    (h : ∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ c + checkKeys cnt → CacheOK prims Ks' (lab + 1 + checkLabels cnt) s' → NoMpc prims
          s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (mainOutputs jobs x, ⟨hist' i, lab + 1 + checkLabels cnt, tg⟩))
            >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (tailBody K (realRunBuildingBlocks prims.hash K (prssCtx keys kT kP i) mode) jobs
          (p i)).run
        ⟨hist i, lab, tg⟩ >>= g i) >>= hybridHonestRounds F reply
            (fuel + 1 + checkLabels cnt + 1))).run' s}[event z] ≤
      δ * checkCost E c cnt Ks.card + ε := by
  set n := (outputsOf jobs).length with hn_def
  simp only [tailBody, StateT.run_bind, bind_assoc]
  refine rerand_step prims K keys kT kP F reply (fuel + 1 + checkLabels cnt) mode
    (fun i => outputShares K jobs (p i).1) n _ lab (fun _ => rfl) _ event s hn _ fun z hz s₁ hn₁
        hle₁ hfr₁ => ?_
  dsimp only
  have hO : ∀ i T, i ∈ C.holders T → outputShares K jobs (p i).1 T = outputShares K jobs W T :=
    fun i T h => outputShares_congr K jobs _ _ T (hinv.agree i T h)
  have hsum : ∀ k, ∑ T, z T k = shareValue (outputShares K jobs W) k := fun k => by
    rw [hz k, sum_ownerSum K _ _ hO]
  set zv : C.Party → Shares C Bit := fun i T k => if i ∈ C.holders T ∧ k < n then z T k else 0 with
      hzv
  set w : Shares C Bit := fun T k => if k < n then z T k else 0 with hw
  set Ts' := Ts ++ [(⟨outputShares K jobs W, one K, w, n, .peer⟩ : Tuple C)] with hTs'
  have hlen' : ∀ i, ((p i).2 ++ [(⟨outputShares K jobs (p i).1, one K, zv i, n, .peer⟩ : Tuple
      C)]).length = Ts'.length :=
    fun i => by simp [hTs', hinv.length_tuples]
  have hag' : ∀ i, ∀ m (hm : m < Ts'.length), TupleAgrees i
      (((p i).2 ++ [(⟨outputShares K jobs (p i).1, one K, zv i, n, .peer⟩ : Tuple C)])[m]'(by
          rw [hlen' i]; exact hm)) Ts'[m] :=
    fun i => tupleAgrees_append i _ _ _ _ (hinv.length_tuples i) (hinv.agree_tuples i)
      ⟨fun T hT => ⟨hO i T hT, rfl, funext fun g => by simp [hzv, hw, hT]⟩, rfl, rfl⟩
  have hprodTs : ∀ τ ∈ Ts', IsProduct τ := by
    intro τ hτ
    rcases List.mem_append.1 hτ with hτ | hτ
    · exact hinv.product τ hτ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      intro g hg
      rw [shareValue_one, mul_one, ← hsum g]
      simp only [shareValue, hw, ite_eq_left hg]
  have hcnt' : ∀ i, (((p i).2 ++ [(⟨outputShares K jobs (p i).1, one K, zv i, n, .peer⟩ : Tuple
      C)]).map (·.count)).sum = cnt :=
    fun i => by
      rw [map_count_of_agree i _ _ (hlen' i) (hag' i), hTs', List.map_append, List.sum_append, ←
          hcnt]
      simp
  have hh₁ := histAgree_recordMode K .peer hist hh zv z n (fun i T g hi hg => by simp [hzv, hi, hg])
  simp only [realRunBuildingBlocks]
  rw [show fuel + 1 + checkLabels cnt = (fuel + 1) + checkLabels cnt from rfl]
  refine real_check_any prims K keys kT kP F reply _ cnt hcnt' (liftedPart Ts' (·.x))
      (liftedPart Ts' (·.y))
    (liftedPart Ts' (·.z)) (fun i T hT => liftedPart_agree' i _ Ts' (hlen' i) (hag' i) T hT)
    (liftedPart_product Ts' hprodTs) _ hh₁ (lab + 1) tg Lk c Ks (by omega) hKs s₁ hn₁
        (cacheOK_of_frame hcs hfr₁)
    (fuel + 1) _ event δ hδ ε fun hist' Ks' s₂ hKs₂ hs₂ hn₂ hle₂ => ?_
  dsimp only
  simp only [StateT.run_lift, bind_assoc, pure_bind, openRep_prssCtx]
  refine openRep_step prims K F reply fuel zv w n (fun i T g hi hg => by simp [hzv, hw, hi, hg]) _
      event s₂ hn₂ ε
    fun V hV s₃ hn₃ hle₃ hfr₃ => ?_
  have hA : ∀ i, assemble jobs (V i) = mainOutputs jobs x := fun i =>
    assemble_eq K jobs x p W Ts hinv (V i) fun g hg => by
      rw [hV i g hg, ← hsum g]; simp only [hw]; exact Finset.sum_congr rfl fun T _ => ite_eq_left hg
  simp only [hA]
  have hs₃ : CacheOK prims Ks' (lab + 1 + checkLabels cnt) s₃ := cacheOK_of_frame hs₂ hfr₃
  exact h hist' Ks' s₃ hKs₂ hs₃ hn₃ (hle₁.trans (hle₂.trans hle₃))

end Tail

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Batch

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

theorem layers_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (mode : ReshareMode)
    (jobs : List Circuit) (x : C.Party → List (C.Term → List Bit)) :
    ∀ (k l : ℕ) (p : C.Party → List (C.Term → List Bit) × List (Tuple C)) (W : List
        (C.Term → List Bit))
      (Ts : List (Tuple C)), l + k = depth jobs → LayerInv jobs x l p W Ts →
      (Ts.map (·.count)).sum = ((List.range l).map fun l' => (gatesAt jobs l').length).sum →
      ∀ (hist : C.Party → C.Term → List Bit), HistAgree hist → ∀ (lab tg Lk c : ℕ)
          (Ks : Finset Seed),
      Lk ≤ lab → Ks.card ≤ c → ∀ (s : hs.QueryCache), NoMpc prims s → CacheOK prims Ks Lk s → ∀
          (fuel : ℕ)
      (g : C.Party → List (List Bit) × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
      (event : (C.Party → Option α) → Prop) (δ : ℝ≥0∞), (event (fun _ => none) → 1 ≤ δ) → ∀
          (ε : ℝ≥0∞),
      (∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
        Ks'.card ≤ c + checkKeys (tupleCount jobs) →
        CacheOK prims Ks' (lab + k + 1 + checkLabels (tupleCount jobs)) s' → NoMpc prims s' → s ≤
            s' →
        Pr{let z ← (simulateQ (prims.localAnswer)
          (honestStart (fun i => g i (mainOutputs jobs x, ⟨hist' i, lab + k + 1 + checkLabels
              (tupleCount jobs), tg⟩)) >>=
            hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => ((List.range' l k).foldlM (layerBody K (realRunBuildingBlocks prims.hash K
            (prssCtx keys kT kP i) mode) jobs)
          (p i)).run ⟨hist i, lab, tg⟩ >>= fun q =>
            (tailBody K (realRunBuildingBlocks prims.hash K (prssCtx keys kT kP i) mode) jobs q.1).run q.2 >>=
                g i) >>=
          hybridHonestRounds F reply (fuel + k * mode.rounds + 1 + checkLabels
              (tupleCount jobs) + 1))).run' s}[event z] ≤
        δ * checkCost E c (tupleCount jobs) Ks.card + ε := by
  intro k
  induction k with
  | zero =>
    intro l p W Ts hl hinv hTs hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    simp only [List.range'_zero, List.foldlM_nil, StateT.run_pure, pure_bind, zero_mul,
        Nat.add_zero] at h ⊢
    rw [Nat.add_zero] at hl
    subst hl
    exact tail_bound prims K keys kT kP F reply mode jobs x p W Ts hinv (tupleCount jobs)
      (by rw [hTs, tupleCount_eq]) hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
  | succ k ih =>
    intro l p W Ts hl hinv hTs hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    rw [List.range'_succ, show fuel + (k + 1) * mode.rounds + 1 + checkLabels
        (tupleCount jobs) + 1 =
      (fuel + k * mode.rounds + 1 + checkLabels (tupleCount jobs) + 1) + mode.rounds by ring]
    simp only [List.foldlM_cons, layerBody, StateT.run_bind, bind_assoc, pure_bind]
    refine mult_step prims K keys kT kP F reply _ mode (fun i => layerX K jobs l (p i).1)
      (fun i => layerY K jobs l (p i).1) (gatesAt jobs l).length _ lab (fun _ => rfl) _ event s hn _
      fun z hz s₁ hn₁ hle₁ hfr₁ => ?_
    dsimp only
    have hinv' := layerInv_step K jobs x mode l p W Ts hinv z hz
    simp only [realRunBuildingBlocks] at hinv' ⊢
    refine ih (l + 1) _ _ _ (by omega) hinv' ?_ _
      (histAgree_recordMode K mode hist hh _ z _ fun i T g hi hg => by simp [hi, hg])
          (lab + 1) tg Lk c Ks
      (by omega) hKs s₁ hn₁ (cacheOK_of_frame hcs hfr₁) fuel g event δ hδ ε fun hist' Ks' s' h1 h2
          h3 h4 => ?_
    · rw [List.map_append, List.sum_append, hTs, List.range_succ, List.map_append, List.sum_append]
      simp
    · have hlab : lab + 1 + k + 1 + checkLabels (tupleCount jobs) = lab + (k + 1) + 1 + checkLabels
        (tupleCount jobs) := by
        ring
      rw [hlab] at h2 ⊢
      exact h hist' Ks' s' h1 h2 h3 (hle₁.trans h4)

end Batch

end ThresholdLeanXmssSecurity

