module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Main
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGen
public import ThresholdLeanXmssDkg.Proofs.Dealer
public import ThresholdLeanXmssDkg.Proofs.SeedGen.PrssRand

/-!
# The ceremonies of a tree

The statement of the tree ceremonies against the dealer (`realTree`, `idealTree`,
`jointTreeRun`), the frame of the coin cells, and the honest runs of the building blocks.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

open scoped ENNReal

attribute [local instance] Classical.propDecidable

section TreeStatement

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The real ceremonies of a tree on dealt keys as a local computation. -/
def realTree (top : HeldTop) (tree : Tree) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) : OracleComp (LocalSpec hs C) (C.Party → Option TreeOutput) :=
  honestStart (fun i => (newTree prims.hash K circuits settings i
      (dealtKeys parameter seeds pairKeys i) top tree :
      PartyM (RoSpec hs C) C E RealSpec TreeOutput)) >>=
    hybridHonestRounds (noFunctionality) (fun l => l.elim) (setupRounds + ceremonyFuel circuits
        settings)

/-- The dealer of a tree as a local computation, with its output at every operator. -/
def idealTree (parameter : PublicParam) (seeds : C.Term → Seed) (top : HeldTop) (tree : Tree) :
    OracleComp (LocalSpec hs C) (C.Party → Option TreeOutput) :=
  (fun r (_ : C.Party) => r.1) <$> dealerCeremony prims.hash circuits settings parameter seeds top
    tree

/-- The dealer of a tree, then the real ceremonies of the tree, from the cache `s`.
The first output is the real one. -/
def jointTreeRun (top : HeldTop) (tree : Tree) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (s : hs.QueryCache) : ProbComp ((C.Party → Option TreeOutput) ×
        (C.Party → Option TreeOutput)) :=
  (simulateQ (prims.localAnswer) (idealTree prims circuits settings parameter seeds top tree >>=
    fun a => realTree prims K circuits settings top tree parameter seeds pairKeys >>= fun z =>
      pure (z, a))).run' s

end TreeStatement

/-! ## Tree completeness, the PRSS setup of an honest ceremony -/

section PrssSetup

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C) {I O L R α : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prssSetup_eq (i : C.Party) :
    (prssSetup prims.hash i : PartyM (RoSpec hs C) C E (CallSpec I O) (PrssKeys C)) =
      localStep (liftComp sampleParts _) >>= fun own =>
        commitRevealEcho prims.hash .prss i own >>= fun keys => pure ⟨keys.2.1, keys.2.2⟩ := rfl

end PrssSetup

/-! ## Tree completeness, the real building blocks with `H` fixed -/

section RealBuildingBlocks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) {κ : Type}
        {G : OracleSpec κ}

/-- The draw of a codec as queries of `PRG` in the oracles of `H` and `PRG`. -/
abbrev RoDraw (hs : OracleSpec ι) (C : Committee) (R : Type) :=
  KeyName C → Seed → ℕ → ℕ → ℕ → OracleComp (RoSpec hs C) (ℕ → R)

/-- The terms `r_T` that operator `ctx.self` draws in round `ρ`. -/
def termDraws {R : Type} [Zero R] (ctx : Context C) (draw : RoDraw hs C R) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (List (ℕ → R)) :=
  C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then draw (.term T) (ctx.prss.term T) ρ idx count else pure fun
        _ => 0

/-- The pair streams `Z_ij` that operator `ctx.self` draws in round `ρ`. -/
def pairDraws {R : Type} [Zero R] (ctx : Context C) (draw : RoDraw hs C R) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (List (ℕ → R)) :=
  C.parties.mapM fun j => if h : j = ctx.self then pure fun _ => 0
    else draw (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j) ρ idx count

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prssRandomness_eq {R : Type} [Zero R] (ctx : Context C) (codec : Codec (RoSpec hs C) C E R)
    (draw : RoDraw hs C R)
    (hdraw : ∀ name key ρ idx count, codec.draw name key ρ idx count =
      liftComp (draw name key ρ idx count) (LocalSpec hs C))
    (idx count : ℕ) :
    (prssRandomness (G := G) ctx codec idx count) = (do
      let ρ ← freshLabel
      let r ← StateT.lift (oracleStep (termDraws ctx draw ρ idx count))
      let Z ← StateT.lift (oracleStep (pairDraws ctx draw ρ idx count))
      pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)) := by
  have hlift : ∀ (c : Prop) [Decidable c] (x : OracleComp (RoSpec hs C) (ℕ → R)) (v : ℕ → R),
      liftComp (if c then x else pure v) (LocalSpec hs C) =
        if c then liftComp x (LocalSpec hs C) else pure v := by
    intro c _ x v; split_ifs <;> simp
  have hdlift : ∀ (c : Prop) [Decidable c] (x : ¬ c → OracleComp (RoSpec hs C) (ℕ → R))
      (v : ℕ → R), liftComp (if h : c then pure v else x h) (LocalSpec hs C) =
        if h : c then pure v else liftComp (x h) (LocalSpec hs C) := by
    intro c _ x v; split_ifs <;> simp
  simp only [prssRandomness, termDraws, pairDraws, oracleStep, liftComp_mapM, hlift, hdlift, hdraw]

end RealBuildingBlocks

/-! ### An honest peer reshare -/

section HonestReshare

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) {R : Type} [Field R]

/-- The terms of an honest PRSS round at operator `i`. -/
def honestR (rr : C.Term → ℕ → R) (i : C.Party) : Shares C R :=
  fun T => if i ∈ C.holders T then rr T else fun _ => 0

/-- The pair streams of an honest PRSS round at operator `i`. -/
def honestZ (zz : C.Pair → ℕ → R) (i : C.Party) : C.Party → ℕ → R :=
  fun j => if hj : j = i then fun _ => 0 else zz (C.pairOf i j (Ne.symm hj))

variable (ctx : C.Party → Context C) (rr : C.Term → ℕ → R) (zz : C.Pair → ℕ → R)
    (v : C.Party → ℕ → R)

/-- The sharing that an honest peer reshare gives, before the restriction to the held terms. -/
def honestShare (T : C.Term) (g : ℕ) : R :=
  if T ∈ filledTerms K then
    ∑ j ∈ Finset.univ.filter (K.filled · = T), reshareU K (ctx j) (honestR rr j) (honestZ zz j)
        (v j) g
  else rr T g

/-- An honest peer reshare shares the sum of the inputs (GS20, Lemma 4, with no corrupt
operator). -/
theorem sum_honestShare [CharP R 2] (hctx : ∀ i, (ctx i).self = i) (g : ℕ) :
    ∑ T, honestShare K ctx rr zz v T g = ∑ i, v i g := by
  set u := fun j => reshareU K (ctx j) (honestR rr j) (honestZ zz j) (v j) g
  have hfill : ∑ T ∈ filledTerms K, ∑ j ∈ Finset.univ.filter (K.filled · = T), u j = ∑ j, u j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := filledTerms K) (g := K.filled)
      (fun j _ => by simp [filledTerms])]
  have hpairs : ∑ j : C.Party, ∑ k ∈ Finset.univ.erase (ctx j).self, honestZ zz j k g = 0 := by
    have := sum_pairs_eq_zero (R := R) (C := C) Finset.univ fun p => zz p g
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [dite_eq_left rfl, add_zero, hctx]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp only [honestZ, dite_eq_right hki, dite_eq_right (Ne.symm hki)]
  have hown : ∑ j : C.Party, ∑ T ∈ Finset.univ.filter (fun T => T ∉ filledTerms K ∧ K.owner T =
      (ctx j).self),
      honestR rr j T g = ∑ T ∈ Finset.univ.filter (· ∉ filledTerms K), rr T g := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (· ∉ filledTerms K))
      (t := Finset.univ) (g := K.owner) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hctx, Finset.filter_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := (Finset.mem_filter.mp hT).2
    simp only [honestR, ite_eq_left (hT'.2 ▸ K.owner_held T)]
  have hu : ∑ j, u j = ∑ i, v i g + ∑ T ∈ Finset.univ.filter (· ∉ filledTerms K), rr T g := by
    simp only [u, reshareU, Finset.sum_add_distrib, hpairs, add_zero, hown]
  unfold honestShare
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, hfill, hu, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each honest operator gets its held terms of `honestShare`. -/
theorem reshareZ_honest (codec : Codec (RoSpec hs C) C E R) (hcodec : CodecRoundTrip codec)
    (hctx : ∀ i, (ctx i).self = i)
    (count : ℕ) (i : C.Party) (T : C.Term) (g : ℕ) :
    reshareZ K (ctx i) codec (honestR rr i) (honestZ zz i) (v i) count
        (fun k => reshareOut K (ctx k) codec (honestR rr k) (honestZ zz k) (v k) count i) T g =
      if i ∈ C.holders T ∧ g < count then honestShare K ctx rr zz v T g else 0 := by
  unfold reshareZ honestShare
  rw [hctx]
  by_cases hiT : i ∈ C.holders T
  · by_cases hg : g < count
    · have h1 : ¬ (i ∉ C.holders T ∨ count ≤ g) := by simp [hiT]; omega
      rw [ite_eq_right h1, ite_eq_left (show i ∈ C.holders T ∧ g < count from ⟨hiT, hg⟩)]
      by_cases hT : T ∈ filledTerms K
      · simp only [hT, ite_true]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjT : K.filled j = T := (Finset.mem_filter.mp hj).2
        by_cases hji : j = i
        · rw [ite_eq_left hji, hji]
        · rw [ite_eq_right hji]
          have h2 : j ≠ (ctx j).self → False := fun h => h (hctx j).symm
          simp only [reshareOut, hctx, ne_eq, Ne.symm hji, not_false_eq_true, hjT, hiT, and_self,
              ite_true]
          rw [(hcodec _ g).1, List.getD_eq_getElem?_getD, vector, List.getElem?_map,
              List.getElem?_range hg]
          rfl
      · simp [hT, honestR, hiT]
    · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right (by tauto)]
  · rw [ite_eq_left (Or.inl hiT), ite_eq_right (by tauto)]

end HonestReshare

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RunFacts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A run of computations of `H` and `PRG` of all operators gives the values with one `H` that is
`Th` on the inputs of the MPC and agrees with the final cache. -/
theorem localRun_D {β : Type} {n : ℕ} (oa : Fin n → OracleComp (RoSpec hs C) β) (s : hs.QueryCache)
    (hcs : NoMpc prims s)
    (z) (hz : z ∈ support ((simulateQ (prims.localAnswer)
      (OverPermutation.sequenceFin fun i => liftComp (oa i) (LocalSpec hs C))).run s)) :
    s ≤ z.2 ∧ NoMpc prims z.2 ∧ ∃ h, Good prims h ∧ Agrees h z.2 ∧ ∀ i, z.1 i = D prims h
        (oa i) := by
  obtain ⟨hle, hn, hsupp⟩ := localRun_support _ s z hz
  have hn' := hn hcs
  refine ⟨hle, hn', hashOf prims z.2, good_hashOf prims z.2, agrees_hashOf prims hn', ?_⟩
  have := hsupp _ (good_hashOf prims z.2) (agrees_hashOf prims hn')
  rw [simulateQ_sequenceFin] at this
  simp only [simulateQ_fixedLocal_liftComp] at this
  rw [sequenceFin_pure] at this
  simp only [support_pure, Set.mem_singleton_iff] at this
  intro i
  rw [this]

/-- A run of one computation of `H` and `PRG`. -/
theorem localRun_D_one {β : Type} (oa : OracleComp (RoSpec hs C) β) (s : hs.QueryCache)
    (hcs : NoMpc prims s)
    (z) (hz : z ∈ support ((simulateQ (prims.localAnswer) (liftComp oa (LocalSpec hs C))).run s)) :
    s ≤ z.2 ∧ NoMpc prims z.2 ∧ ∃ h, Good prims h ∧ Agrees h z.2 ∧ z.1 = D prims h oa := by
  obtain ⟨hle, hn, hsupp⟩ := localRun_support _ s z hz
  have hn' := hn hcs
  refine ⟨hle, hn', hashOf prims z.2, good_hashOf prims z.2, agrees_hashOf prims hn', ?_⟩
  have := hsupp _ (good_hashOf prims z.2) (agrees_hashOf prims hn')
  rw [simulateQ_fixedLocal_liftComp] at this
  simpa using this

/-- A coin key or an expansion, the cells that the bounds of the checks track. -/
def IsCoin (q : ι) : Prop := (∃ k idx, q = prims.setupCell (.expand k idx)) ∨
  (∃ tag ρ v, q = prims.setupCell (.coinKey tag ρ v))

/-- A computation of `H` and `PRG` that keeps the coin entries of the cache. -/
def FrameR {β : Type} (oa : OracleComp (RoSpec hs C) β) : Prop :=
  ∀ s z, z ∈ support ((simulateQ (prims.hashAnswer + prims.prgAnswer) oa).run s) →
    ∀ q, IsCoin prims q → z.2 q = s q

/-- A local computation that keeps the coin entries of the cache. -/
def FrameL {β : Type} (oa : OracleComp (LocalSpec hs C) β) : Prop :=
  ∀ s z, z ∈ support ((simulateQ (prims.localAnswer) oa).run s) → ∀ q, IsCoin prims q →
    z.2 q = s q

variable {prims}

theorem FrameR.pure {β : Type} (b : β) : FrameR prims (pure b : OracleComp (RoSpec hs C) β) := by
  intro s z hz q _
  simp at hz; rw [hz]

theorem FrameR.bind {β γ : Type} {oa : OracleComp (RoSpec hs C) β}
    {f : β → OracleComp (RoSpec hs C) γ}
    (h : FrameR prims oa) (hf : ∀ b, FrameR prims (f b)) : FrameR prims (oa >>= f) := by
  intro s z hz q hq
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [hf y.1 y.2 z hz q hq, h s y hy q hq]

theorem FrameR.map {β γ : Type} {oa : OracleComp (RoSpec hs C) β} (f : β → γ)
    (h : FrameR prims oa) : FrameR prims (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; exact h.bind fun _ => FrameR.pure _

/-- One query of `H` outside the coin cells keeps the coin entries. -/
theorem FrameR.hashQuery {q : ι} (hq : ¬ IsCoin prims q) :
    FrameR prims (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) := by
  intro s z hz q' hq'
  have hne : q' ≠ q := fun e => hq (e ▸ hq')
  have h1 : simulateQ (prims.hashAnswer + prims.prgAnswer)
      (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) =
        prims.hashAnswer q := (simulateQ_query _ _).trans (id_map _)
  rw [h1] at hz
  cases hf : prims.fixed q with
  | some u =>
    simp only [Dkg.hashAnswer, hf] at hz
    simp at hz; rw [hz]
  | none =>
    simp only [Dkg.hashAnswer, hf] at hz
    exact (randomOracle_support q s z hz).2.2 q' hne

/-- A setup hash outside the coin cells keeps the coin entries. -/
theorem FrameR.roSetup {q : SetupQuery C} (hq : ¬ IsCoin prims (prims.setupCell q)) :
    FrameR prims (roSetup prims q) :=
  (FrameR.hashQuery hq).map _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_isCoin_streamCell (key : Seed) : ¬ IsCoin prims (prims.streamCell key) := by
  rintro (⟨k, idx, h⟩ | ⟨tag, ρ, v, h⟩) <;> cases prims.setupCell_injective h

theorem FrameR.prg (x : PrgInput C) :
    FrameR prims (query (spec := RoSpec hs C) (.inr x) : OracleComp (RoSpec hs C) Bit) := by
  intro s z hz q hq
  have h1 : simulateQ (prims.hashAnswer + prims.prgAnswer)
      (query (spec := RoSpec hs C) (.inr x) : OracleComp (RoSpec hs C) Bit) = prims.prgAnswer x :=
    (simulateQ_query _ _).trans (id_map _)
  rw [h1] at hz
  simp [Primitives.prgAnswer] at hz
  obtain ⟨a, b, hp, rfl⟩ := hz
  have h2 : simulateQ (prims.hashAnswer + prims.prgAnswer)
      (query (spec := RoSpec hs C) (.inl (prims.streamCell x.1.2)) : OracleComp (RoSpec hs C) _) =
        prims.hashAnswer (prims.streamCell x.1.2) := (simulateQ_query _ _).trans (id_map _)
  exact FrameR.hashQuery (prims := prims) (not_isCoin_streamCell x.1.2) s (a, b)
    (by rw [h2]; exact hp) q hq

theorem FrameR.mapM {α β : Type} (f : α → OracleComp (RoSpec hs C) β)
    (hf : ∀ a, FrameR prims (f a)) :
    ∀ l : List α, FrameR prims (l.mapM f)
  | [] => FrameR.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (FrameR.mapM f hf l).bind fun _ => FrameR.pure _

theorem FrameR.ite {β : Type} (c : Prop) [Decidable c] {a b : OracleComp (RoSpec hs C) β}
    (ha : FrameR prims a) (hb : FrameR prims b) : FrameR prims (if c then a else b) := by
  split_ifs <;> assumption

theorem FrameL.liftComp {β : Type} {oa : OracleComp (RoSpec hs C) β} (h : FrameR prims oa) :
    FrameL prims (liftComp oa (LocalSpec hs C)) := by
  intro s z hz
  rw [simulateQ_localAnswer_liftComp] at hz
  exact h s z hz

theorem FrameL.pure {β : Type} (b : β) : FrameL prims (pure b : OracleComp (LocalSpec hs C) β) := by
  intro s z hz q _
  simp at hz; rw [hz]

theorem FrameL.bind {β γ : Type} {oa : OracleComp (LocalSpec hs C) β}
    {f : β → OracleComp (LocalSpec hs C) γ}
    (h : FrameL prims oa) (hf : ∀ b, FrameL prims (f b)) : FrameL prims (oa >>= f) := by
  intro s z hz q hq
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [hf y.1 y.2 z hz q hq, h s y hy q hq]

theorem FrameL.sequenceFin {β : Type} : ∀ {n : ℕ} (f : Fin n → OracleComp (LocalSpec hs C) β),
    (∀ i, FrameL prims (f i)) → FrameL prims (OverPermutation.sequenceFin f)
  | 0, f, _ => by simp only [OverPermutation.sequenceFin]; exact FrameL.pure _
  | n + 1, f, hf => by
    simp only [OverPermutation.sequenceFin]
    exact (hf 0).bind fun _ => (FrameL.sequenceFin _ fun i => hf i.succ).bind fun _ =>
      FrameL.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cacheOK_of_frame {Ks : Finset Seed} {L : ℕ} {s s' : hs.QueryCache}
    (hok : CacheOK prims Ks L s) (h : ∀ q, IsCoin prims q → s' q = s q) :
    CacheOK prims Ks L s' := by
  intro q hq
  refine ⟨fun k idx hk => ?_, fun tag ρ v hk => ?_⟩
  · have hc : IsCoin prims q := Or.inl ⟨k, idx, hk⟩
    exact (hok q (by rw [← h q hc]; exact hq)).1 k idx hk
  · have hc : IsCoin prims q := Or.inr ⟨tag, ρ, v, hk⟩
    exact (hok q (by rw [← h q hc]; exact hq)).2 tag ρ v hk

end RunFacts

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealSteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) {κ : Type}
        {G : OracleSpec κ}

/-- The PRSS outputs that operator `ctx.self` draws in round `ρ`. -/
def prssDraw {R : Type} [Zero R] (ctx : Context C) (draw : RoDraw hs C R) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (PrssOutput C R) := do
  let r ← termDraws ctx draw ρ idx count
  let Z ← pairDraws ctx draw ρ idx count
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
@[simp] theorem oracleStep_pure {α : Type} (a : α) :
    (oracleStep (C := C) (E := E) (G := G) (pure a : OracleComp (RoSpec hs C) α)) = pure a := by
  simp [oracleStep, localStep]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
@[simp] theorem localStep_pure {α : Type} (a : α) :
    (localStep (hs := RoSpec hs C) (C := C) (E := E) (G := G) (pure a)) = pure a := by
  simp [localStep]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_bind {α β : Type} (oa : OracleComp (LocalSpec hs C) α)
    (ob : α → OracleComp (LocalSpec hs C) β) :
    localStep (hs := RoSpec hs C) (C := C) (E := E) (G := G) (oa >>= ob) =
      localStep oa >>= fun a => localStep (ob a) := by
  simp only [localStep, liftComp_bind]
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_lift]

/-- The state after one round label. -/
def nextLabel (st : RunState C) : RunState C := ⟨st.history, st.label + 1, st.tag⟩

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prssRandomness_run {R : Type} [Zero R] (ctx : Context C) (codec : Codec
    (RoSpec hs C) C E R) (draw : RoDraw hs C R)
    (hdraw : ∀ name key ρ idx count, codec.draw name key ρ idx count =
      liftComp (draw name key ρ idx count) (LocalSpec hs C)) (idx count : ℕ)
    {α : Type} (f : PrssOutput C R → RunM (RoSpec hs C) C E G α) (st : RunState C) :
    (prssRandomness ctx codec idx count >>= f).run st =
      oracleStep (prssDraw ctx draw st.label idx count) >>= fun o => (f o).run (nextLabel st) := by
  simp only [prssRandomness_eq ctx codec draw hdraw, prssDraw, freshLabel, bind_assoc,
    oracleStep_bind]
  simp [StateT.run_bind, StateT.run_lift, StateT.run_modifyGet, nextLabel]

def OpenAgreesN (i : C.Party) (v : ℕ → E) (count : ℕ) (inbox : Mail C E) : Prop :=
  ∀ j : C.Party, ∀ g < count, ThresholdLeanXmssSecurity.openShare i v inbox j g =
    ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t), lagrangeFirst K
        (K.point j) l * ThresholdLeanXmssSecurity.openShare i v inbox l g

def openValueN (i : C.Party) (v : ℕ → E) (inbox : Mail C E) : ℕ → E := fun g =>
  ∑ l ∈ Finset.univ.filter (fun l : C.Party => l.val < C.t), lagrangeFirst K 0 l * ThresholdLeanXmssSecurity.openShare i v
      inbox l g

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem openSh_eqN (ctx : Context C) (v : ℕ → E) (count : ℕ) :
    (openSh (hs := RoSpec hs C) (G := G) K ctx v count) = exchange (openOut ctx.self v count) >>=
      fun inbox =>
      require (OpenAgreesN K ctx.self v count inbox) >>= fun _ => pure
          (openValueN K ctx.self v inbox) := rfl

omit [Algebra Bit E] in
theorem openShareN_honest (v : C.Party → ℕ → E) (count : ℕ) (i j : C.Party) (g : ℕ)
    (hg : g < count) :
    ThresholdLeanXmssSecurity.openShare i (v i) (fun k => openOut (E := E) k (v k) count i) j g = v j g := by
  unfold ThresholdLeanXmssSecurity.openShare
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, openOut, Ne.symm hj, Msg.elementAt, vector, hg]

theorem openShN_honest (v : C.Party → ℕ → E) (vals : ℕ → E) (count : ℕ)
    (hv : ∀ g < count, IsShamir K (fun i => v i g) (vals g)) (i : C.Party) :
    OpenAgreesN K i (v i) count (fun k => openOut (E := E) k (v k) count i) ∧
      ∀ g < count, openValueN K i (v i) (fun k => openOut (E := E) k (v k) count i) g = vals g := by
  constructor
  · intro j g hg
    obtain ⟨P, hP, -, hPi⟩ := hv g hg
    simp only [openShareN_honest v count i _ g hg, hPi]
    exact (sum_lagrangeFirst_mul_eval K P hP _).symm
  · intro g hg
    obtain ⟨P, hP, hP0, hPi⟩ := hv g hg
    simp only [openValueN, openShareN_honest v count i _ g hg, hPi]
    rw [sum_lagrangeFirst_mul_eval K P hP, hP0]

omit [Field E] [Algebra Bit E] in
theorem isAbort_openOutboxN (k : C.Party) (v : ℕ → E) (count : ℕ) (j : C.Party) :
    Msg.isAbort (openOut (E := E) k v count j) = false := by
  unfold openOut; split_ifs <;> rfl

end RealSteps

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealRuns

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) {κ : Type}
        {G : OracleSpec κ}
    (prims : Primitives hs C)

/-- The running values after `record` of a peer reshare at operator `i`. -/
def recordPeer {R : Type} (codec : Codec (RoSpec hs C) C E R) (i : C.Party) (h : C.Term → List Bit)
    (z : Shares C R) (count : ℕ) :
    C.Term → List Bit := fun T =>
  if i ∈ C.holders T then
    h T ++ ((List.range count).filter fun g => (filler K .peer T g).isSome).flatMap
        (codec.toBits ∘ z T)
  else h T

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem reshare_run {R : Type} [Field R] (ctx : Context C) (codec : Codec (RoSpec hs C) C E R)
    (r : Shares C R)
    (Zs : C.Party → ℕ → R) (v : ℕ → R) (count : ℕ) (st : RunState C) :
    (reshare (G := G) K ctx codec (r, Zs) v count).run st =
      exchange (reshareOut K ctx codec r Zs v count) >>= fun inbox =>
        pure (reshareZ K ctx codec r Zs v count inbox,
          ⟨recordPeer K codec ctx.self st.history (reshareZ K ctx codec r Zs v count inbox) count,
              st.label, st.tag⟩) := by
  unfold reshare
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun inbox => ?_)
  simp only [record, StateT.run_modify, StateT.run_pure, pure_bind]
  rfl

/-- The products of an extended multiplication as additive shares. -/
def contextProductValues (ctx : Context C) (products : List (Product C E)) : ℕ → E :=
  fun g => match products[g]? with | some p => productShare K ctx p | none => 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realExtendMult_run (ctx : Context C) (products : List (Product C E)) (st : RunState C) :
    ((realCheckBuildingBlocks prims.hash (G := G) K ctx).extendMult products).run st =
      oracleStep (prssDraw ctx (roElementDraw K) st.label 0 products.length) >>= fun o =>
        exchange (reshareOut K ctx (elementCodec prims.hash K) o.1 o.2 (contextProductValues K ctx products)
            products.length) >>=
          fun inbox => pure (reshareZ K ctx (elementCodec prims.hash K) o.1 o.2
              (contextProductValues K ctx products) products.length inbox,
            ⟨recordPeer K (elementCodec prims.hash K) ctx.self st.history (reshareZ K ctx
                (elementCodec prims.hash K) o.1 o.2
              (contextProductValues K ctx products) products.length inbox) products.length,
                  st.label + 1, st.tag⟩) := by
  have := prssRandomness_run (G := G) ctx (elementCodec prims.hash K) (roElementDraw K)
    (elementDraw_prgHash prims K) 0 products.length
    (fun o => reshare K ctx (elementCodec prims.hash K) o (contextProductValues K ctx products)
        products.length) st
  exact this.trans (congrArg (_ >>= ·) (funext fun o => by
    rw [show o = (o.1, o.2) from rfl, reshare_run]; rfl))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realCoin_run (ctx : Context C) (count : ℕ) (st : RunState C) :
    ((realCheckBuildingBlocks prims.hash (G := G) K ctx).coin count).run st =
      oracleStep (prssDraw ctx (roElementDraw K) st.label 1 count) >>= fun o =>
        openSh K ctx (conv K ctx o.1) count >>= fun opened => pure
            (vector count opened, nextLabel st) := by
  have := prssRandomness_run (G := G) ctx (elementCodec prims.hash K) (roElementDraw K)
    (elementDraw_prgHash prims K) 1 count
      (fun o => coinWith K ctx o count) st
  simp only [realCheckBuildingBlocks]
  rw [this]
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  simp [coinWith, StateT.run_lift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realRand_run {C : Committee} {E : Type} [Field E] [Algebra Bit E]
    {κ : Type} {G : OracleSpec κ} {R : Type} [Zero R] (ctx : Context C) (codec : Codec
        (RoSpec hs C) C E R) (draw : RoDraw hs C R)
    (hdraw : ∀ name key ρ idx count, codec.draw name key ρ idx count =
      liftComp (draw name key ρ idx count) (LocalSpec hs C)) (idx count : ℕ) (st : RunState C) :
    (prssRandomness (G := G) ctx codec idx count).run st =
      oracleStep (prssDraw ctx draw st.label idx count) >>= fun o => pure (o, nextLabel st) := by
  have := prssRandomness_run (G := G) ctx codec draw hdraw idx count pure st
  simpa using this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realChallenge_run (ctx : Context C) (st : RunState C) :
    (challenge prims.hash K (realCheckBuildingBlocks prims.hash (G := G) K ctx)).run st =
      oracleStep (prssDraw ctx (roElementDraw K) st.label 1 2) >>= fun o =>
        openSh K ctx (conv K ctx o.1) 2 >>= fun opened =>
          oracleStep (challengeQuery prims K st.tag st.label
              (vector 2 opened)) >>= fun r => match r with
            | some r => pure (r, nextLabel st)
            | none => failure := by
  simp only [challenge, coinKey, challengeQuery, StateT.run_bind, StateT.run_get, pure_bind,
      bind_assoc, localStep_coinKey, localStep_findChallenge]
  rw [realCoin_run]
  simp only [bind_assoc, pure_bind, oracleStep_bind]
  refine congrArg (_ >>= ·) (funext fun o => congrArg (_ >>= ·) (funext fun opened => ?_))
  simp only [StateT.run_lift, bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun key => congrArg (_ >>= ·) (funext fun r => ?_))
  rcases r with _ | r
  · simp [StateT.run_lift]
  · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem realTau_run (ctx : Context C) (count : ℕ) (st : RunState C) :
    (coinKey prims.hash K (realCheckBuildingBlocks prims.hash (G := G) K ctx) >>= fun key =>
      expand prims.hash K key count).run st =
      oracleStep (prssDraw ctx (roElementDraw K) st.label 1 2) >>= fun o =>
        openSh K ctx (conv K ctx o.1) 2 >>= fun opened =>
          oracleStep (tauQuery prims K st.tag st.label (vector 2 opened) count) >>= fun τ => pure
              (τ, nextLabel st) := by
  simp only [coinKey, expand, tauQuery, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc,
    localStep_coinKey, localStep_expand]
  rw [realCoin_run]
  simp only [bind_assoc, pure_bind, oracleStep_bind]
  refine congrArg (_ >>= ·) (funext fun o => congrArg (_ >>= ·) (funext fun opened => ?_))
  simp [StateT.run_lift]

end RealRuns

end ThresholdLeanXmssSecurity
open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section PrssValues

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C)

/-- Operator `i` with its keys and the PRSS keys `kT` of its held terms and `kP` of its pairs. -/
def prssCtx (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed) (kP : C.Pair → Seed) (i : C.Party) :
    Context C :=
  ⟨i, keys i, ⟨fun T => if i ∈ C.holders T then kT T else zeroSeed,
    fun j => if hj : j = i then zeroSeed else kP (C.pairOf i j (Ne.symm hj))⟩⟩

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_prssDraw {R : Type} [Field R] (h : (t : ι) → hs.Range t) (keys : C.Party → Tsig.Keys C)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) (i : C.Party) (draw : RoDraw hs C R)
        (ρ idx count : ℕ) :
    D prims h (prssDraw (prssCtx keys kT kP i) draw ρ idx count) =
      (honestR (fun T => D prims h (draw (.term T) (kT T) ρ idx count)) i,
        honestZ (fun p => D prims h (draw (.pair p) (kP p) ρ idx count)) i) := by
  unfold prssDraw
  simp only [D_bind, D_pure]
  refine Prod.ext (funext fun T => ?_) (funext fun j => ?_)
  · show (D prims h (termDraws _ draw ρ idx count)).getD (C.terms.idxOf T) (fun _ => 0) = _
    unfold termDraws
    rw [D_mapM, getD_terms_idxOf]
    by_cases hi : i ∈ C.holders T
    · simp [honestR, prssCtx, hi]
    · simp [honestR, prssCtx, hi, D_pure]
  · show (D prims h (pairDraws _ draw ρ idx count)).getD j.val (fun _ => 0) = _
    unfold pairDraws
    rw [D_mapM, getD_parties]
    by_cases hj : j = i
    · simp [honestZ, prssCtx, hj, D_pure]
    · simp [honestZ, prssCtx, hj]

variable {prims}

theorem FrameR.prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    FrameR prims (roPrgBits name key ρ idx count) := by
  unfold roPrgBits
  exact (FrameR.mapM _ (fun position => FrameR.prg ((name, key), ρ, idx, position)) _).bind
    fun _ => FrameR.pure _

theorem FrameR.elementDraw (K : Constants C E) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    FrameR prims (roElementDraw K name key ρ idx count) :=
  (FrameR.prgBits _ _ _ _ _).bind fun _ => FrameR.pure _

omit [Field E] [Algebra Bit E] in
theorem FrameR.prssDraw {R : Type} [Zero R] (ctx : Context C) (draw : RoDraw hs C R)
    (hdraw : ∀ name key ρ idx count, FrameR prims (draw name key ρ idx count))
        (ρ idx count : ℕ) :
    FrameR prims (prssDraw ctx draw ρ idx count) := by
  unfold ThresholdLeanXmssSecurity.prssDraw termDraws pairDraws
  refine (FrameR.mapM _ (fun T => FrameR.ite _ (hdraw _ _ _ _ _) (FrameR.pure _)) _).bind fun _ =>
    (FrameR.mapM _ (fun j => ?_) _).bind fun _ => FrameR.pure _
  split_ifs
  · exact FrameR.pure _
  · exact hdraw _ _ _ _ _

end PrssValues

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section DrawStep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

/-- The honest network after an own computation of `H` and `PRG` of each operator that keeps the
coin entries.
Each operator continues with the value of its computation under one `H`. -/
theorem draw_step {β : Type} (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R) (fuel : ℕ)
    (oa : C.Party → OracleComp (RoSpec hs C) β) (hframe : ∀ i, FrameR prims (oa i))
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (h₀ : (t : ι) → hs.Range t) (s' : hs.QueryCache), Good prims h₀ → Agrees h₀ s' → NoMpc
        prims s' → s ≤ s' →
      (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (D prims h₀ (oa i))) >>= hybridHonestRounds F reply fuel)).run'
            s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => oracleStep (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  refine probEvent_honest_local prims F reply fuel oa g event s ε fun z hz => ?_
  obtain ⟨hle, hn', h₀, hg, ha, hv⟩ := localRun_D prims oa s hn z hz
  have hfr := FrameL.sequenceFin (prims := prims) (fun i => liftComp (oa i) (LocalSpec hs C))
    (fun i => FrameL.liftComp (hframe i)) s z hz
  have : z.1 = fun i => D prims h₀ (oa i) := funext hv
  rw [this]
  exact h h₀ z.2 hg ha hn' hle hfr

end DrawStep

section RealBuildingBlockSteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] {I O L R α : Type} (prims : Primitives hs C)
  (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed) (kP : C.Pair → Seed)

theorem vector_congr' {R' : Type} (count : ℕ) (a b : ℕ → R') (h : ∀ g < count, a g = b g) :
    vector count a = vector count b := by
  unfold vector
  exact List.map_congr_left fun g hg => h g (List.mem_range.1 hg)

theorem conv_prssCtx (i : C.Party) (x : Shares C E) :
    conv K (prssCtx keys kT kP i) x = conv K (localContext i) x := rfl

/-- An honest opening of a Shamir vector.
Every operator continues with the opened values. -/
theorem openSh_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (v : C.Party → ℕ → E) (vals : ℕ → E) (count : ℕ) (hv : ∀ g < count, IsShamir K (fun i => v i g)
        (vals g))
    (g : C.Party → (ℕ → E) → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (ε : ℝ≥0∞)
    (h : Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (openValueN K i (v i) (fun k => openOut (E := E) k
            (v k) count i))) >>=
          hybridHonestRounds F reply fuel)).run' s}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => openSh K (localContext i) (v i) count >>= g i) >>=
        hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε := by
  simp only [openSh_eqN, bind_assoc, localContext]
  rw [honestRounds_exchange F reply fuel (fun i => openOut i (v i) count) _
    fun k j => isAbort_openOutboxN k _ _ j]
  simp only [require_bind_of (openShN_honest K v vals count hv _).1, pure_bind]
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem openSh_prssCtx {κ : Type} {G : OracleSpec κ} (i : C.Party) :
    openSh (hs := RoSpec hs C) (G := G) K (prssCtx keys kT kP i) = openSh K (localContext i) :=
  rfl

theorem isShamir_honestR [CharP E 2] (rr : C.Term → ℕ → E) (k : ℕ) :
    IsShamir K (fun i => conv K (localContext i) (honestR rr i) k) (∑ T, rr T k) :=
  (isShamir_conv rr k).congr (fun i => (conv_congr i _ _ k fun T hT => by simp [honestR, hT]).symm)
      rfl

/-- Honest real PRSS outputs of one round, which need no message. -/
theorem rand_step {R' : Type} [Field R'] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (codec : Codec (RoSpec hs C) C E R') (draw : RoDraw hs C R')
    (hlift : ∀ name key ρ idx count, codec.draw name key ρ idx count =
      liftComp (draw name key ρ idx count) (LocalSpec hs C))
    (hdraw : ∀ name key ρ idx count, FrameR prims (draw name key ρ idx count))
    (idx count : ℕ) (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i, (st i).label = lab)
    (g : C.Party → PrssOutput C R' → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (rr : C.Term → ℕ → R') (zz : C.Pair → ℕ → R') (s' : hs.QueryCache), NoMpc prims s' → s ≤
        s' →
      (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (honestR rr i, honestZ zz i) (nextLabel (st i))) >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (prssRandomness (prssCtx keys kT kP i) codec idx count).run
          (st i) >>= fun p =>
        g i p.1 p.2) >>= hybridHonestRounds F reply fuel)).run' s}[event z] ≤ ε := by
  simp only [realRand_run _ codec draw hlift, hL, bind_assoc, pure_bind]
  refine draw_step prims F reply fuel _ (fun i => FrameR.prssDraw _ _ hdraw _ _ _) _ event s hn ε
    fun h₀ s' _ _ hn' hle hfr => ?_
  simp only [D_prssDraw]
  exact h _ _ s' hn' hle hfr

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isAbort_reshareOut {R' : Type} [Field R'] (codec : Codec (RoSpec hs C) C E R')
    (hcodec : CodecRoundTrip codec)
    (ctx : Context C) (r : Shares C R') (Zs : C.Party → ℕ → R') (v : ℕ → R') (count : ℕ)
        (j : C.Party) :
    Msg.isAbort (reshareOut K ctx codec r Zs v count j) = false := by
  unfold reshareOut; split_ifs
  · exact (hcodec _ 0).2
  · rfl

/-- An honest real extended multiplication.
Every operator continues with its held terms of one sharing of the sum of the additive shares. -/
theorem extendMult_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (products : C.Party → List (Product C E)) (n : ℕ) (hlen : ∀ i, (products i).length = n)
    (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i, (st i).label = lab)
    (g : C.Party → Shares C E → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (Z : Shares C E), (∀ k, ∑ T, Z T k = ∑ i, extendMultShare K i (products i) k) →
      ∀ (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (fun T k => if i ∈ C.holders T ∧ k < n then Z T k else 0)
          ⟨recordHistory prims K i (st i).history (fun T k => if i ∈ C.holders T ∧ k < n then Z T k else
              0) n,
            lab + 1, (st i).tag⟩) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i)).extendMult
          (products i)).run (st i) >>=
        fun p => g i p.1 p.2) >>= hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε := by
  have := ThresholdLeanXmssSecurity.charTwo (E := E)
  simp only [realExtendMult_run, hL, hlen, bind_assoc, pure_bind]
  refine draw_step prims F reply (fuel + 1) _ (fun i => FrameR.prssDraw _ _
      (FrameR.elementDraw K) _ _ _) _ event s hn ε
    fun h₀ s' _ _ hn' hle hfr => ?_
  simp only [D_prssDraw]
  set rr := fun T => D prims h₀ (roElementDraw K (.term T) (kT T) lab 0 n)
  set zz := fun p => D prims h₀ (roElementDraw K (.pair p) (kP p) lab 0 n)
  rw [honestRounds_exchange F reply fuel (fun i => reshareOut K (prssCtx keys kT kP i)
      (elementCodec prims.hash K)
    (honestR rr i) (honestZ zz i) (contextProductValues K (prssCtx keys kT kP i) (products i)) n) _
    fun k j => isAbort_reshareOut K _ (elementCodec_roundTrip prims.hash K) _ _ _ _ _ _]
  set Z := honestShare K (prssCtx keys kT kP) rr zz (fun i => contextProductValues K
      (prssCtx keys kT kP i) (products i))
  have hz : ∀ i, reshareZ K (prssCtx keys kT kP i) (elementCodec prims.hash K) (honestR rr i) (honestZ zz i)
      (contextProductValues K (prssCtx keys kT kP i) (products i)) n
        (fun k => reshareOut K (prssCtx keys kT kP k) (elementCodec prims.hash K) (honestR rr k) (honestZ zz k)
          (contextProductValues K (prssCtx keys kT kP k) (products k)) n i) =
      fun T k => if i ∈ C.holders T ∧ k < n then Z T k else 0 := fun i => funext fun T => funext
          fun k =>
    reshareZ_honest K (prssCtx keys kT kP) rr zz _ (elementCodec prims.hash K) (elementCodec_roundTrip prims.hash K)
        (fun _ => rfl) n i T k
  simp only [hz]
  exact h Z (fun k => sum_honestShare K (prssCtx keys kT kP) rr zz _
      (fun _ => rfl) k) s' hn' hle hfr

end RealBuildingBlockSteps

section CommonFailure

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem honestRounds_failure (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) :
    honestStart (fun _ => (failure : PartyM (RoSpec hs C) C E
        (CallSpec I O) α)) >>= hybridHonestRounds F reply fuel =
      pure (fun _ => none) := by
  simp only [honestStart, advance_run_failure, sequenceFin_pure, pure_bind]
  rw [hybridHonestRounds_done]
  · rfl
  · exact fun _ => trivial

/-- An event that is false when no operator has an output has probability zero after a common
failure. -/
theorem probEvent_failure_zero [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (event : (C.Party → Option α) → Prop) (hnone : ¬ event fun _ => none) (s : hs.QueryCache)
        (ε : ℝ≥0∞) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun _ => (failure : PartyM (RoSpec hs C) C E
          (CallSpec I O) α)) >>= hybridHonestRounds F reply fuel)).run' s}[event z] ≤
      ε := by
  rw [honestRounds_failure]
  simp [hnone]

end CommonFailure

end ThresholdLeanXmssSecurity
