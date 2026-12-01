module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckFinish
public import VCVio.OracleComp.QueryTracking.Birthday

/-!
# The split case of the check

Equal salted digests of different histories give a collision of the hash cache. Equal recorded
histories determine the values that a corrupt filler supplied, so the honest views agree. The
module gives the adaptive birthday bound of the history and digest cache, with the error term
`splitRisk`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable inhabitedField

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] [SampleableType E] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal salted digests of different histories imply a cache collision, even with different
salts. -/
lemma splitHistories_cacheCollision (cache : hs.QueryCache)
    (a b s t : List Bit) (ha hb d : Seed) (hab : a ≠ b)
    (hha : seedAt prims cache (.history a) = some ha)
    (hhb : seedAt prims cache (.history b) = some hb)
    (hda : seedAt prims cache (.digest s ha) = some d)
    (hdb : seedAt prims cache (.digest t hb) = some d) :
    CacheHasCollision cache := by
  have hcoll : ∀ q q' x, q ≠ q' → seedAt prims cache q = some x →
      seedAt prims cache q' = some x → CacheHasCollision cache := by
    intro q q' x hne h h'
    simp only [seedAt, Option.map_eq_some_iff] at h h'
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨u', hu', he⟩ := h'
    exact ⟨_, _, u, u', prims.setupCell_injective.ne hne, hu, hu',
      prims.setupEquiv_heq _ _ _ _ he.symm⟩
  by_cases hh : ha = hb
  · subst hh
    exact hcoll _ _ ha (by simpa using hab) hha hhb
  · exact hcoll _ _ d (fun he => hh (SetupQuery.digest.inj he).2) hda hdb

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- Equal recorded prefixes determine all values that a corrupt filler supplied. -/
lemma split_filledValues_of_history (K : Constants C E) (D : C.Coalition) (T : C.Term)
    (a b : List (Tuple C)) (hc : a.map (·.count) = b.map (·.count))
    (hm : a.map (·.mode) = b.map (·.mode))
    (hh : (a.flatMap fun τ => ((List.range τ.count).filter fun g =>
        (filler K τ.mode T g).isSome).map (τ.z T)) =
      (b.flatMap fun τ => ((List.range τ.count).filter fun g =>
        (filler K τ.mode T g).isSome).map (τ.z T))) :
    a.map (fun τ => vector τ.count fun g =>
      if ∃ j ∈ D.1, filler K τ.mode T g = some j then τ.z T g else 0) =
    b.map (fun τ => vector τ.count fun g =>
      if ∃ j ∈ D.1, filler K τ.mode T g = some j then τ.z T g else 0) := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at hc
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hc hm
      simp only [List.flatMap_cons] at hh
      have hl : (((List.range a.count).filter fun g => (filler K a.mode T g).isSome).map
          (a.z T)).length =
          (((List.range b.count).filter fun g => (filler K b.mode T g).isSome).map
              (b.z T)).length := by
        simp only [List.length_map, hc.1, hm.1]
      obtain ⟨hhead, htail⟩ := List.append_inj hh hl
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih bs hc.2 hm.2 htail⟩
      rw [hc.1]
      unfold vector
      apply List.map_congr_left
      intro g hg
      rw [hm.1]
      by_cases hf : ∃ j ∈ D.1, filler K b.mode T g = some j
      · simp only [ite_eq_left hf]
        rw [hc.1, hm.1] at hhead
        apply List.map_inj_left.mp hhead g
        obtain ⟨j, _, hj⟩ := hf
        simp only [List.mem_filter, hj, Option.isSome_some, and_true]
        exact hg
      · simp only [ite_eq_right hf]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
lemma split_filledHistory_consistent (K : Constants C E) (counts : List ℕ)
    (D : C.Coalition) (x : C.Party → List (Tuple C)) (hx : TupleInputs K counts D x)
    (T : C.Term) (hh : ConsistentAt D (fun i T => filledHistory K i (x i) T) T) :
    ConsistentAt D (fun i T => (x i).map fun τ =>
      (vector τ.count (τ.x T), vector τ.count (τ.y T), vector τ.count (τ.z T))) T := by
  apply hx.2.2 T
  intro i hiT j hjT hi hj
  apply split_filledValues_of_history K D T (x i) (x j)
    ((hx.1 i hi).trans (hx.1 j hj).symm) (hx.2.1 i j hi hj)
  simpa only [filledHistory, ite_eq_left hiT, ite_eq_left hjT] using hh i hiT j hjT hi hj

omit [Fintype E] [DecidableEq E] [SampleableType E] in
lemma split_agree_of_vectors (K : Constants C E) (counts : List ℕ)
    (D : C.Coalition) (x : C.Party → List (Tuple C)) (hx : TupleInputs K counts D x)
    (hv : ∀ T, ConsistentAt D (fun i T => (x i).map fun τ =>
      (vector τ.count (τ.x T), vector τ.count (τ.y T), vector τ.count (τ.z T))) T) :
    MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i)) := by
  intro k hk T i hiT j hjT hi hj g hg
  have hk' : k < counts.length := by simpa only [firstInput_length K hx] using hk
  have hi' : k < (x i).length := by
    rw [← List.length_map (f := (·.count)), hx.1 i hi]
    exact hk'
  have hj' : k < (x j).length := by
    rw [← List.length_map (f := (·.count)), hx.1 j hj]
    exact hk'
  have hci : ((x i)[k]).count = counts.getD k 0 := by
    have h := tupleInputs_count_at K hx i hi k
    simpa only [List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some,
      ← List.getD_eq_getElem?_getD] using congrArg (fun o => o.getD 0) h
  have hcj : ((x j)[k]).count = counts.getD k 0 := by
    have h := tupleInputs_count_at K hx j hj k
    simpa only [List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some,
      ← List.getD_eq_getElem?_getD] using congrArg (fun o => o.getD 0) h
  have hg' : g < counts.getD k 0 := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, tupleAt_count K hx] using hg
  have he := congrArg (fun l => l[k]?) (hv T i hiT j hjT hi hj)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq] at he
  have hgi : g < ((x i)[k]).count := by rw [hci]; exact hg'
  have he' : ((x i)[k].x T g, (x i)[k].y T g, (x i)[k].z T g) =
      ((x j)[k].x T g, (x j)[k].y T g, (x j)[k].z T g) :=
    Prod.ext (vector_point (congrArg Prod.fst he) hgi)
    (Prod.ext (vector_point (congrArg (fun p => p.2.1) he) hgi)
      (vector_point (congrArg (fun p => p.2.2) he) hgi))
  simpa only [ite_eq_right hi, ite_eq_right hj, Option.bind_some, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] using he'

omit [SampleableType E] [Fintype E] [DecidableEq E] in
/-- Split copies already give unequal recorded histories on a known term. -/
lemma splitInit_histories_ne (K : Constants C E) (counts : List ℕ)
    (D : C.Coalition) (x : C.Party → List (Tuple C)) (hx : TupleInputs K counts D x)
    (hsplit : ¬ MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i))) :
    ∃ T, KnownTo D.1 T ∧ ∃ i j, i ∉ D.1 ∧ j ∉ D.1 ∧
      i ∈ C.holders T ∧ j ∈ C.holders T ∧
      filledHistory K i (x i) T ≠ filledHistory K j (x j) T := by
  by_contra h
  push Not at h
  apply hsplit
  apply split_agree_of_vectors K counts D x hx
  intro T
  by_cases hT : KnownTo D.1 T
  · apply split_filledHistory_consistent K counts D x hx T
    intro i hiT j hjT hi hj
    exact h T hT i j hi hj hiT hjT
  · exact tupleInputs_unknown_vectors K hx T hT

omit [Fintype E] [DecidableEq E] [SampleableType E] in
lemma splitInit_history_length (K : Constants C E) (counts : List ℕ)
    (D : C.Coalition) (x : C.Party → List (Tuple C)) (hx : TupleInputs K counts D x)
    (T : C.Term) (i j : C.Party) (hi : i ∉ D.1) (hj : j ∉ D.1)
    (hiT : i ∈ C.holders T) (hjT : j ∈ C.holders T) :
    (filledHistory K i (x i) T).length = (filledHistory K j (x j) T).length := by
  have hp := map_pair_eq (x i) (x j) (·.count) (·.mode)
    ((hx.1 i hi).trans (hx.1 j hj).symm) (hx.2.1 i j hi hj)
  have he := congrArg (fun l : List (ℕ × ReshareMode) =>
    (l.map fun p => ((List.range p.1).filter fun g => (filler K p.2 T g).isSome).length).sum) hp
  simpa only [filledHistory, ite_eq_left hiT, ite_eq_left hjT, List.length_flatMap,
    List.length_map, List.map_map, Function.comp_def] using he

/-- A split prefix cannot be repaired by choosing separate suffixes at the two holders. -/
lemma split_history_append_ne {α : Type} {a b : List α}
    (hlen : a.length = b.length) (hne : a ≠ b) (c d : List α) : a ++ c ≠ b ++ d := by
  exact fun h => hne (List.append_inj_left h hlen)

/-- Two honest holders of a known term have distinct histories of equal length. -/
def SplitHistories (D : C.Coalition) (h : C.Party → C.Term → List Bit) : Prop :=
  ∃ T, KnownTo D.1 T ∧ ∃ i j, i ∉ D.1 ∧ j ∉ D.1 ∧ i ∈ C.holders T ∧ j ∈ C.holders T ∧
    (h i T).length = (h j T).length ∧ h i T ≠ h j T

omit [SampleableType E] [Fintype E] [DecidableEq E] in
lemma splitInit_histories (K : Constants C E) (counts : List ℕ)
    (D : C.Coalition) (x : C.Party → List (Tuple C)) (hx : TupleInputs K counts D x)
    (hsplit : ¬ MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i))) :
    SplitHistories D (fun i => filledHistory K i (x i)) := by
  obtain ⟨T, hT, i, j, hi, hj, hiT, hjT, hne⟩ := splitInit_histories_ne K counts D x hx hsplit
  exact ⟨T, hT, i, j, hi, hj, hiT, hjT,
    splitInit_history_length K counts D x hx T i j hi hj hiT hjT, hne⟩


def SplitCacheBound (cache : hs.QueryCache) (k : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ q, cache q ≠ none → q ∈ S

omit [∀ t, SampleableType (hs.Range t)] in
lemma SplitCacheBound.insert {cache : hs.QueryCache} {k : ℕ}
    (h : SplitCacheBound cache k) (q : ι) (u : hs.Range q) :
    SplitCacheBound (cache.cacheQuery q u) (k + 1) := by
  obtain ⟨S, hS, hc⟩ := h
  refine ⟨Insert.insert q S, (Finset.card_insert_le q S).trans (by omega), ?_⟩
  intro t ht
  by_cases he : t = q
  · exact he ▸ Finset.mem_insert_self _ _
  · rw [QueryCache.cacheQuery_of_ne cache u he] at ht
    exact Finset.mem_insert_of_mem (hc t ht)

omit [∀ t, SampleableType (hs.Range t)] in
lemma splitHash_insert_collision (cache : hs.QueryCache) (q : ι) (u : hs.Range q)
    (hno : ¬ CacheHasCollision cache) (hbad : CacheHasCollision (cache.cacheQuery q u)) :
    ∃ t v, cache t = some v ∧ HEq v u := by
  obtain ⟨a, b, v, w, hab, ha, hb, hvw⟩ := hbad
  by_cases haq : a = q
  · subst a
    have hbq : b ≠ q := Ne.symm hab
    simp only [QueryCache.cacheQuery_self, Option.some.injEq] at ha
    rw [QueryCache.cacheQuery_of_ne cache u hbq] at hb
    subst ha
    exact ⟨b, w, hb, hvw.symm⟩
  · rw [QueryCache.cacheQuery_of_ne cache u haq] at ha
    by_cases hbq : b = q
    · subst b
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hb
      subst hb
      exact ⟨a, v, ha, hvw⟩
    · rw [QueryCache.cacheQuery_of_ne cache u hbq] at hb
      exact False.elim (hno ⟨a, b, v, w, hab, ha, hb, hvw⟩)

lemma splitHash_insert_birthday (cache : hs.QueryCache) (q : SetupQuery C) (k : ℕ)
    (hno : ¬ CacheHasCollision cache) (hk : SplitCacheBound cache k) :
    Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[CacheHasCollision
      (cache.cacheQuery (prims.setupCell q) u)] ≤ (k : ℝ≥0∞) / 2 ^ 256 := by
  obtain ⟨S, hS, hc⟩ := hk
  let g : ι → Option Seed := fun t =>
    if h : ∃ u : hs.Range (prims.setupCell q), ∃ v, cache t = some v ∧ HEq v u then
      some (prims.setupEquiv q h.choose) else none
  let V : Finset Seed := S.biUnion fun t => (g t).toFinset
  calc
    _ ≤ Pr{let u ← $ᵗ hs.Range (prims.setupCell q)}[prims.setupEquiv q u ∈ V] := by
      apply prEvent_mono_of_support
      intro u _ hu
      obtain ⟨t, v, ht, hvu⟩ := splitHash_insert_collision cache _ u hno hu
      have hex : ∃ u' : hs.Range (prims.setupCell q), ∃ v, cache t = some v ∧ HEq v u' :=
        ⟨u, v, ht, hvu⟩
      have hch : hex.choose = u := by
        obtain ⟨v', ht', hv'⟩ := hex.choose_spec
        rw [ht, Option.some.injEq] at ht'
        subst ht'
        exact eq_of_heq (hv'.symm.trans hvu)
      refine Finset.mem_biUnion.mpr ⟨t, hc t (by simp [ht]), ?_⟩
      simp only [g, dite_eq_left hex, hch, Option.mem_toFinset, Option.mem_def]
    _ = Pr{let s ← $ᵗ Seed}[s ∈ V] :=
      SampleableType.prEvent_uniformSample_comp_of_bijective (prims.setupEquiv q).bijective
        (· ∈ V)
    _ ≤ (k : ℝ≥0∞) / 2 ^ 256 := by
      rw [SampleableType.prEvent_uniformSample, card_seed, Nat.cast_pow, Nat.cast_ofNat]
      refine ENNReal.div_le_div_right ?_ _
      have hV : V.card ≤ k := by
        refine (Finset.card_biUnion_le).trans ((Finset.sum_le_card_nsmul S _ 1 ?_).trans ?_)
        · intro t _
          cases g t <;> simp
        · simpa using hS
      exact_mod_cast (Finset.card_le_card fun u hu => by simpa using hu).trans hV

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma SplitCacheBound.mono {cache : hs.QueryCache} {k l : ℕ}
    (h : SplitCacheBound cache k) (hkl : k ≤ l) : SplitCacheBound cache l := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨S, hS.trans hkl, hc⟩

/-- The cells of the setup inputs in `P`. -/
def SplitCell (P : SetupQuery C → Prop) (t : ι) : Prop :=
  ∃ q, P q ∧ t = prims.setupCell q

/-- Keep only the oracle domain whose output collisions are being charged. -/
def splitRegionCache (P : SetupQuery C → Prop) (cache : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if SplitCell prims P t then cache t else none

omit [∀ t, SampleableType (hs.Range t)] in
lemma splitRegionCache_insert (P : SetupQuery C → Prop) (cache : hs.QueryCache)
    (q : ι) (u : hs.Range q) (hq : SplitCell prims P q) :
    splitRegionCache prims P (cache.cacheQuery q u) =
      (splitRegionCache prims P cache).cacheQuery q u := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t = q
  · subst t
    simp [splitRegionCache, hq]
  · simp only [splitRegionCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ ht]

omit [∀ t, SampleableType (hs.Range t)] in
lemma splitRegionCache_insert_irrelevant (P : SetupQuery C → Prop) (cache : hs.QueryCache)
    (q : ι) (u : hs.Range q) (hq : ¬ SplitCell prims P q) :
    splitRegionCache prims P (cache.cacheQuery q u) = splitRegionCache prims P cache := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t = q
  · subst t
    simp [splitRegionCache, hq]
  · simp only [splitRegionCache, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ ht]

def splitLocalHashInput : (LocalSpec hs C).Domain → Option ι
  | .inl _ => none
  | .inr (.inl q) => if IsFixed prims q then none else some q
  | .inr (.inr x) => some (prims.streamCell x.1.2)

def SplitRegionCounted (P : SetupQuery C → Prop) (t : (LocalSpec hs C).Domain) : Prop :=
  ∃ q, splitLocalHashInput prims t = some q ∧ SplitCell prims P q

lemma splitLocalHashInput_none (t : (LocalSpec hs C).Domain)
    (h : splitLocalHashInput prims t = none) : ∃ p, prims.localAnswer t = StateT.lift p := by
  rcases t with n | q | x
  · exact ⟨_, rfl⟩
  · simp only [splitLocalHashInput, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    refine ⟨pure u, ?_⟩
    change prims.hashAnswer q = _
    rw [hashAnswer_of_isFixed prims hu]
    rfl
  · simp [splitLocalHashInput] at h

lemma splitLocalHashInput_some (t : (LocalSpec hs C).Domain)
    (q : ι) (h : splitLocalHashInput prims t = some q) :
    ∃ f : hs.Range q → (LocalSpec hs C).Range t,
      prims.localAnswer t = f <$> hs.randomOracle q := by
  rcases t with n | r | x
  · simp [splitLocalHashInput] at h
  · by_cases hr : IsFixed prims r
    · simp [splitLocalHashInput, hr] at h
    · simp only [splitLocalHashInput, ite_eq_right hr, Option.some.injEq] at h
      subst q
      refine ⟨id, ?_⟩
      change prims.hashAnswer r = _
      rw [hashAnswer_of_not_isFixed prims hr]
      exact (id_map _).symm
  · simp only [splitLocalHashInput, Option.some.injEq] at h
    subst q
    refine ⟨fun d => prims.aes.eval (prims.decode x.1.2 d) x.2, ?_⟩
    change prims.prgAnswer x = _
    simp only [Primitives.prgAnswer, prims.hashAnswer_setupCell, map_eq_bind_pure_comp]
    rfl

lemma splitRegion_random_bind {α : Type} (P : SetupQuery C → Prop) (q : ι)
    (f : hs.Range q → StateT hs.QueryCache ProbComp α) (cache : hs.QueryCache) (k : ℕ)
    (hno : ¬ CacheHasCollision (splitRegionCache prims P cache))
    (hk : SplitCacheBound (splitRegionCache prims P cache) k) (ε : ℝ≥0∞)
    (hf : ∀ u s, ¬ CacheHasCollision (splitRegionCache prims P s) →
      SplitCacheBound (splitRegionCache prims P s) (k + if SplitCell prims P q then 1 else 0) →
      Pr{let z ← (f u).run s}[CacheHasCollision (splitRegionCache prims P z.2)] ≤ ε) :
    Pr{let z ← ((hs.randomOracle q) >>= f).run cache}[CacheHasCollision
      (splitRegionCache prims P z.2)] ≤
      (if SplitCell prims P q then (k : ℝ≥0∞) / 2 ^ 256 else 0) + ε := by
  rw [StateT.run_bind]
  cases he : cache q with
  | some u =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ he, pure_bind]
    exact (hf u cache hno (hk.mono (Nat.le_add_right _ _))).trans le_add_self
  | none =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ he, bind_map_left]
    by_cases hq : SplitCell prims P q
    · simp only [ite_eq_left hq] at hf ⊢
      have hbirth : Pr{let u ← $ᵗ hs.Range q}[CacheHasCollision
          ((splitRegionCache prims P cache).cacheQuery q u)] ≤ (k : ℝ≥0∞) / 2 ^ 256 := by
        obtain ⟨q', _, rfl⟩ := hq
        exact splitHash_insert_birthday prims (splitRegionCache prims P cache) q' k hno hk
      have h := (prEvent_bind_le_prEvent_add_of_support ($ᵗ hs.Range q)
        (fun u => (f u).run (cache.cacheQuery q u))
        (fun u => CacheHasCollision (splitRegionCache prims P (cache.cacheQuery q u)))
        (fun z => CacheHasCollision (splitRegionCache prims P z.2))
        (by
          intro u _ hu
          apply hf u _ hu
          rw [splitRegionCache_insert prims P cache q u hq]
          exact hk.insert q u)).trans
        (add_le_add (by simpa only [splitRegionCache_insert prims P cache q _ hq]
            using hbirth) le_rfl)
      simpa only [uniformSampleImpl] using h
    · simp only [ite_eq_right hq, Nat.add_zero] at hf ⊢
      rw [zero_add]
      apply prEvent_bind_le_of_forall_le_of_support
      intro u _
      apply hf u _
      · simpa only [splitRegionCache_insert_irrelevant prims P cache q u hq] using hno
      · simpa only [splitRegionCache_insert_irrelevant prims P cache q u hq] using hk

def SplitHashDomain : SetupQuery C → Prop
  | .history _ => True
  | .digest _ _ => True
  | _ => False

lemma splitRisk_nonneg (k n : ℕ) : 0 ≤ splitRisk k n := by
  unfold splitRisk
  have : (k : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k n
  apply div_nonneg _ (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end ThresholdLeanXmssSecurity

end
