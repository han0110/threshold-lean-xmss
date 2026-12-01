module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.CountProgram

/-!
# The count of the named shifts at the end of the game in `provWorld`

A world program adds at most one digest cell for each call with a digest cell, and at most one
place for each call of `SaltDraw`.
A named shift is fixed by a digest cell and a full hidden place, as `δ k = s[k] - b[k]`.
So the named shifts are at most the digest cells times the places, and `saltProvCount` is
`SaltProvCount`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (HonestP)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## A count of a set on the state of a world -/

/-- A set on the state that grows at each call by a set of at most one element, and by none at a
call that is not a call of `P`, grows by at most `n` along a program with at most `n` calls of
`P`. -/
theorem encard_le_of_step {W X : Type} (impl : QueryImpl (WorldSpec (RoSpec hs C))
    (StateT W ProbComp)) (f : W → Set X)
    (P : (WorldSpec (RoSpec hs C)).Domain → Prop) (G : (WorldSpec (RoSpec hs C)).Domain → Set X)
    (hG : ∀ t, (G t).encard ≤ if P t then 1 else 0)
    (step : ∀ t w, ∀ z ∈ support ((impl t).run w), f z.2 ⊆ f w ∪ G t) {α : Type} (oa : OracleComp
        (WorldSpec (RoSpec hs C)) α) :
    ∀ (n : ℕ), IsQueryBoundP oa P n → ∀ (w : W),
      ∀ z ∈ support ((simulateQ impl oa).run w), (f z.2).encard ≤ (f w).encard + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ w z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_self_add
  | query_bind t k ih =>
    intro n hn w z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    have h1 : (f r.2).encard ≤ (f w).encard + if P t then 1 else 0 :=
      (Set.encard_le_encard (step t w r hr)).trans ((Set.encard_union_le _ _).trans
          (add_le_add le_rfl (hG t)))
    by_cases ht : P t
    · have hpos := hn.1.resolve_left (not_not.2 ht)
      have h2 := ih r.1 (n - 1) (by simpa [ht] using hn.2 r.1) r.2 z hz
      simp only [ht, ↓reduceIte] at h1
      calc (f z.2).encard ≤ (f r.2).encard + (n - 1 : ℕ) := h2
        _ ≤ (f w).encard + 1 + (n - 1 : ℕ) := add_le_add h1 le_rfl
        _ = (f w).encard + n := by
          rw [add_assoc]
          congr 1
          norm_cast
          omega
    · have h2 := ih r.1 n (by simpa [ht] using hn.2 r.1) r.2 z hz
      simp only [ht, ↓reduceIte, add_zero] at h1
      exact h2.trans (add_le_add h1 le_rfl)

/-! ## The cells that a call changes -/

section Cells

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of a lazy random function changes its cache only at the cell of the call. -/
theorem randomOracle_otherCell {κ : Type} [DecidableEq κ] {spec : OracleSpec κ}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] (t : κ) (c : spec.QueryCache) :
    ∀ z ∈ support ((spec.randomOracle t).run c), ∀ d, d ≠ t → z.2 d = c d := by
  intro z hz d hd
  rw [randomOracle.run_eq] at hz
  cases hc : c t with
  | some v =>
    rw [hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | none =>
    rw [hc] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ hd

theorem hashAnswer_other (q : ι) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer q).run c), ∀ q', q' ≠ q → z.2 q' = c q' := by
  intro z hz q' hq'
  simp only [Primitives.hashAnswer, Dkg.hashAnswer] at hz
  split at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  · exact randomOracle_otherCell q c z hz q' hq'

theorem localAnswer_other (t : (LocalSpec hs C).Domain) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.localAnswer t).run c), ∀ q, z.2 q ≠ c q →
      t = .inr (.inl q) ∨ ∃ key, q = prims.streamCell key := by
  intro z hz q hq
  rcases t with u | q' | x
  · simp [Primitives.localAnswer, unifFwdImpl] at hz
    obtain ⟨_, rfl⟩ := hz
    exact absurd rfl hq
  · left
    by_contra hne
    exact hq (hashAnswer_other prims q' c z hz q fun e => hne (by rw [e]))
  · right
    simp only [Primitives.localAnswer, QueryImpl.add_apply_inr, Primitives.prgAnswer,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    by_contra hne
    push Not at hne
    exact hq (hashAnswer_other prims _ c w hw q fun e => hne x.1.2 e)

omit [∀ t, SampleableType (hs.Range t)] in
theorem programAnswer_other (x : (ProgramSpec (RoSpec hs C)).Domain) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.programAnswer x).run c), ∀ q, z.2 q ≠ c q → x.1 = .inl q := by
  intro z hz q hq
  obtain ⟨t | t, v⟩ := x
  · simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
      pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact absurd rfl hq
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      by_contra hne
      exact hq (QueryCache.cacheQuery_of_ne _ _ fun e => hne (by rw [e]))
  · simp only [Primitives.programAnswer, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact absurd rfl hq

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem digestOf_setupCell (salt : List Bit) (history : Seed) :
    digestOf prims (prims.setupCell (.digest salt history)) = some (salt, history) := by
  have h : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) =
      prims.setupCell (.digest salt history) := ⟨(salt, history), rfl⟩
  unfold digestOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have e := prims.setupCell_injective h.choose_spec
  simp only [SetupQuery.digest.injEq] at e
  rw [Option.some_inj, Prod.ext_iff]
  exact e

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem streamCell_ne_digest (key : Seed) (salt : List Bit) (history : Seed) :
    prims.setupCell (.digest salt history) ≠ prims.streamCell key := fun e => by
  have := prims.setupCell_injective e
  cases this

/-- A call of `loggedWorld` makes a new digest cell only at its own digest cell. -/
theorem loggedWorld_cacheOnly (t : (WorldSpec (RoSpec hs C)).Domain) (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w), ∀ (salt : List Bit) (history : Seed),
      z.2.1.1 (prims.setupCell (.digest salt history)) ≠
        w.1.1 (prims.setupCell (.digest salt history)) →
      callCell prims t = some (salt, history) := by
  intro z hz salt history hd
  simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hloc : ∀ (u : (LocalSpec hs C).Domain) r', r' ∈ support ((prims.localAnswer u).run w.1.1) →
      r'.2 (prims.setupCell (.digest salt history)) ≠ w.1.1 (prims.setupCell
          (.digest salt history)) →
        u = .inr (.inl (prims.setupCell (.digest salt history))) := fun u r' hr' hd' => by
    rcases localAnswer_other prims u _ r' hr' _ hd' with h | ⟨key, hk⟩
    · exact h
    · exact absurd hk (streamCell_ne_digest prims key salt history)
  rcases t with (u | p) | u
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have e := hloc u r' hr' hd
    subst e
    exact digestOf_setupCell prims salt history
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have e := programAnswer_other prims p _ r' hr' _ hd
    obtain ⟨q, v⟩ := p
    dsimp only at e
    subst e
    exact digestOf_setupCell prims salt history
  · rcases u with n | q | x
    · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      rcases localAnswer_other prims (Sum.inl n) _ r' hr' _ hd with h | ⟨key, hk⟩
      · cases h
      · exact absurd hk (streamCell_ne_digest prims key salt history)
    · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      rcases localAnswer_other prims (Sum.inr (Sum.inl q)) _ r' hr' _ hd with h | ⟨key, hk⟩
      · cases h
        exact digestOf_setupCell prims salt history
      · exact absurd hk (streamCell_ne_digest prims key salt history)
    · simp only [streamWorld] at hr
      split_ifs at hr
      · simp only [StateT.run_mk, support_map, Set.mem_image] at hr
        obtain ⟨r', -, rfl⟩ := hr
        exact absurd rfl hd
      · simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        rcases localAnswer_other prims (Sum.inr (Sum.inr x)) _ r' hr' _ hd with h | ⟨key, hk⟩
        · cases h
        · exact absurd hk (streamCell_ne_digest prims key salt history)

/-- A call of `provWorld` leaves the state of `loggedWorld` as it is, or moves it by one call of
`loggedWorld`. -/
theorem provWorld_log (t : (WorldSpec (RoSpec hs C)).Domain) (st : ProvState hs C) :
    ∀ z ∈ support ((provWorld prims D t).run st),
      z.2.1 = st.1 ∨ ∃ w ∈ support ((loggedWorld prims D t).run st.1), z.2.1 = w.2 := by
  intro z hz
  unfold provWorld at hz
  split at hz
  · simp only [StateT.run_mk] at hz
    split at hz
    · split at hz
      · split at hz
        · simp only [support_map, Set.mem_image] at hz
          obtain ⟨r, -, rfl⟩ := hz
          exact Or.inl rfl
        · simp only [support_map, Set.mem_image] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          exact Or.inr ⟨r, hr, rfl⟩
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        exact Or.inr ⟨r, hr, rfl⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      exact Or.inr ⟨r, hr, rfl⟩
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact Or.inr ⟨r, hr, rfl⟩
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact Or.inr ⟨r, hr, rfl⟩

end Cells

/-! ## The two counts on `provWorld` -/

section Counts

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The digest cells of a hash cache. -/
def digestCells (cache : hs.QueryCache) : Set (List Bit × Seed) :=
  {p | cache (prims.setupCell (.digest p.1 p.2)) ≠ none}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The place of a call of `SaltDraw`. -/
def drawPlace (t : (WorldSpec (RoSpec hs C)).Domain) : Set ((KeyName C × Seed) × ℕ × ℕ × ℕ) :=
  {d | ∃ x, t = .inr (.inr (.inr x)) ∧ SaltPoint d ∧ d = x}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem drawPlace_encard (t : (WorldSpec (RoSpec hs C)).Domain) :
    (drawPlace t).encard ≤ if HonestP (SaltDraw (hs := hs)) t then 1 else 0 := by
  by_cases hP : HonestP (SaltDraw (hs := hs)) t
  · simp only [hP, ↓reduceIte]
    refine Set.encard_le_one_iff.2 fun a b ha hb => ?_
    obtain ⟨x, rfl, -, rfl⟩ := ha
    obtain ⟨y, hy, -, rfl⟩ := hb
    cases hy
    rfl
  · simp only [hP, ↓reduceIte, nonpos_iff_eq_zero, Set.encard_eq_zero]
    refine Set.eq_empty_iff_forall_notMem.2 fun d hd => ?_
    obtain ⟨x, rfl, hs, rfl⟩ := hd
    exact hP hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem callCell_encard (t : (WorldSpec (RoSpec hs C)).Domain) :
    ({p | callCell prims t = some p} : Set (List Bit × Seed)).encard ≤
      if Charged prims t then 1 else 0 := by
  by_cases hP : Charged prims t
  · simp only [hP, ↓reduceIte]
    refine Set.encard_le_one_iff.2 fun a b ha hb => ?_
    exact Option.some_injective _ (ha.symm.trans hb)
  · simp only [hP, ↓reduceIte, nonpos_iff_eq_zero, Set.encard_eq_zero]
    refine Set.eq_empty_iff_forall_notMem.2 fun p hp => hP ?_
    change callCell prims t = some p at hp
    unfold Charged
    rw [hp]
    exact Option.some_ne_none _

theorem provWorld_places (t : (WorldSpec (RoSpec hs C)).Domain) (st : ProvState hs C) :
    ∀ z ∈ support ((provWorld prims D t).run st),
      places z.2.1.1.2 ⊆ places st.1.1.2 ∪ drawPlace t := by
  intro z hz d hd
  rcases provWorld_log prims D t st z hz with he | ⟨w, hw, he⟩
  · rw [he] at hd
    exact Or.inl hd
  · rw [he] at hd
    by_cases hdw : w.2.1.2 d = st.1.1.2 d
    · exact Or.inl ⟨hd.1, hdw ▸ hd.2⟩
    · obtain ⟨x, rfl, rfl⟩ := loggedWorld_hidden prims D _ _ w hw d hdw
      exact Or.inr ⟨d, rfl, hd.1, rfl⟩

theorem provWorld_digests (t : (WorldSpec (RoSpec hs C)).Domain) (st : ProvState hs C) :
    ∀ z ∈ support ((provWorld prims D t).run st),
      digestCells prims z.2.1.1.1 ⊆ digestCells prims st.1.1.1 ∪
          {p | callCell prims t = some p} := by
  intro z hz p hp
  rcases provWorld_log prims D t st z hz with he | ⟨w, hw, he⟩
  · rw [he] at hp
    exact Or.inl hp
  · rw [he] at hp
    by_cases hdw : w.2.1.1 (prims.setupCell (.digest p.1 p.2)) =
        st.1.1.1 (prims.setupCell (.digest p.1 p.2))
    · exact Or.inl (show st.1.1.1 (prims.setupCell (.digest p.1 p.2)) ≠ none from hdw ▸ hp)
    · exact Or.inr (loggedWorld_cacheOnly prims D t st.1 w hw p.1 p.2 hdw)

end Counts

/-! ## A named shift is fixed by a digest cell and a place -/

section Named

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The shift that a digest cell and a place name, with the bits of the place in the table
`hidden`. -/
def namedShift (hidden : HiddenCache C)
    (x : (List Bit × Seed) × ((KeyName C × Seed) × ℕ × ℕ × ℕ)) : Fin 256 → Bit :=
  fun k => x.1.1.getD k.val 0 - (hidden (x.2.1, x.2.2.1, 2, k.val)).getD 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem placeSalt_getD (cells : HiddenCache C) (name : KeyName C) (key : Seed) (ρ k : ℕ)
    (hk : k < 256) :
    (placeSalt cells name key ρ).getD k 0 = (cells ((name, key), ρ, 2, k)).getD 0 := by
  unfold placeSalt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem named_subset (st : ProvState hs C) :
    (↑(named prims D st) : Set (Fin 256 → Bit)) ⊆
      namedShift st.1.1.2 '' (digestCells prims st.1.1.1 ×ˢ places st.1.1.2) := by
  simp only [named, Finset.coe_filter, Finset.mem_univ, true_and]
  intro δ hδ
  obtain ⟨salt, history, hc, T, key, ρ, hT, hfull, rfl⟩ := hδ
  have hcell : ∀ k : Fin 256, ∃ b, st.1.1.2 ((.term T, key), ρ, 2, k.val) = some b := fun k => by
    have h := hfull k.val k.isLt
    simp only [shiftCache_apply, ne_eq, Option.map_eq_none_iff] at h
    exact Option.ne_none_iff_exists'.mp h
  refine ⟨((placeSalt (shiftCache (saltShift D δ) st.1.1.2) (.term T) key ρ, history),
    ((.term T, key), ρ, 2, 0)), ⟨hc, ⟨⟨T, rfl⟩, rfl, rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := hcell ⟨0, by norm_num⟩
    simp only at hb
    rw [hb]
    exact Option.some_ne_none _
  · funext k
    obtain ⟨b, hb⟩ := hcell k
    have hs : saltShift D δ ((.term T, key), ρ, 2, k.val) = δ k := by
      have h : ¬ KnownTo D.1 T ∧ (2 : ℕ) = 2 ∧ k.val < 256 := ⟨hT, rfl, k.isLt⟩
      simp only [saltShift, h, not_false_eq_true, and_self, ↓reduceDIte]
    change (placeSalt (shiftCache (saltShift D δ) st.1.1.2) (.term T) key ρ).getD k.val 0 -
      (st.1.1.2 ((.term T, key), ρ, 2, k.val)).getD 0 = δ k
    rw [placeSalt_getD _ _ _ _ _ k.isLt, shiftCache_apply, hb, hs, Option.map_some,
      Option.getD_some, Option.getD_some]
    ring

end Named

/-! ## The count -/

section Count

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- At the end of the game in `provWorld` with the hash budget `q`, the named shifts are at most `(q
+ gameBatches * n * termCount C) * (gameBatches * n * termCount C)`. -/
theorem saltProvCount : SaltProvCount prims K circuits settings runLimit := by
  intro D A q bounded y hy
  have hA := encard_le_of_step (provWorld prims D) (fun st => digestCells prims st.1.1.1)
    (Charged prims) (fun t => {p | callCell prims t = some p}) (callCell_encard prims)
    (provWorld_digests prims D) _ _
    (charged_dealtRun prims K circuits settings runLimit D ⟨true, fun _ => 0⟩ (fun _ => rfl)
      A.liftStreams q (dkgTsigHashBounded_liftStreams circuits settings runLimit bounded))
    provStart y hy
  have hB := encard_le_of_step (provWorld prims D) (fun st => places st.1.1.2)
    (HonestP (SaltDraw (hs := hs))) drawPlace drawPlace_encard (provWorld_places prims D) _ _
    (salt_dealtRun prims K circuits settings runLimit D ⟨true, fun _ => 0⟩ (fun _ => rfl)
      A.liftStreams) provStart y hy
  have hA0 : digestCells prims (provStart : ProvState hs C).1.1.1 = ∅ := by
    ext p
    simp [digestCells, provStart]
  have hB0 : places (provStart : ProvState hs C).1.1.2 = ∅ := by
    ext d
    simp [places, provStart]
  simp only [hA0, hB0, Set.encard_empty, zero_add] at hA hB
  have h := (Set.encard_le_encard (named_subset prims D y.2)).trans (Set.encard_image_le _ _)
  rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard] at h
  have h' := h.trans (mul_le_mul' hA hB)
  exact_mod_cast h'

end Count

end ThresholdLeanXmssSecurity.DkgSecurityProof
