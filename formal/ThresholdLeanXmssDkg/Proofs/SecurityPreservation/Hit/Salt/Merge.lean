module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Parts

/-!
# The digest table merged over the hash cache

`mergeCache prims cache table` takes a digest cell from `table` when the table has it, and each
other cell from `cache`. `loggedWorld_merge` is the frame lemma of `loggedWorld` on the merged
cache, and `loggedWorld_grows` states that the caches of `loggedWorld` only grow.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The salts of the places -/

/-- The 256 bits of the stream at the index 2 of the place `(name, key, ρ)` in a table of streams.
-/
def placeSalt (cells : HiddenCache C) (name : KeyName C) (key : Seed) (ρ : ℕ) : List Bit :=
  (List.range 256).map fun position => (cells ((name, key), ρ, 2, position)).getD 0

/-- The salts of the hidden places with all 256 cells. -/
def fullHiddenSalts (D : C.Coalition) (hidden : HiddenCache C) : Set (List Bit) :=
  {salt | ∃ (T : C.Term) (key : Seed) (ρ : ℕ), ¬ KnownTo D.1 T ∧
    (∀ position < 256, hidden ((.term T, key), ρ, 2, position) ≠ none) ∧
      salt = placeSalt hidden (.term T) key ρ}

/-! ## The merged cache -/

/-- The separate table of the digests, on pairs of a salt and a history hash. A value is the seed
of the answer of the digest cell. -/
abbrev SaltTable := ((List Bit × Seed) →ₒ Seed).QueryCache

variable [DecidableEq ι] (prims : Primitives hs C)

omit [DecidableEq ι] in
/-- Two digest cells are equal only for the same salt and history hash. -/
theorem digestCell_inj {p p' : List Bit × Seed}
    (e : prims.setupCell (.digest p.1 p.2) = prims.setupCell (.digest p'.1 p'.2)) : p = p' := by
  have h := prims.setupCell_injective e
  simp only [SetupQuery.digest.injEq] at h
  exact Prod.ext h.1 h.2

/-- The hash cache with the separate table merged over its digest cells. -/
def mergeCache (cache : hs.QueryCache) (table : SaltTable) : hs.QueryCache :=
  QueryCache.ofFn fun t =>
    if h : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = t ∧ (table p).isSome then
      some (cast (congrArg hs.Range h.choose_spec.1)
        ((prims.setupEquiv (.digest h.choose.1 h.choose.2)).symm
          ((table h.choose).get h.choose_spec.2)))
    else cache t

/-- The separate table has no value at the cell `q`. -/
def CellFree (table : SaltTable) (q : ι) : Prop :=
  ∀ salt history, q = prims.setupCell (.digest salt history) → table (salt, history) = none

omit [DecidableEq ι] in
theorem mergeCache_of_free {table : SaltTable} {q : ι} (h : CellFree prims table q)
    (cache : hs.QueryCache) : mergeCache prims cache table q = cache q := by
  simp only [mergeCache, QueryCache.ofFn_apply]
  rw [dite_eq_right]
  rintro ⟨p, hp, hsome⟩
  rw [h p.1 p.2 hp.symm] at hsome
  simp at hsome

omit [DecidableEq ι] in
theorem mergeCache_digest (cache : hs.QueryCache) (table : SaltTable) (salt : List Bit)
    (history : Seed) (v : Seed) (ht : table (salt, history) = some v) :
    mergeCache prims cache table (prims.setupCell (.digest salt history)) =
      some ((prims.setupEquiv (.digest salt history)).symm v) := by
  have hex : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) =
      prims.setupCell (.digest salt history) ∧ (table p).isSome :=
    ⟨(salt, history), rfl, by simp [ht]⟩
  have key : ∀ (p : List Bit × Seed)
      (e : prims.setupCell (.digest p.1 p.2) = prims.setupCell (.digest salt history))
      (hsome : (table p).isSome),
      cast (congrArg hs.Range e) ((prims.setupEquiv (.digest p.1 p.2)).symm
        ((table p).get hsome)) = (prims.setupEquiv (.digest salt history)).symm v := by
    intro p e hsome
    obtain rfl : p = (salt, history) := digestCell_inj prims e
    simp [ht]
  simp only [mergeCache, QueryCache.ofFn_apply, dite_eq_left hex]
  exact congrArg some (key _ hex.choose_spec.1 hex.choose_spec.2)

omit [DecidableEq ι] in
/-- The merged cache at a digest cell. -/
theorem mergeCache_digest_apply (cache : hs.QueryCache) (table : SaltTable) (salt : List Bit)
    (history : Seed) :
    mergeCache prims cache table (prims.setupCell (.digest salt history)) =
      match table (salt, history) with
      | some v => some ((prims.setupEquiv (.digest salt history)).symm v)
      | none => cache (prims.setupCell (.digest salt history)) := by
  cases ht : table (salt, history) with
  | some v => exact mergeCache_digest prims cache table salt history v ht
  | none =>
    refine mergeCache_of_free prims (fun s h e => ?_) cache
    obtain ⟨⟩ : (s, h) = (salt, history) := (digestCell_inj prims (p := (s, h))
      (p' := (salt, history)) e.symm)
    exact ht

theorem mergeCache_cacheQuery_of_free {table : SaltTable} {q : ι} (h : CellFree prims table q)
    (cache : hs.QueryCache) (u : hs.Range q) :
    mergeCache prims (cache.cacheQuery q u) table = (mergeCache prims cache table).cacheQuery q u :=
        by
  refine QueryCache.ext fun q' => ?_
  by_cases hq : q' = q
  · subst hq
    rw [mergeCache_of_free prims h, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    simp only [mergeCache, QueryCache.ofFn_apply]
    split_ifs
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ hq

theorem mergeCache_cacheTable (cache : hs.QueryCache) (table : SaltTable) (salt : List Bit)
    (history : Seed) (u : Seed) :
    mergeCache prims cache (table.cacheQuery (salt, history) u) =
      (mergeCache prims cache table).cacheQuery (prims.setupCell (.digest salt history))
        ((prims.setupEquiv (.digest salt history)).symm u) := by
  refine QueryCache.ext fun q' => ?_
  by_cases hq : q' = prims.setupCell (.digest salt history)
  · subst hq
    rw [QueryCache.cacheQuery_self]
    exact mergeCache_digest prims _ _ _ _ u (QueryCache.cacheQuery_self _ _ _)
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    by_cases hc : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q'
    · obtain ⟨⟨salt', history'⟩, rfl⟩ := hc
      have hne : (salt', history') ≠ (salt, history) := fun e => hq (by cases e; rfl)
      rw [mergeCache_digest_apply, mergeCache_digest_apply]
      dsimp only
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
    · have hfree : ∀ (tab : SaltTable), CellFree prims tab q' :=
        fun _ s h e => absurd ⟨(s, h), e.symm⟩ hc
      rw [mergeCache_of_free prims (hfree _), mergeCache_of_free prims (hfree _)]

omit [DecidableEq ι] in
theorem mergeCache_empty : mergeCache prims (∅ : hs.QueryCache) (∅ : SaltTable) = ∅ := by
  refine QueryCache.ext fun q => ?_
  exact mergeCache_of_free prims (fun _ _ _ => rfl) ∅

/-! ## The frame of `loggedWorld` on the merged cache -/

/-- The state of `loggedWorld` with the separate table merged over the hash cache. -/
def mergeLog (table : SaltTable) (st : LogState hs C) : LogState hs C :=
  ((mergeCache prims st.1.1 table, st.1.2), st.2)

/-- The cell of the hash cache that a call of `H` or a programming call reads or writes. -/
def mainCell : (WorldSpec (RoSpec hs C)).Domain → Option ι
  | .inl (.inl (.inr (.inl q))) => some q
  | .inl (.inr ⟨.inl q, _⟩) => some q
  | .inr (.inr (.inl q)) => some q
  | _ => none

variable [∀ t, SampleableType (hs.Range t)]

theorem randomOracle_merge {table : SaltTable} {q : ι} (h : CellFree prims table q)
    (cache : hs.QueryCache) :
    (hs.randomOracle q).run (mergeCache prims cache table) =
      (fun z => (z.1, mergeCache prims z.2 table)) <$> (hs.randomOracle q).run cache := by
  rw [randomOracle.run_eq, randomOracle.run_eq, mergeCache_of_free prims h]
  cases cache q with
  | some v => simp
  | none => simp [mergeCache_cacheQuery_of_free prims h]

theorem hashAnswer_merge {table : SaltTable} {q : ι} (h : CellFree prims table q)
    (cache : hs.QueryCache) :
    (prims.hashAnswer q).run (mergeCache prims cache table) =
      (fun z => (z.1, mergeCache prims z.2 table)) <$> (prims.hashAnswer q).run cache := by
  simp only [Primitives.hashAnswer, Dkg.hashAnswer]
  cases prims.fixed q with
  | some u => simp
  | none => exact randomOracle_merge prims h cache

theorem prgAnswer_merge (table : SaltTable) (x : PrgInput C) (cache : hs.QueryCache) :
    (prims.prgAnswer x).run (mergeCache prims cache table) =
      (fun z => (z.1, mergeCache prims z.2 table)) <$> (prims.prgAnswer x).run cache := by
  have h : CellFree prims table (prims.streamCell x.1.2) :=
    fun _ _ e => nomatch prims.setupCell_injective e
  simp only [Primitives.prgAnswer, StateT.run_bind, hashAnswer_merge prims h, bind_map_left,
    map_bind]
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem programAnswer_merge {table : SaltTable} (x : (t : ι) × hs.Range t)
    (h : CellFree prims table x.1) (cache : hs.QueryCache) :
    (Dkg.programAnswer prims.fixed x).run (mergeCache prims cache table) =
      (fun z => (z.1, mergeCache prims z.2 table)) <$>
        (Dkg.programAnswer prims.fixed x).run cache := by
  simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind,
    mergeCache_of_free prims h]
  split_ifs
  · simp
  · simp [mergeCache_cacheQuery_of_free prims h]

theorem localAnswer_merge (table : SaltTable) (t : (LocalSpec hs C).Domain)
    (h : ∀ q, t = .inr (.inl q) → CellFree prims table q) (cache : hs.QueryCache) :
    (prims.localAnswer t).run (mergeCache prims cache table) =
      (fun z => (z.1, mergeCache prims z.2 table)) <$> (prims.localAnswer t).run cache := by
  rcases t with u | q | x
  · simp [Primitives.localAnswer, unifFwdImpl]
  · exact hashAnswer_merge prims (h q rfl) cache
  · exact prgAnswer_merge prims table x cache

theorem localProgram_inl (t : (LocalSpec hs C).Domain) :
    (prims.localAnswer + prims.programAnswer : QueryImpl (SimulatorSpec (RoSpec hs C))
      (StateT hs.QueryCache ProbComp)) (Sum.inl t) = prims.localAnswer t := rfl

theorem localProgram_inr (x : (ProgramSpec (RoSpec hs C)).Domain) :
    (prims.localAnswer + prims.programAnswer : QueryImpl (SimulatorSpec (RoSpec hs C))
      (StateT hs.QueryCache ProbComp)) (Sum.inr x) = prims.programAnswer x := rfl

/-- A call of the world whose cell of the hash cache has no value in the separate table runs on
the merged state as on the state, with the table merged over the end. -/
theorem loggedWorld_merge (D : C.Coalition) (table : SaltTable)
    (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : ∀ q, mainCell t = some q → CellFree prims table q) (st : LogState hs C) :
    (loggedWorld prims D t).run (mergeLog prims table st) =
      (fun z => (z.1, mergeLog prims table z.2)) <$> (loggedWorld prims D t).run st := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  all_goals simp only [loggedWorld, streamWorld, onHash, mergeLog, StateT.run_mk,
    Functor.map_map]
  · rw [localProgram_inl, localAnswer_merge prims table (Sum.inl u) (fun _ e => nomatch e),
      Functor.map_map]
    rfl
  · rw [localProgram_inl, localAnswer_merge prims table (Sum.inr (Sum.inl q)) (fun q' e => by
      cases e; exact h _ rfl), Functor.map_map]
    rfl
  · rw [localProgram_inl, localAnswer_merge prims table (Sum.inr (Sum.inr x))
      (fun _ e => nomatch e), Functor.map_map]
    rfl
  · rw [localProgram_inr]
    change _ <$> (Dkg.programAnswer prims.fixed ⟨q, v⟩).run _ =
      _ <$> (Dkg.programAnswer prims.fixed ⟨q, v⟩).run _
    rw [programAnswer_merge prims ⟨q, v⟩ (h q rfl), Functor.map_map]
    rfl
  · rw [localProgram_inr]
    change _ <$> (pure false : StateT hs.QueryCache ProbComp Bool).run _ =
      _ <$> (pure false : StateT hs.QueryCache ProbComp Bool).run _
    simp
  · rw [localAnswer_merge prims table (Sum.inl u) (fun _ e => nomatch e), Functor.map_map]
    rfl
  · rw [localAnswer_merge prims table (Sum.inr (Sum.inl q)) (fun q' e => by
      cases e; exact h _ rfl), Functor.map_map]
    rfl
  · split_ifs
    · simp only [StateT.run_mk, Functor.map_map]
    · simp only [StateT.run_mk, Functor.map_map]
      rw [localAnswer_merge prims table (Sum.inr (Sum.inr x)) (fun _ e => nomatch e),
        Functor.map_map]
      rfl

/-! ## The caches only grow -/

/-- Each cell with a value in `c` has the same value in `c'`. -/
def Grows {κ : Type} {spec : OracleSpec κ} (c c' : spec.QueryCache) : Prop :=
  ∀ t v, c t = some v → c' t = some v

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Grows.refl {κ : Type} {spec : OracleSpec κ} (c : spec.QueryCache) : Grows c c :=
  fun _ _ h => h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Grows.trans {κ : Type} {spec : OracleSpec κ} {c c' c'' : spec.QueryCache}
    (h : Grows c c') (h' : Grows c' c'') : Grows c c'' := fun t v hv => h' t v (h t v hv)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem grows_cacheQuery {κ : Type} [DecidableEq κ] {spec : OracleSpec κ} (c : spec.QueryCache)
    (t : κ) (u : spec.Range t) (ht : c t = none) : Grows c (c.cacheQuery t u) := by
  intro t' v hv
  by_cases e : t' = t
  · subst e
    rw [ht] at hv
    cases hv
  · rw [QueryCache.cacheQuery_of_ne _ _ e]
    exact hv

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of a lazy random function grows its cache and sets the asked cell. -/
theorem randomOracle_grows {κ : Type} [DecidableEq κ] {spec : OracleSpec κ}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] (t : κ) (c : spec.QueryCache) :
    ∀ z ∈ support ((spec.randomOracle t).run c), Grows c z.2 ∧ z.2 t ≠ none := by
  intro z hz
  rw [randomOracle.run_eq] at hz
  cases hc : c t with
  | some v =>
    rw [hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Grows.refl c, by simp [hc]⟩
  | none =>
    rw [hc] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨grows_cacheQuery c t u hc, by simp⟩

theorem hashAnswer_grows (q : ι) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer q).run c), Grows c z.2 := by
  intro z hz
  simp only [Primitives.hashAnswer, Dkg.hashAnswer] at hz
  cases hf : prims.fixed q with
  | some u =>
    rw [hf] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Grows.refl c
  | none =>
    rw [hf] at hz
    exact (randomOracle_grows _ c z hz).1

theorem localAnswer_grows (t : (LocalSpec hs C).Domain) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.localAnswer t).run c), Grows c z.2 := by
  intro z hz
  rcases t with u | q | x
  · simp [Primitives.localAnswer, unifFwdImpl] at hz
    obtain ⟨_, rfl⟩ := hz
    exact Grows.refl c
  · exact hashAnswer_grows prims q c z hz
  · simp only [Primitives.localAnswer, QueryImpl.add_apply_inr, Primitives.prgAnswer,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hashAnswer_grows prims _ c w hw

omit [∀ t, SampleableType (hs.Range t)] in
/-- A programming call grows the cache, and it sets a cell of `H` with no value outside the
table. -/
theorem programAnswer_grows (x : (ProgramSpec (RoSpec hs C)).Domain) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.programAnswer x).run c), Grows c z.2 ∧
      (∀ t, x.1 = .inl t → c t = none → prims.fixed t = none → z.2 t ≠ none) := by
  intro z hz
  rcases x with ⟨t | y, v⟩
  · change z ∈ support ((Dkg.programAnswer prims.fixed ⟨t, v⟩).run c) at hz
    simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hif
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨Grows.refl c, fun t' e hn hm => ?_⟩
      cases e
      rcases hif with hif | hif
      · rw [hm] at hif
        simp at hif
      · rw [hn] at hif
        simp at hif
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      push Not at hif
      have hn : c t = none := Option.not_isSome_iff_eq_none.mp (by simpa using hif.2)
      refine ⟨grows_cacheQuery c t v hn, fun t' e _ _ => ?_⟩
      cases e
      simp
  · change z ∈ support ((pure false : StateT hs.QueryCache ProbComp Bool).run c) at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Grows.refl c, fun _ e => nomatch e⟩

theorem loggedWorld_grows (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (st : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run st), Grows st.1.1 z.2.1.1 ∧
      Grows st.1.2 z.2.1.2 := by
  intro z hz
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, support_map,
    Set.mem_image] at hz
  all_goals try rw [localProgram_inl] at hz
  all_goals try rw [localProgram_inr] at hz
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨localAnswer_grows prims (Sum.inl u) _ w' hw', Grows.refl _⟩
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨localAnswer_grows prims (Sum.inr (Sum.inl q)) _ w' hw', Grows.refl _⟩
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨localAnswer_grows prims (Sum.inr (Sum.inr x)) _ w' hw', Grows.refl _⟩
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨(programAnswer_grows prims p _ w' hw').1, Grows.refl _⟩
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨localAnswer_grows prims (Sum.inl u) _ w' hw', Grows.refl _⟩
  · obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
    exact ⟨localAnswer_grows prims (Sum.inr (Sum.inl q)) _ w' hw', Grows.refl _⟩
  · split_ifs at hz
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
      exact ⟨Grows.refl _, (randomOracle_grows _ _ w' hw').1⟩
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz
      exact ⟨localAnswer_grows prims (Sum.inr (Sum.inr x)) _ w' hw', Grows.refl _⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem placeSalt_of_grows {h h' : HiddenCache C} (hg : Grows h h') (name : KeyName C)
    (key : Seed) (ρ : ℕ) (hfull : ∀ position < 256, h ((name, key), ρ, 2, position) ≠ none) :
    placeSalt h' name key ρ = placeSalt h name key ρ := by
  unfold placeSalt
  refine List.map_congr_left fun position hp => ?_
  have hlt : position < 256 := List.mem_range.mp hp
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hfull position hlt)
  rw [hv, hg _ v hv]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fullHiddenSalts_mono (D : C.Coalition) {h h' : HiddenCache C} (hg : Grows h h') :
    fullHiddenSalts D h ⊆ fullHiddenSalts D h' := by
  rintro salt ⟨T, key, ρ, hT, hfull, rfl⟩
  refine ⟨T, key, ρ, hT, fun position hp => ?_, (placeSalt_of_grows hg _ key ρ hfull).symm⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hfull position hp)
  rw [hg _ v hv]
  simp

/-! ## The calls of `H` in `loggedWorld` -/

theorem loggedWorld_freeHash (D : C.Coalition) (q : ι) (st : LogState hs C) :
    (loggedWorld prims D (.inr (.inr (.inl q)))).run st =
      (fun r => (r.1, ((r.2, st.1.2), st.2))) <$> (prims.hashAnswer q).run st.1.1 := by
  simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, Functor.map_map]
  have hc : countedCells (hs := hs) (C := C) (.inr (.inr (.inl q))) = [] := rfl
  rw [hc, List.append_nil]
  rfl

theorem loggedWorld_countedHash (D : C.Coalition) (q : ι) (st : LogState hs C) :
    (loggedWorld prims D (.inl (.inl (.inr (.inl q))))).run st =
      (fun r => (r.1, ((r.2, st.1.2), st.2 ++ [q]))) <$> (prims.hashAnswer q).run st.1.1 := by
  simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, Functor.map_map]
  rfl

theorem hashAnswer_digest (salt : List Bit) (history : Seed) :
    prims.hashAnswer (prims.setupCell (.digest salt history)) =
      hs.randomOracle (prims.setupCell (.digest salt history)) :=
  prims.hashAnswer_setupCell _

end ThresholdLeanXmssSecurity.DkgSecurityProof
