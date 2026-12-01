module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CountsList
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Count

/-!
# The count of the named shifts in the reference run

`shiftCell T parts δ` is the hidden cell of `T` on the parts shifted by `δ`, injective in `δ`. At
most `h - 1` shifts hit the hidden cell of another hidden term (`hiddenShifts`). `gauge` counts
the other named shifts and grows by at most one at each call of `ShiftCharged`. `PartsWalk` bounds
these calls of the reference suffix by `(n + 1) k`, which gives `PartsCount`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal (seedGenAt commitAddress commitDrawsAt)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The cell of a call -/

/-- The cell of a counted call of `H`, of a programming call or of a free call of `H`. -/
def cellOf : (WorldSpec (RoSpec hs C)).Domain → Option ι
  | .inl (.inl (.inr (.inl q))) => some q
  | .inl (.inr ⟨.inl q, _⟩) => some q
  | .inr (.inr (.inl q)) => some q
  | _ => none

/-- A call of `loggedWorld` changes the cache only at the cell of the call or at a stream key. -/
theorem loggedWorld_cacheCell (prims : Primitives hs C) (D : C.Coalition)
    (t : (WorldSpec (RoSpec hs C)).Domain) (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w), ∀ Y : ι,
      z.2.1.1 Y ≠ w.1.1 Y → cellOf t = some Y ∨ ∃ key, Y = prims.streamCell key := by
  intro z hz Y hd
  simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rcases t with (u | p) | u
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    rw [localProgram_inl] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rcases localAnswer_other prims u _ r' hr' _ hd with rfl | ⟨key, hk⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨key, hk⟩
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    rw [localProgram_inr] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have e := programAnswer_other prims p _ r' hr' _ hd
    obtain ⟨q, v⟩ := p
    dsimp only at e
    subst e
    exact Or.inl rfl
  · rcases u with n | q | x
    · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      rcases localAnswer_other prims (Sum.inl n) _ r' hr' _ hd with h | ⟨key, hk⟩
      · cases h
      · exact Or.inr ⟨key, hk⟩
    · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      rcases localAnswer_other prims (Sum.inr (Sum.inl q)) _ r' hr' _ hd with h | ⟨key, hk⟩
      · cases h
        exact Or.inl rfl
      · exact Or.inr ⟨key, hk⟩
    · simp only [streamWorld] at hr
      split_ifs at hr
      · simp only [StateT.run_mk, support_map, Set.mem_image] at hr
        obtain ⟨r', -, rfl⟩ := hr
        exact absurd rfl hd
      · simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        rcases localAnswer_other prims (Sum.inr (Sum.inr x)) _ r' hr' _ hd with h | ⟨key, hk⟩
        · cases h
        · exact Or.inr ⟨key, hk⟩

/-! ## The cells of the shifts -/

section Cells

variable (prims : Primitives hs C) (D : C.Coalition) (T : C.Term) (parts : C.Party → Parts C)

/-- The hidden cell of `T` on the parts shifted by `δ` at the holders of `T`. -/
def shiftCell (δ : {k // k ∈ C.holders T} → Seed) : ι :=
  prims.setupCell (hiddenInput (SeedCompare.shiftAll T (extendShift T δ) parts) T)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftCell_eq (δ : {k // k ∈ C.holders T} → Seed) :
    shiftCell prims T parts δ = prims.setupCell (.derive .seedGen .term
      ((seedGenHolderList T).map fun k => seedXor ((parts k).term T) (extendShift T δ k))) := by
  simp [shiftCell, hiddenInput, SeedCompare.shiftAll, shiftParts]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftCell_injective : Function.Injective (shiftCell prims T parts) := by
  intro δ δ' h
  rw [shiftCell_eq, shiftCell_eq] at h
  have h := prims.setupCell_injective h
  simp only [SetupQuery.derive.injEq, true_and] at h
  funext k
  have hmem : k.1 ∈ seedGenHolderList T := by
    simp [seedGenHolderList, Committee.parties, k.2]
  have hk := (List.map_inj_left.1 h) k.1 hmem
  simp only [extendShift, k.2, ↓reduceDIte] at hk
  have hk' := congrArg (fun v => seedXor ((parts k.1).term T) v) hk
  simp only [seedXor_cancel_left] at hk'
  exact hk'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftCell_ne_streamKey (δ : {k // k ∈ C.holders T} → Seed) (key : Seed) :
    shiftCell prims T parts δ ≠ prims.streamCell key := by
  rw [shiftCell_eq]
  exact fun h => by have := prims.setupCell_injective h; cases this

/-- The cell `Y` is the hidden cell of a hidden term other than `T`. -/
def OtherHidden (Y : ι) : Prop :=
  ∃ T', T' ≠ T ∧ ¬ KnownTo D.1 T' ∧ Y = prims.setupCell (hiddenInput parts T')

/-- The shifts whose cell is the hidden cell of another hidden term. -/
def hiddenShifts : Set ({k // k ∈ C.holders T} → Seed) :=
  {δ | OtherHidden prims D T parts (shiftCell prims T parts δ)}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem encard_hiddenShifts (hT : ¬ KnownTo D.1 T) :
    (hiddenShifts prims D T parts).encard ≤ (((hiddenTerms D).card - 1 : ℕ) : ℕ∞) := by
  rw [← (shiftCell_injective prims T parts).injOn.encard_image]
  have hsub : shiftCell prims T parts '' hiddenShifts prims D T parts ⊆
      (fun T' => prims.setupCell (hiddenInput parts T')) '' ↑((hiddenTerms D).erase T) := by
    rintro _ ⟨δ, ⟨T', hne, hk, he⟩, rfl⟩
    exact ⟨T', by simp [hiddenTerms, hne, hk], he.symm⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (by simp [hiddenTerms, hT])]

/-- The shifts whose cell is in the cache or in the list of the programming cells. -/
def namedSet (cache : hs.QueryCache) (list : List (RoSpec hs C).Domain) :
    Set ({k // k ∈ C.holders T} → Seed) :=
  {δ | (cache (shiftCell prims T parts δ)).isSome ∨ .inl (shiftCell prims T parts δ) ∈ list}

omit [∀ t, SampleableType (hs.Range t)] in
theorem coe_partsNamed (s : PartsState hs C) :
    (↑(partsNamed prims T parts s) : Set _) = namedSet prims T parts s.1.1.1 s.2.2 := by
  ext δ
  simp only [partsNamed, Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

/-- The named shifts outside `hiddenShifts`. -/
def gauge (cache : hs.QueryCache) (list : List (RoSpec hs C).Domain) : ℕ∞ :=
  (namedSet prims T parts cache list \ hiddenShifts prims D T parts).encard

/-- A call at the cell of a shift outside `hiddenShifts`. -/
def ShiftCharged (t : (WorldSpec (RoSpec hs C)).Domain) : Prop :=
  ∃ δ, cellOf t = some (shiftCell prims T parts δ) ∧ δ ∉ hiddenShifts prims D T parts

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem gauge_step {c c' : hs.QueryCache} {l l' : List (RoSpec hs C).Domain}
    {t : (WorldSpec (RoSpec hs C)).Domain}
    (h : namedSet prims T parts c' l' ⊆
      namedSet prims T parts c l ∪ {δ | cellOf t = some (shiftCell prims T parts δ)}) :
    gauge prims D T parts c' l' ≤
      gauge prims D T parts c l + if ShiftCharged prims D T parts t then 1 else 0 := by
  unfold gauge
  have hsub : namedSet prims T parts c' l' \ hiddenShifts prims D T parts ⊆
      (namedSet prims T parts c l \ hiddenShifts prims D T parts) ∪
      ({δ | cellOf t = some (shiftCell prims T parts δ)} \ hiddenShifts prims D T parts) := by
    rintro δ ⟨h1, h2⟩
    rcases h h1 with h3 | h3
    · exact Or.inl ⟨h3, h2⟩
    · exact Or.inr ⟨h3, h2⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans (add_le_add le_rfl ?_))
  split_ifs with hc
  · exact Set.encard_le_one_iff.2 fun a b ha hb =>
      shiftCell_injective prims T parts (Option.some_injective _ (ha.1.symm.trans hb.1))
  · simp only [nonpos_iff_eq_zero, Set.encard_eq_zero]
    exact Set.eq_empty_iff_forall_notMem.2 fun δ hδ => hc ⟨δ, hδ.1, hδ.2⟩

theorem loggedWorld_named (t : (WorldSpec (RoSpec hs C)).Domain) (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w), ∀ l : List (RoSpec hs C).Domain,
      namedSet prims T parts z.2.1.1 l ⊆
        namedSet prims T parts w.1.1 l ∪ {δ | cellOf t = some (shiftCell prims T parts δ)} := by
  intro z hz l δ hδ
  rcases hδ with h | h
  · by_cases he : z.2.1.1 (shiftCell prims T parts δ) = w.1.1 (shiftCell prims T parts δ)
    · exact Or.inl (Or.inl (by rw [← he]; exact h))
    · rcases loggedWorld_cacheCell prims D t w z hz _ he with h' | ⟨key, hk⟩
      · exact Or.inr h'
      · exact absurd hk (shiftCell_ne_streamKey prims T parts δ key)
  · exact Or.inl (Or.inr h)

theorem loggedWorld_gauge (t : (WorldSpec (RoSpec hs C)).Domain) (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w),
      gauge prims D T parts z.2.1.1 [] ≤
        gauge prims D T parts w.1.1 [] + if ShiftCharged prims D T parts t then 1 else 0 :=
  fun z hz => gauge_step prims D T parts (loggedWorld_named prims D T parts t w z hz [])

theorem partsWorld_named (t : (WorldSpec (RoSpec hs C)).Domain) (s : PartsState hs C) :
    ∀ z ∈ support ((partsWorld prims D t).run s), namedSet prims T parts z.2.1.1.1 z.2.2.2 ⊆
      namedSet prims T parts s.1.1.1 s.2.2 ∪ {δ | cellOf t = some (shiftCell prims T parts δ)} := by
  intro z hz
  unfold partsWorld at hz
  split at hz
  · split_ifs at hz
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact Set.subset_union_left
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      exact loggedWorld_named prims D T parts _ s.1 r hr s.2.2
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rintro δ (h | h)
    · rcases loggedWorld_named prims D T parts _ s.1 r hr s.2.2 (Or.inl h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rcases List.mem_append.1 h with h' | h'
      · exact Or.inl (Or.inr h')
      · rw [List.mem_singleton] at h'
        refine Or.inr ?_
        rename_i p
        obtain ⟨q, v⟩ := p
        dsimp only at h'
        subst h'
        rfl
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact loggedWorld_named prims D T parts _ s.1 r hr s.2.2

theorem partsWorld_gauge (t : (WorldSpec (RoSpec hs C)).Domain) (s : PartsState hs C) :
    ∀ z ∈ support ((partsWorld prims D t).run s),
      gauge prims D T parts z.2.1.1.1 z.2.2.2 ≤
        gauge prims D T parts s.1.1.1 s.2.2 + if ShiftCharged prims D T parts t then 1 else 0 :=
  fun z hz => gauge_step prims D T parts (partsWorld_named prims D T parts t s z hz)

/-- A free call or a programming call of `ShiftCharged`. -/
def FreeCharged (t : (WorldSpec (RoSpec hs C)).Domain) : Prop :=
  ShiftCharged prims D T parts t ∧ ¬ DkgSecurityProof.Logged t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftCharged_cases (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : ShiftCharged prims D T parts t) :
    DkgSecurityProof.Logged t ∨ FreeCharged prims D T parts t := by
  by_cases hl : DkgSecurityProof.Logged t
  · exact Or.inl hl
  · exact Or.inr ⟨h, hl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeCharged_cases (t : (WorldSpec (RoSpec hs C)).Domain) (h : FreeCharged prims D T parts t) :
    SetupBudgets.HonestP (fun u : (LocalSpec hs C).Domain => ∃ q, u = .inr (.inl q)) t ∨
      WorldProgramQuery t := by
  obtain ⟨⟨δ, hc, -⟩, hl⟩ := h
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals first
    | exact absurd trivial hl
    | exact Or.inr trivial
    | exact Or.inl ⟨_, rfl⟩
    | simp [cellOf] at hc

/-- The start of the adversary makes no free call and no programming call. -/
theorem noFree_observe {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (observe oa) (FreeCharged prims D T parts) 0 := by
  have h := SetupBudgets.honestP_adversary (fun u : (LocalSpec hs C).Domain => ∃ q, u = .inr (.inl q)) oa
  rw [← fst_observe] at h
  exact FirstCounts.isQueryBoundP_add (freeCharged_cases prims D T parts) _ 0 0
    ((isQueryBoundP_map_iff _ _ _).1 h) ((noCall_iff _ _).1 (noProgram_observe oa))

end Cells

/-! ## The glue -/

section Glue

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The reference suffix of a term `T` with no corrupt holder makes at most `(n + 1) k` free calls or
programming calls at the cell of a shift outside `hiddenShifts`, for each result `x` of the prefix.
Each known term gives one programming cell and at most one derive cell at each honest operator. The
derivations of `T` ask `markCell`, and a derivation of another hidden term asks its hidden cell. -/
def PartsWalk : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (x : SeedCompare.PrefixOut hs C A.net.State), ¬ KnownTo D.1 T →
    IsQueryBoundP (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
      (commitAddress x.2.2) (termMark D x.2.2 T)) (FreeCharged prims D T x.2.2)
      ((C.n + 1) * (knownTerms D).card)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem suffixAt_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (x : SeedCompare.PrefixOut hs C A.net.State) :
    suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x (commitAddress x.2.2)
        (termMark D x.2.2 T) =
      suffixOf prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x (seedGenAt prims D A.net
        x.1.1 x.1.2 x.2.1.1 x.2.1.2.2 x.2.2 (commitAddress x.2.2) (termMark D x.2.2 T)) := rfl

omit [Fintype E] [DecidableEq E] in
/-- `PartsWalk` gives `PartsCount`. -/
theorem partsCount_of_walk (walk : PartsWalk prims K circuits settings runLimit) :
    PartsCount prims K circuits settings runLimit := by
  intro D A q bounded T hT r hr
  obtain ⟨start, step, forge, hsum, hstart, hround, hforge⟩ := bounded
  have hstart' : IsQueryBoundP A.net.start (DkgSecurityProof.HashCall (hs := hs)) start :=
    isQueryBoundP_of_queryCostAtMost hstart LoggedCount.hashCall_ownCost
  have hround' := round_bound A step hround
  have hforge' : ∀ out, cost (restForgeCharge (callCharge (DkgSecurityProof.HashCall (hs := hs))))
      (A.forge out) ≤ (forge : ℕ∞) :=
    fun out => (PFunctor.FreeM.cost_mono LoggedCount.forgeCharge_le_forgeHashCost _).trans
      ((queryCostAtMost_iff_cost_le _ _ _).1 (hforge out))
  simp only [partsRef, prefix_run, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨a, ha, b, -, parts, -, z, hz, rfl⟩ := hr
  have hpre := measure_le (loggedWorld prims D) (fun w => gauge prims D T parts w.1.1 [])
    (ShiftCharged prims D T parts) (loggedWorld_gauge prims D T parts) _ start
    ((FirstCounts.isQueryBoundP_add (shiftCharged_cases prims D T parts) _ start 0
      (DkgSecurityProof.logged_observe _ _ hstart') (noFree_observe prims D T parts _)).mono
        (Nat.add_zero _).le) _ a ha
  have hsg : IsQueryBoundP (seedGenAt prims D A.net a.1.1 a.1.2 b.1 b.2.2 parts (commitAddress parts)
      (termMark D parts T)) DkgSecurityProof.Logged (setupRounds * step) :=
    logged_seedGenShape prims D A.net step hround' a.1.1 a.1.2 b.1 b.2.2 parts _
      (noLogged_commitDrawsAt prims D (commitAddress parts)) _ _ _
  have hlog := logged_suffixOf prims K circuits settings runLimit D A step forge hround' hforge'
    ((a.1, b, parts)) _ hsg
  rw [← suffixAt_eq] at hlog
  have hsuf := measure_le (partsWorld prims D) (fun s => gauge prims D T parts s.1.1.1 s.2.2)
    (ShiftCharged prims D T parts) (partsWorld_gauge prims D T parts) _ _
    (FirstCounts.isQueryBoundP_add (shiftCharged_cases prims D T parts) _ _ _ hlog
      (walk D A T (a.1, b, parts) hT)) _ z hz
  have h0 : gauge prims D T parts (∅ : hs.QueryCache) [] = 0 := by
    simp [gauge, namedSet]
  rw [h0, zero_add] at hpre
  have hH := encard_hiddenShifts prims D T parts hT
  have hcard : ((partsNamed prims T parts z.2).card : ℕ∞) ≤ gauge prims D T parts z.2.1.1.1 z.2.2.2 +
      (hiddenShifts prims D T parts).encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, coe_partsNamed]
    refine (Set.encard_le_encard fun δ hδ => ?_).trans (Set.encard_union_le _ _)
    by_cases h : δ ∈ hiddenShifts prims D T parts
    · exact Or.inr h
    · exact Or.inl ⟨hδ, h⟩
  have hb := budget_arith circuits settings runLimit start step forge q hsum
  have key : ((partsNamed prims T parts z.2).card : ℕ∞) ≤
      ((q + ((hiddenTerms D).card - 1) + (C.n + 1) * (knownTerms D).card : ℕ) : ℕ∞) := by
    refine hcard.trans ((add_le_add (hsuf.trans (add_le_add hpre le_rfl)) hH).trans ?_)
    have hnat : start + (setupRounds * step + ((gameRounds circuits settings runLimit - setupRounds) *
        step + forge) + (C.n + 1) * (knownTerms D).card) + ((hiddenTerms D).card - 1) ≤
        q + ((hiddenTerms D).card - 1) + (C.n + 1) * (knownTerms D).card := by omega
    exact_mod_cast hnat
  exact_mod_cast key

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
