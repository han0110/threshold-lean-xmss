module

public import ThresholdLeanXmssDkg.Proofs.List
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoBlock

/-!
# The bound for the pairs in the block of round 2

`PairEvent D ks p c` states that for an honest pair `p` that shares a hidden term, the two shared
key cells are distinct and hold one value in the cache `c`.
`blockBound` proves `BlockBound`. The block is pass 1 and then pass 2 of all operators.
A cell with a value at the start gives `EchoPrior` by `CacheInv`, else the two cells collide with
probability at most `1 / 2^256`, and the union over the pairs gives `C(n,2) / 2^256`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

omit [∀ t, SampleableType (hs.Range t)] in
theorem hiddenTermOf_shared (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
    (L : List Seed) :
    hiddenTermOf prims D parts (prims.setupCell (.sharedKeys .seedGen L)) = none := by
  unfold hiddenTermOf
  rw [dite_eq_right]
  rintro ⟨T, -, h⟩
  have := prims.setupCell_injective h
  simp [hiddenInput] at this

/-- An answer of the lazy random oracle is the value of the cache at its cell. -/
theorem randomOracle_cached (q : ι) (c : hs.QueryCache) :
    ∀ z ∈ support ((hs.randomOracle q).run c), z.2 q = some z.1 := by
  intro z hz
  rcases hc : c q with _ | u
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc] at hz
    erw [support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_self _ _ _
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hc

omit [DecidableEq ι] in
/-- A setup call on the local oracles is the decoded query of its cell. -/
theorem liftComp_roSetup (prims : Primitives hs C) (L : SetupQuery C) :
    liftComp (roSetup prims L) (LocalSpec hs C) = prims.setupEquiv L <$>
      (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl (prims.setupCell L)))) :
        OracleComp (LocalSpec hs C) _) := by
  simp [roSetup]
  rfl

section Facts

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
    (seed : C.Term → Seed)

/-- The support fact of pass 2 of operator `j` with the keys `k` of pass 1. -/
def PassTwoGood (j : C.Party) (k : Option (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (a : Option (SeedGenEchoData C)) (c : hs.QueryCache) : Prop :=
  match k with
  | none => a = none
  | some keys => ∃ sh, a = some (keys, sh) ∧
      ∀ l : C.Party, seedAt prims c (sharedAddress j l keys.2.1) = some (sh.getD l.val zeroSeed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTwoGood_mono (j : C.Party) (k : Option (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (a : Option (SeedGenEchoData C)) (c c' : hs.QueryCache) (h : c ≤ c') :
    PassTwoGood prims j k a c → PassTwoGood prims j k a c' := by
  rcases k with _ | keys
  · exact id
  · rintro ⟨sh, ha, hc⟩
    exact ⟨sh, ha, fun l => seedAt_mono prims h (hc l)⟩

theorem shared_run (L : List Seed) (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
      (liftComp (roSetup prims (.sharedKeys .seedGen L)) (LocalSpec hs C))).run c),
      seedAt prims z.2 (.sharedKeys .seedGen L) = some z.1 := by
  intro z hz
  rw [liftComp_roSetup, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [simulateQ_spec_query, compLocal_none prims D parts seed (hiddenTermOf_shared prims D parts L)]
    at hy
  change y ∈ support ((prims.hashAnswer _).run c) at hy
  rw [prims.hashAnswer_setupCell] at hy
  simp [seedAt, randomOracle_cached _ c y hy]

theorem passTwo_good (j : C.Party) (k : Option (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed) (passTwo prims j k)).run c),
      PassTwoGood prims j k z.1 z.2 := by
  intro z hz
  rcases k with _ | keys
  · simp only [passTwo, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    rfl
  · simp only [passTwo, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    refine ⟨p.1, rfl, fun l => ?_⟩
    have hF := compLocal_mapM_support prims D parts seed _
      (fun l v c => seedAt prims c (sharedAddress j l keys.2.1) = some v)
      (fun _ _ _ _ h hv => seedAt_mono prims h hv)
      (fun l c z hz => shared_run prims D parts seed _ c z hz) C.parties c p hp
    exact SigningOwnWalkBuild.forall₂_finRange zeroSeed hF l

/-- The support fact of pass 1 of operator `j`. -/
def PassOneGood (j : C.Party) (a : Option (Seed × (C.Term → Seed) × (C.Party → Seed))) : Prop :=
  ∀ keys, a = some keys → ∀ T, ¬ KnownTo D.1 T → j ∈ C.holders T →
    keys.2.1 T = heldSeed prims D parts seed T

theorem derive_hidden {E : Type} (j : C.Party) (inbox : Mail C E) (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
      (deriveKeys prims.hash .seedGen j (normView D parts j inbox))).run c),
      ∀ T, ¬ KnownTo D.1 T → j ∈ C.holders T → z.1.2.1 T = heldSeed prims D parts seed T := by
  rw [deriveKeys_normView]
  intro z hz T hT hj
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨p1, -, p2, hp2, p3, -, rfl⟩ := hz
  have hF := compLocal_mapM_support prims D parts seed _
    (fun T v _ => ¬ KnownTo D.1 T → j ∈ C.holders T → v = heldSeed prims D parts seed T)
    (fun _ _ _ _ _ h => h) (fun T c z hz => ?_) C.terms p1.2 p2 hp2
  · exact forall₂_getD_idxOf _ _ _ hF T (by simp [Committee.terms]) zeroSeed hT hj
  · intro hT hj
    rw [ite_eq_left hj, termAddress_hidden D parts j inbox T hT] at hz
    obtain ⟨T', hT'⟩ : ∃ T', hiddenTermOf prims D parts
        (prims.setupCell (hiddenInput parts T)) = some T' := by
      unfold hiddenTermOf
      rw [dite_eq_left ⟨T, hT, rfl⟩]
      exact ⟨_, rfl⟩
    rw [liftComp_roSetup, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [simulateQ_spec_query, compLocal_some prims D parts seed hT'] at hy
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    simp only [heldSeed, hT']
    rw [hiddenValue, setupEquiv_cast_symm prims
      (prims.setupCell_injective (hiddenTermOf_cell prims hT')).symm]

theorem passOne_good {E : Type} (committed : C.Party → Mail C E) (d : C.Party → Option Unit)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
      (passOne prims D parts committed d sent j)).run c),
      PassOneGood prims D parts seed j z.1 := by
  intro z hz keys hk
  unfold passOne at hz
  by_cases hj : j ∈ D.1
  · rw [ite_eq_left hj] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hk
    cases hk
  rw [ite_eq_right hj] at hz
  rcases hd : d j with _ | u
  · simp only [hd, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hk
    cases hk
  simp only [hd] at hz
  by_cases ha : anyAbort (blockInbox D parts d sent j) = true
  · rw [ite_eq_left ha] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hk
    cases hk
  rw [ite_eq_right ha] at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨p, -, hz⟩ := hz
  split_ifs at hz
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
      Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    cases hk
    exact derive_hidden prims D parts seed j _ p.2 r hr
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hk
    cases hk

end Facts

/-! ## The assembly -/

section Assembly

/-- For the unordered pair `p` of honest operators that share a hidden term, with keys `ks` of pass
1, the two shared key cells are distinct and hold one value in the cache `c`. -/
def PairEvent (prims : Primitives hs C) (D : C.Coalition) (ks : C.Party → Option (Seed ×
    (C.Term → Seed) × (C.Party → Seed)))
    (p : C.Pair) (c : hs.QueryCache) : Prop :=
  ∃ ki kj, p.1.1 ∉ D.1 ∧ p.1.2 ∉ D.1 ∧ SharesHidden D p.1.1 p.1.2 ∧ ks p.1.1 = some ki ∧ ks p.1.2 =
      some kj ∧
    sharedAddress p.1.1 p.1.2 ki.2.1 ≠ sharedAddress p.1.2 p.1.1 kj.2.1 ∧
    seedAt prims c (sharedAddress p.1.1 p.1.2 ki.2.1) ≠ none ∧
    seedAt prims c (sharedAddress p.1.1 p.1.2 ki.2.1) = seedAt prims c
        (sharedAddress p.1.2 p.1.1 kj.2.1)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On the support of pass 2, `EchoBad` gives `PairEvent` for one unordered pair. -/
theorem pairEvent_of_bad (prims : Primitives hs C) (D : C.Coalition)
    (ks : C.Party → Option (Seed × (C.Term → Seed) × (C.Party → Seed)))
    (z : (C.Party → Option (SeedGenEchoData C)) × hs.QueryCache) (hgood : ∀ j, PassTwoGood prims j
        (ks j) (z.1 j) z.2)
    (hb : EchoBad D (.inr ((0 : ℕ), (), z.1) : EchoPoint C Unit)) :
    ∃ p ∈ (Finset.univ : Finset C.Pair), PairEvent prims D ks p z.2 := by
  obtain ⟨i, j, x, y, hi, hj, hij, hs, hx, hy, hne⟩ := hb
  change z.1 i = some x at hx
  change z.1 j = some y at hy
  have gi := hgood i
  have gj := hgood j
  rcases hki : ks i with _ | ki
  · simp only [PassTwoGood, hki] at gi
    rw [gi] at hx
    cases hx
  rcases hkj : ks j with _ | kj
  · simp only [PassTwoGood, hkj] at gj
    rw [gj] at hy
    cases hy
  simp only [PassTwoGood, hki, hkj] at gi gj
  obtain ⟨shi, hxi, hci⟩ := gi
  obtain ⟨shj, hyj, hcj⟩ := gj
  rw [hxi] at hx
  rw [hyj] at hy
  cases hx
  cases hy
  have hca := hci j
  have hcb := hcj i
  have hL : (echoList i j (ki, shi) = echoList j i (kj, shj)) ↔
      ki.1 = kj.1 ∧ sharedAddress i j ki.2.1 = sharedAddress j i kj.2.1 := by
    simp only [echoList, sharedAddress, List.cons.injEq, SetupQuery.sharedKeys.injEq, true_and]
  have hH : (echoOf .seedGen ki shi j = echoOf .seedGen kj shj i) ↔
      ki.1 = kj.1 ∧ shi.getD j.val zeroSeed = shj.getD i.val zeroSeed := by
    simp [echoOf]
  rw [hL, hH] at hne
  have key : sharedAddress i j ki.2.1 ≠ sharedAddress j i kj.2.1 ∧
      seedAt prims z.2 (sharedAddress i j ki.2.1) ≠ none ∧
      seedAt prims z.2 (sharedAddress i j ki.2.1) = seedAt prims z.2
          (sharedAddress j i kj.2.1) := by
    by_cases hP : ki.1 = kj.1
    · by_cases hab : sharedAddress i j ki.2.1 = sharedAddress j i kj.2.1
      · exfalso
        refine hne ⟨fun _ => ⟨hP, ?_⟩, fun _ => ⟨hP, hab⟩⟩
        rw [hab, hcb] at hca
        exact (Option.some.inj hca).symm
      · have hsh : shi.getD j.val zeroSeed = shj.getD i.val zeroSeed := by
          by_contra h
          exact hne ⟨fun h' => absurd h'.2 hab, fun h' => absurd h'.2 h⟩
        refine ⟨hab, by rw [hca]; simp, by rw [hca, hcb, hsh]⟩
    · exfalso
      exact hne ⟨fun h => absurd h.1 hP, fun h => absurd h.1 hP⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨(i, j), h⟩, Finset.mem_univ _, ki, kj, hi, hj, hs, hki, hkj, key⟩
  · refine ⟨⟨(j, i), h⟩, Finset.mem_univ _, kj, ki, hj, hi, sharesHidden_symm D hi hs, hkj, hki,
      Ne.symm key.1, ?_,
      key.2.2.symm⟩
    rw [← key.2.2]
    exact key.2.1

omit [∀ t, SampleableType (hs.Range t)] in
/-- A shared key cell of an honest pair that share a hidden term, with a value in the cache of a
state with `CacheInv`, gives `EchoPrior`. -/
theorem echoPrior_of_cached (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
    (seed : C.Term → Seed)
    (s : LogState hs C) (hinv : CacheInv prims s) {i j : C.Party} (keys : Seed × (C.Term → Seed) ×
        (C.Party → Seed))
    (hi : i ∉ D.1) (hj : j ∉ D.1) (hij : i ≠ j) (hsh : SharesHidden D i j)
    (hgood : PassOneGood prims D parts seed i (some keys))
    (hc : s.1.1 (prims.setupCell (sharedAddress i j keys.2.1)) ≠ none) : EchoPrior prims D parts
        seed s := by
  obtain ⟨-, T0, hT0, hk0⟩ := hsh
  obtain ⟨T, hT⟩ : ∃ T, (sharedTerms i j).find? (fun T' => ¬ KnownTo D.1 T') = some T :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨T0, hT0, by simpa using hk0⟩)
  have hmem := List.mem_of_find?_eq_some hT
  have hp := List.find?_some hT
  simp only [decide_eq_true_eq] at hp
  have hiT : i ∈ C.holders T := by
    simp only [sharedTerms, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2.1
  refine ⟨_, hinv _ hc, _, i, j, T, hi, hj, hij, hT, rfl, ?_⟩
  rw [list_map_getD_idxOf _ _ _ _ hmem]
  exact hgood keys rfl T hp hiT

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The bound for the pairs in the block of round 2. -/
theorem blockBound : BlockBound (E := E) prims := by
  intro D parts seed committed d sent s hinv
  rw [revealBlock_eq, compWorld_free_run prims D parts seed _
    (localBlock_noStream prims D parts committed d sent) s,
    prEvent_map]
  by_cases hEP : EchoPrior prims D parts seed s
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun r _ hr => hr.2 hEP) zero_le
  refine (prEvent_mono _ _ _ fun r hr => hr.1).trans ?_
  have hsplit := runEq_sequenceFin_split (commutes_compLocal prims D parts seed)
    (passOne prims D parts committed d sent) (passTwo prims) s.1.1
  unfold localBlock
  rw [hsplit.prEvent_eq]
  simp only [simulateQ_bind, StateT.run_bind]
  rw [prEvent_bind_wp]
  refine (wp_mono_of_support _ fun p hp => ?_).trans_eq (wp_const _ _)
  have hF1 : ∀ L, p.2 (prims.setupCell (.sharedKeys .seedGen L)) =
      s.1.1 (prims.setupCell (.sharedKeys .seedGen L)) := fun L =>
    compLocal_run_keep prims D parts seed (SharedCell prims) _
      (avoid_sequenceFin _ _ (passOne_avoid prims D parts committed d sent)) s.1.1 p hp _ ⟨L, rfl⟩
  have hF2 : ∀ j, PassOneGood prims D parts seed j (p.1 j) :=
    compLocal_sequenceFin_support prims D parts seed _ (fun j a _ => PassOneGood prims D parts seed
        j a)
      (fun _ _ _ _ _ h => h) (fun j c z hz => passOne_good prims D parts seed committed d sent j c
          z hz) s.1.1 p hp
  refine (prEvent_mono_of_support _ _ (fun z => ∃ q ∈ (Finset.univ : Finset C.Pair), PairEvent
      prims D p.1 q z.2)
    fun z hz hb => ?_).trans ?_
  · exact pairEvent_of_bad prims D p.1 z (compLocal_sequenceFin_support prims D parts seed _
      (fun j a c => PassTwoGood prims j (p.1 j) a c)
      (fun j a c c' h => passTwoGood_mono prims j (p.1 j) a c c' h)
      (fun j c z hz => passTwo_good prims D parts seed j (p.1 j) c z hz) p.2 z hz) hb
  refine (prEvent_exists_finset_le_card_mul (ε := (Fintype.card Seed : ℝ≥0∞)⁻¹) _ _ _
    fun q _ => ?_).trans (le_of_eq ?_)
  · by_cases hst : ∃ ki kj, q.1.1 ∉ D.1 ∧ q.1.2 ∉ D.1 ∧ SharesHidden D q.1.1 q.1.2 ∧ p.1 q.1.1 =
      some ki ∧
        p.1 q.1.2 = some kj
    · obtain ⟨ki, kj, hi, hj, hs, hki, hkj⟩ := hst
      by_cases hab : sharedAddress q.1.1 q.1.2 ki.2.1 = sharedAddress q.1.2 q.1.1 kj.2.1
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz => ?_) zero_le
        obtain ⟨ki', kj', -, -, -, hki', hkj', hne, -⟩ := hz
        rw [hki] at hki'
        rw [hkj] at hkj'
        cases hki'
        cases hkj'
        exact hne hab
      have ha : p.2 (prims.setupCell (sharedAddress q.1.1 q.1.2 ki.2.1)) = none := by
        rw [sharedAddress, hF1]
        by_contra hc
        exact hEP (echoPrior_of_cached prims D parts seed s hinv ki hi hj (ne_of_lt q.2) hs
          (hki ▸ hF2 q.1.1) hc)
      refine (prEvent_mono _ _ _ fun z hz => ?_).trans (prEvent_collide_le prims D parts seed _ _ _
          hab p.2 ha)
      obtain ⟨ki', kj', -, -, -, hki', hkj', -, h1, h2⟩ := hz
      rw [hki] at hki'
      rw [hkj] at hkj'
      cases hki'
      cases hkj'
      exact ⟨h1, h2⟩
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz => ?_) zero_le
      obtain ⟨ki, kj, hi, hj, hs, hki, hkj, -⟩ := hz
      exact hst ⟨ki, kj, hi, hj, hs, hki, hkj⟩
  · have hcard : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 256 := by
      rw [card_seed]
      norm_num
    rw [Finset.card_univ, card_pair, hcard, div_eq_mul_inv]

end Assembly

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
