module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound
public import EthLib.Cryptography.Proofs.QueryAvoidance
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
public import VCVio.OracleComp.QueryTracking.SubSpec
public import EthLib.Cryptography.Proofs.ChargeBound

/-!
# Proofs: the matches of a commitment cost `q / 2^128`

A match is a cached commitment input of key `e` with another seed and the first half of the
commitment of `e`. Each such entry fires a match at most once. So `n` calls give at most
`n / 2^128`. The honest calls avoid these inputs, so only the own calls of the adversary count.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)

variable (publicParam : PublicParam) (seed : UInt32 → Digest)

/-- A commitment input of key `e` with another seed than `seed e`. -/
def IsOtherCommitment (input : HashInput) : Prop :=
  ∃ e s, s ≠ seed e ∧ input = commitmentInput publicParam e s

/-- A hash call at a commitment input with another seed. -/
def IsOtherCommitmentQuery : (unifSpec + XmssSecurity.HashSpec).Domain → Prop
  | .inl _ => False
  | .inr input => IsOtherCommitment publicParam seed input

open Classical in
instance : DecidablePred (IsOtherCommitment publicParam seed) := fun _ => inferInstance

open Classical in
instance : DecidablePred (IsOtherCommitmentQuery publicParam seed) := fun _ => inferInstance

/-- A cached commitment input with another seed whose first half is the first half at the
commitment input with the seed. -/
def CacheMatch (cache : XmssSecurity.HashSpec.QueryCache) : Prop :=
  ∃ e s o o', s ≠ seed e ∧ cache (commitmentInput publicParam e s) = some o ∧
    cache (commitmentInput publicParam e (seed e)) = some o' ∧
    halfOf 0 (ofOutputLanes o) = halfOf 0 (ofOutputLanes o')

/-- The cached commitment inputs with another seed whose key has no cached commitment yet. -/
def waiting (cache : XmssSecurity.HashSpec.QueryCache) : Set HashInput :=
  {input | ∃ e s, s ≠ seed e ∧ input = commitmentInput publicParam e s ∧
    (cache input).isSome ∧ cache (commitmentInput publicParam e (seed e)) = none}

variable {publicParam seed}

/-- The cache after a fresh answer, point by point. -/
theorem cacheQuery_apply (cache : XmssSecurity.HashSpec.QueryCache) (input x : HashInput)
    (u : HashOutput) :
    cache.cacheQuery input u x = if x = input then some u else cache x := by
  split_ifs with h
  · subst h
    exact QueryCache.cacheQuery_self _ _ _
  · exact QueryCache.cacheQuery_of_ne _ _ h

/-- A fresh answer outside the commitment inputs changes no match and no waiting entry. -/
theorem cacheMatch_cacheQuery_of_not_commitment (cache : XmssSecurity.HashSpec.QueryCache)
    (input : HashInput) (u : HashOutput)
    (hinput : ∀ e s, input ≠ commitmentInput publicParam e s) :
    (CacheMatch publicParam seed (cache.cacheQuery input u) ↔ CacheMatch publicParam seed cache) ∧
      waiting publicParam seed (cache.cacheQuery input u) = waiting publicParam seed cache := by
  have hne : ∀ e s, commitmentInput publicParam e s ≠ input := fun e s h => hinput e s h.symm
  constructor
  · simp only [CacheMatch, cacheQuery_apply, hne, ite_false]
  · ext x
    simp only [waiting, Set.mem_ofPred_eq, cacheQuery_apply, hne, ite_false]
    constructor
    · rintro ⟨e, s, hs, rfl, h, htrue⟩
      exact ⟨e, s, hs, rfl, by simpa [hne] using h, htrue⟩
    · rintro ⟨e, s, hs, rfl, h, htrue⟩
      exact ⟨e, s, hs, rfl, by simpa [hne] using h, htrue⟩

/-- A fresh answer at a commitment input with another seed can miss the cached commitment of its
key. Then it makes no match and adds no waiting entry. -/
theorem cacheMatch_cacheQuery_other_cached (cache : XmssSecurity.HashSpec.QueryCache) (e : UInt32)
    (s : Digest) (hs : s ≠ seed e) (o' u : HashOutput)
    (htrue : cache (commitmentInput publicParam e (seed e)) = some o')
    (hu : halfOf 0 (ofOutputLanes u) ≠ halfOf 0 (ofOutputLanes o'))
    (hcache : ¬ CacheMatch publicParam seed cache) :
    ¬ CacheMatch publicParam seed (cache.cacheQuery (commitmentInput publicParam e s) u) ∧
      waiting publicParam seed (cache.cacheQuery (commitmentInput publicParam e s) u) ⊆
        waiting publicParam seed cache := by
  have hne : ∀ e', commitmentInput publicParam e' (seed e') ≠ commitmentInput publicParam e s :=
    fun e' h => by
      obtain ⟨rfl, hseed⟩ := commitmentInput_inj h
      exact hs hseed.symm
  constructor
  · rintro ⟨e', s', o, o'', hs', h, h', hhalf⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e')] at h'
    rw [cacheQuery_apply] at h
    split_ifs at h with heq
    · obtain ⟨rfl, rfl⟩ := commitmentInput_inj heq
      cases h
      rw [htrue] at h'
      cases h'
      exact hu hhalf
    · exact hcache ⟨e', s', o, o'', hs', h, h', hhalf⟩
  · rintro x ⟨e', s', hs', rfl, h, h'⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e')] at h'
    refine ⟨e', s', hs', rfl, ?_, h'⟩
    rw [cacheQuery_apply] at h
    split_ifs at h with heq
    · obtain ⟨rfl, -⟩ := commitmentInput_inj heq
      rw [htrue] at h'
      cases h'
    · exact h

/-- A fresh answer at a commitment input with another seed, with no cached commitment of its key,
makes no match. It adds one waiting entry. -/
theorem cacheMatch_cacheQuery_other_fresh (cache : XmssSecurity.HashSpec.QueryCache) (e : UInt32)
    (s : Digest) (hs : s ≠ seed e) (u : HashOutput)
    (htrue : cache (commitmentInput publicParam e (seed e)) = none)
    (hcache : ¬ CacheMatch publicParam seed cache) :
    ¬ CacheMatch publicParam seed (cache.cacheQuery (commitmentInput publicParam e s) u) ∧
      waiting publicParam seed (cache.cacheQuery (commitmentInput publicParam e s) u) ⊆
        insert (commitmentInput publicParam e s) (waiting publicParam seed cache) := by
  have hne : ∀ e', commitmentInput publicParam e' (seed e') ≠ commitmentInput publicParam e s :=
    fun e' h => by
      obtain ⟨rfl, hseed⟩ := commitmentInput_inj h
      exact hs hseed.symm
  constructor
  · rintro ⟨e', s', o, o'', hs', h, h', hhalf⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e')] at h'
    rw [cacheQuery_apply] at h
    split_ifs at h with heq
    · obtain ⟨rfl, rfl⟩ := commitmentInput_inj heq
      rw [htrue] at h'
      cases h'
    · exact hcache ⟨e', s', o, o'', hs', h, h', hhalf⟩
  · rintro x ⟨e', s', hs', rfl, h, h'⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e')] at h'
    by_cases heq : commitmentInput publicParam e' s' = commitmentInput publicParam e s
    · exact Or.inl heq
    · rw [QueryCache.cacheQuery_of_ne _ _ heq] at h
      exact Or.inr ⟨e', s', hs', rfl, h, h'⟩

/-- The waiting entries of key `e`. -/
def waitingAt (cache : XmssSecurity.HashSpec.QueryCache) (e : UInt32) : Set HashInput :=
  {x ∈ waiting publicParam seed cache | ∃ s, x = commitmentInput publicParam e s}

/-- A fresh commitment of key `e` makes a match only on a waiting entry of `e` with its first half.
Otherwise it removes the waiting entries of `e`. -/
theorem cacheMatch_cacheQuery_true (cache : XmssSecurity.HashSpec.QueryCache) (e : UInt32)
    (u : HashOutput) (hfresh : cache (commitmentInput publicParam e (seed e)) = none)
    (hcache : ¬ CacheMatch publicParam seed cache)
    (hu : ¬ ∃ x ∈ waitingAt (publicParam := publicParam) (seed := seed) cache e,
      halfOf 0 (ofOutputLanes ((cache x).getD 0)) = halfOf 0 (ofOutputLanes u)) :
    ¬ CacheMatch publicParam seed (cache.cacheQuery (commitmentInput publicParam e (seed e)) u) ∧
      waiting publicParam seed (cache.cacheQuery (commitmentInput publicParam e (seed e)) u) ⊆
        waiting publicParam seed cache \ waitingAt (publicParam := publicParam) (seed := seed)
          cache e := by
  have hne : ∀ e' s', s' ≠ seed e' →
      commitmentInput publicParam e' s' ≠ commitmentInput publicParam e (seed e) := fun e'
          s' hs' h => by
    obtain ⟨rfl, h⟩ := commitmentInput_inj h
    exact hs' h
  constructor
  · rintro ⟨e', s', o, o'', hs', h, h', hhalf⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e' s' hs')] at h
    rw [cacheQuery_apply] at h'
    split_ifs at h' with heq
    · obtain ⟨rfl, -⟩ := commitmentInput_inj heq
      cases h'
      refine hu ⟨commitmentInput publicParam e' s', ⟨⟨e', s', hs', rfl, by simp [h], hfresh⟩,
        s', rfl⟩, ?_⟩
      simpa [h] using hhalf
    · exact hcache ⟨e', s', o, o'', hs', h, h', hhalf⟩
  · rintro x ⟨e', s', hs', rfl, h, h'⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (hne e' s' hs')] at h
    rw [cacheQuery_apply] at h'
    split_ifs at h' with heq
    refine ⟨⟨e', s', hs', rfl, h, h'⟩, ?_⟩
    rintro ⟨-, s'', hx⟩
    obtain ⟨rfl, -⟩ := commitmentInput_inj hx
    exact heq rfl

/-- The first half of a fresh answer is a given digest with probability `2^-128`. -/
theorem prEvent_halfOf_eq_le (d : Digest) :
    Pr{let u ← $ᵗ HashOutput}[halfOf 0 (ofOutputLanes u) = d] ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  change Pr{let u ← $ᵗ HashOutput}[
    (⟨(ofOutputLanes u).w0, (ofOutputLanes u).w1⟩ : Hash.Keccak.Lanes2) = d] ≤ _
  simp only [HashSig.first_lanes_ofOutputLanes]
  rw [HashSig.prEvent_ofDigestLanes_truncateHash (fun d' => d' = d)]
  simp [ENNReal.inv_pow]

/-- The first half of a fresh answer hits a set of digests named by the points of `W` with
probability at most `|W| / 2^128`. -/
theorem prEvent_exists_halfOf_le (W : Set HashInput) (d : HashInput → Digest) :
    Pr{let u ← $ᵗ HashOutput}[∃ x ∈ W, d x = halfOf 0 (ofOutputLanes u)] ≤
      (W.encard : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  rcases W.finite_or_infinite with hW | hW
  · have hset : ∀ u : HashOutput, (∃ x ∈ W, d x = halfOf 0 (ofOutputLanes u)) ↔
        ∃ x ∈ hW.toFinset, halfOf 0 (ofOutputLanes u) = d x := fun u => by simp [eq_comm]
    simp only [hset]
    refine (prEvent_exists_finset_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => prEvent_halfOf_eq_le (d x)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Set.Finite.encard_eq_coe_toFinset_card]
    rfl
  · rw [hW.encard_eq]
    simp

/-- **A run ends with a match with probability at most its calls at commitment inputs with another
seed, and the waiting entries, over `2^128`.** -/
theorem prEvent_cacheMatch_le {α : Type} (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) α)
    (n : ℕ) (hn : IsQueryBoundP oa (IsOtherCommitmentQuery publicParam seed) n)
    (cache : XmssSecurity.HashSpec.QueryCache) (hcache : ¬ CacheMatch publicParam seed cache) :
    Pr{let z ← (simulateQ XmssSecurity.HashSpec.romImpl oa).run cache}[
        CacheMatch publicParam seed z.2] ≤
      ((n : ℝ≥0∞) + (waiting publicParam seed cache).encard) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  induction oa using OracleComp.inductionOn generalizing n cache with
  | pure x => simp [hcache]
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at hn
      obtain ⟨hpos, hk⟩ := hn
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases t with m | input
      · refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun z hz => ?_
        simp [unifFwdImpl] at hz
        obtain ⟨u, rfl⟩ := hz
        exact ih _ n (by simpa [IsOtherCommitmentQuery] using hk _) cache hcache
      · rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
        cases hx : cache input with
        | some o =>
            simp only [pure_bind]
            refine (ih o _ (hk o) cache hcache).trans ?_
            gcongr
            split_ifs <;> omega
        | none =>
            simp only [bind_assoc, pure_bind]
            by_cases hcom : ∃ e s, input = commitmentInput publicParam e s
            · obtain ⟨e, s, rfl⟩ := hcom
              by_cases hs : s = seed e
              · subst hs
                have hnot : ¬ IsOtherCommitmentQuery publicParam seed
                    (.inr (commitmentInput publicParam e (seed e))) := by
                  rintro ⟨e', s', hs', h⟩
                  obtain ⟨rfl, rfl⟩ := commitmentInput_inj h
                  exact hs' rfl
                have hk' : ∀ u, IsQueryBoundP (k u) (IsOtherCommitmentQuery publicParam seed) n :=
                  fun u => by simpa [hnot] using hk u
                refine (prEvent_bind_le_prEvent_add (m := ProbComp) _ _
                  (fun u => ∃ x ∈ waitingAt (publicParam := publicParam) (seed := seed) cache e,
                    halfOf 0 (ofOutputLanes ((cache x).getD 0)) = halfOf 0 (ofOutputLanes u)) _
                  (ε := ((n : ℝ≥0∞) + (waiting publicParam seed cache \
                    waitingAt (publicParam := publicParam) (seed := seed) cache e).encard) *
                      (2 : ℝ≥0∞)⁻¹ ^ 128)
                  fun u hu => ?_).trans ?_
                · obtain ⟨hmatch, hsub⟩ := cacheMatch_cacheQuery_true cache e u hx hcache hu
                  refine (ih u n (hk' u) _ hmatch).trans ?_
                  gcongr
                · refine (add_le_add (prEvent_exists_halfOf_le _ _) le_rfl).trans_eq ?_
                  have hsubset : waitingAt (publicParam := publicParam) (seed := seed) cache e ⊆
                      waiting publicParam seed cache := fun x hx => hx.1
                  rw [← Set.encard_sdiff_add_encard_of_subset hsubset]
                  push_cast
                  ring
              · have hp : IsOtherCommitmentQuery publicParam seed
                    (.inr (commitmentInput publicParam e s)) := ⟨e, s, hs, rfl⟩
                have hn : 0 < n := by simpa [hp] using hpos
                have hk' : ∀ u, IsQueryBoundP (k u) (IsOtherCommitmentQuery publicParam seed)
                    (n - 1) := fun u => by simpa [hp] using hk u
                have hcast : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = n := by
                  exact_mod_cast Nat.sub_add_cancel hn
                cases ht : cache (commitmentInput publicParam e (seed e)) with
                | none =>
                    refine prEvent_bind_le_of_forall_le (m := ProbComp) _ _ _ fun u => ?_
                    obtain ⟨hmatch, hsub⟩ :=
                      cacheMatch_cacheQuery_other_fresh cache e s hs u ht hcache
                    refine (ih u (n - 1) (hk' u) _ hmatch).trans ?_
                    have hle := (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)
                    refine mul_le_mul_left ?_ _
                    have hA : ((waiting publicParam seed
                        (cache.cacheQuery (commitmentInput publicParam e s) u)).encard : ℝ≥0∞) ≤
                        (waiting publicParam seed cache).encard + 1 := by
                      exact_mod_cast hle
                    calc _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) + ((waiting publicParam seed cache).encard + 1) :=
                          add_le_add le_rfl hA
                      _ = _ := by rw [add_comm _ (1 : ℝ≥0∞), ← add_assoc, hcast]
                | some o' =>
                    refine (prEvent_bind_le_prEvent_add (m := ProbComp) _ _
                      (fun u => halfOf 0 (ofOutputLanes u) = halfOf 0 (ofOutputLanes o')) _
                      (ε := (((n - 1 : ℕ) : ℝ≥0∞) + (waiting publicParam seed cache).encard) *
                        (2 : ℝ≥0∞)⁻¹ ^ 128)
                      fun u hu => ?_).trans ?_
                    · obtain ⟨hmatch, hsub⟩ :=
                        cacheMatch_cacheQuery_other_cached cache e s hs o' u ht hu hcache
                      refine (ih u (n - 1) (hk' u) _ hmatch).trans ?_
                      gcongr
                    · refine (add_le_add (prEvent_halfOf_eq_le _) le_rfl).trans_eq ?_
                      rw [← one_add_mul, ← add_assoc, add_comm (1 : ℝ≥0∞), hcast]
            · have hnot : ¬ IsOtherCommitmentQuery publicParam seed (.inr input) := by
                rintro ⟨e, s, -, h⟩
                exact hcom ⟨e, s, h⟩
              refine prEvent_bind_le_of_forall_le (m := ProbComp) _ _ _ fun u => ?_
              obtain ⟨hiff, heq⟩ := cacheMatch_cacheQuery_of_not_commitment cache input u
                (fun e s h => hcom ⟨e, s, h⟩)
              refine (ih u n (by simpa [hnot] using hk u) _ (hiff.not.2 hcache)).trans_eq ?_
              rw [heq]

/-! ## The honest calls avoid the commitment inputs with another seed -/

section Honest

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

open EthLib.Cryptography.Hash.Keccak (lanesBytes)

variable (p : HashInput → Prop) [DecidablePred p]
  (hp : ∀ publicParam address payload, ¬ p (lanesBytes (thInput publicParam address payload)))
include hp

theorem isQueryBoundP_H_thInput (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    IsQueryBoundP (Unforgeability.H (thInput publicParam address payload) :
      OracleComp XmssSecurity.HashSpec Lanes4) p 0 := by
  simp [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash, hp]

theorem isQueryBoundP_th (publicParam : PublicParam) (address : Address) (payload : Array UInt64) :
    IsQueryBoundP (th Unforgeability.H publicParam address payload :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_H_thInput p hp _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _

theorem isQueryBoundP_prf (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (key.prf Unforgeability.H publicParam address suffix :
      OracleComp XmssSecurity.HashSpec Lanes4) p 0 := by
  cases address <;> simp only [IdealKey.prf, isQueryBoundP_pure]
  exact isQueryBoundP_H_thInput p hp _ _ _

theorem isQueryBoundP_chainStarts (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainStarts publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    isQueryBoundP_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain Unforgeability.H publicParam layer e i start steps h value :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  chain_isQueryBoundP_zero _ (fun _ _ => isQueryBoundP_th p hp _ _ _) _ _ _ _

theorem isQueryBoundP_otsPublicLeaf (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (otsPublicLeaf Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec Digest) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key publicParam layer e) fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_th p hp _ _ _

theorem isQueryBoundP_build (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (level j : ℕ) :
    IsQueryBoundP (build Unforgeability.H publicParam (key.prf Unforgeability.H) layer level j :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  merkleBuild_isQueryBoundP_zero _ _ (fun _ => isQueryBoundP_otsPublicLeaf p hp key _ _ _)
    (fun _ _ _ => isQueryBoundP_th p hp _ _ _) ⟨level, j⟩

theorem isQueryBoundP_keyGenFrom (key : IdealKey) (s : Seed) :
    IsQueryBoundP (Internal.keyGenFrom Unforgeability.H (key.prf Unforgeability.H) s :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (isQueryBoundP_prf p hp _ _ _ _)
    fun _ => isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_build p hp key _ _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _

theorem isQueryBoundP_chainEnds (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainEnds Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key publicParam layer e) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => isQueryBoundP_chain p hp _ _ _ _ _ _ _ _

/-- **Key generation makes no call at a point of `p`, when no commitment input with a seed of the
key is one.** -/
theorem isQueryBoundP_keyGenFromIdeal (key : IdealKey)
    (hcommit : ∀ publicParam e, ¬ p (commitmentInput publicParam e (key.seed .bottom e))) :
    IsQueryBoundP (keyGenFromIdeal Unforgeability.H key :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_keyGenFrom p hp key _) fun keys =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      isQueryBoundP_chainEnds p hp key _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun e => ?_) fun _ =>
          isQueryBoundP_pure _ _ _
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  have h := hcommit keys.1.publicParam (UInt32.ofNat e.val)
  simpa [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash,
    commitmentInput] using h

theorem isQueryBoundP_findCodeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword Unforgeability.H publicParam layer e msg base c fuel :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e) msg ++ rho.toArray =
      thInput publicParam (.msg layer e) (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_H_thInput p hp _ _ _) fun _ =>
    isQueryBoundP_pure _ _ _

theorem isQueryBoundP_randomizerBase (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (randomizerBase publicParam (key.prf Unforgeability.H) layer e msg :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_otsSignTrials (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (Internal.otsSignTrials Unforgeability.H publicParam (key.prf Unforgeability.H)
      layer e msg (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.otsSignTrials
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_randomizerBase p hp key _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_findCodeword p hp _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp key _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem isQueryBoundP_fetchTreeWith (key : IdealKey) (sk : SecretKey) (b : ℕ) :
    IsQueryBoundP (Internal.fetchTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b
      (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) p 0 := by
  unfold Internal.fetchTreeWith
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    unfold Internal.cacheTreeWith Internal.signRootWith
    refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_build p hp key _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (isQueryBoundP_otsSignTrials p hp key _ _ _ _) fun r => ?_) fun _ =>
          isQueryBoundP_pure _ _ _
    rcases r with _ | ⟨rho, y⟩ <;> exact isQueryBoundP_pure _ _ _

theorem isQueryBoundP_search (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    IsQueryBoundP (search Unforgeability.H st leafIndex message :
      OracleComp XmssSecurity.HashSpec _) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_randomizerBase p hp _ _ _ _ _) fun _ =>
    isQueryBoundP_findCodeword p hp _ _ _ _ _ _ _

theorem isQueryBoundP_signFrom (st : StateA) (leafIndex : LeafIndex) (found : Option Found) :
    IsQueryBoundP (signFrom Unforgeability.H st leafIndex found :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  rcases found with _ | ⟨randomizer, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_chainStarts p hp _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_chain p hp _ _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (isQueryBoundP_fetchTreeWith p hp _ _ _) fun t => ?_
    rcases t with ⟨t, secretKey⟩
    dsimp only
    split <;> exact isQueryBoundP_pure _ _ _

/-- **The eager signer makes no call at a point of `p`.** -/
theorem isQueryBoundP_answerEager (st : StateE) (request : RequestA) :
    IsQueryBoundP (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _) p 0 := by
  cases request with
  | tree b =>
      refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
      refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_fetchTreeWith p hp _ _ _) fun t => ?_
      rcases t with ⟨t, secretKey⟩
      dsimp only
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
          isQueryBoundP_chainEnds p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_search p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split <;> exact isQueryBoundP_pure _ _ _
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ =>
          isQueryBoundP_bind_zero _ _ (isQueryBoundP_signFrom p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_search p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _

end Honest

end LeanXmssStaged
