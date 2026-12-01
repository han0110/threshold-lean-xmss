module

public import ThresholdLeanXmssDkg.Proofs.Trees.Batch
public import ThresholdLeanXmssDkg.Proofs.Bounds
public import ThresholdLeanXmssDkg.Proofs.Game

/-!
# The abort bound of the batches of a tree

The abort bound of the checks of the batches of a tree as the error terms of the claim, and the
rounds of the batches against the fuel of a tree.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Cost

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Fintype E] (circuits : Circuits)

/-- The terms of the checks of one batch, other than its coin keys. -/
def freshCost (E : Type) [Fintype E] (R : ℕ) : ℝ≥0∞ :=
  (sliceBits : ℝ≥0∞) / Fintype.card E + ((R + 1 : ℕ) : ℝ≥0∞) * (2 / Fintype.card E) ^ challengeTries

theorem two_mul_sum_range_add (c k : ℕ) : 2 * ∑ j ∈ range k, (c + j) ≤ (c + k) ^ 2 - c ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (c + k) ^ 2 ≤ (c + (k + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : c ^ 2 ≤ (c + k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (c + (k + 1)) ^ 2 = (c + k) ^ 2 + 2 * (c + k) + 1 := by ring
    omega

theorem chalErr_eq (c r : ℕ) : chalErr E c r = (∑ j ∈ range r, ((c + j : ℕ) : ℝ≥0∞)) / 2 ^ 256 +
    (r : ℝ≥0∞) * (2 / Fintype.card E) ^ challengeTries := by
  unfold chalErr
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem checkCost_le (c cnt R : ℕ) (hR : halvings cnt ≤ R) :
    checkCost E c cnt c ≤ (((c + checkKeys cnt) ^ 2 - c ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 + freshCost E
        R := by
  unfold checkCost checkKeys freshCost
  split_ifs with h0
  · simp
  · set k := halvings cnt
    rw [chalErr_eq]
    have hsum : ((c : ℝ≥0∞) / 2 ^ 256 + (∑ j ∈ range (k + 1), ((c + 1 + j : ℕ) : ℝ≥0∞)) / 2 ^ 256) =
        ((∑ j ∈ range (k + 2), (c + j) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
      rw [ENNReal.div_add_div_same, Finset.sum_range_succ' (fun j => c + j) (k + 1)]
      push_cast
      rw [add_comm]
      congr 1
      simp only [add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hle : ((∑ j ∈ range (k + 2), (c + j) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
        (((c + (k + 2)) ^ 2 - c ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 := by
      have e : ((∑ j ∈ range (k + 2), (c + j) : ℕ) : ℝ≥0∞) / 2 ^ 256 =
          ((2 * ∑ j ∈ range (k + 2), (c + j) : ℕ) : ℝ≥0∞) / 2 ^ 257 := by
        rw [show (2 : ℝ≥0∞) ^ 257 = 2 * 2 ^ 256 by rw [← pow_succ'], Nat.cast_mul, Nat.cast_ofNat,
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
      rw [e]
      gcongr
      exact two_mul_sum_range_add c (k + 2)
    have hf : ((k + 1 : ℕ) : ℝ≥0∞) ≤ ((R + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast
        (by omega : k + 1 ≤ R + 1)
    calc (c : ℝ≥0∞) / 2 ^ 256 + ↑sliceBits / ↑(Fintype.card E) +
          ((∑ j ∈ range (k + 1), ((c + 1 + j : ℕ) : ℝ≥0∞)) / 2 ^ 256 + ((k + 1 : ℕ) : ℝ≥0∞) *
              (2 / ↑(Fintype.card E)) ^ challengeTries)
        = ((c : ℝ≥0∞) / 2 ^ 256 + (∑ j ∈ range (k + 1), ((c + 1 + j : ℕ) : ℝ≥0∞)) / 2 ^ 256) +
            (↑sliceBits / ↑(Fintype.card E) + ((k + 1 : ℕ) : ℝ≥0∞) *
                (2 / ↑(Fintype.card E)) ^ challengeTries) := by ring
      _ ≤ _ := by
        rw [hsum]
        gcongr

theorem chunksCost_le (parameter : PublicParam) (R : ℕ) : ∀ (js : List (List Job)) (c : ℕ),
    (∀ jobs ∈ js, halvings (batchCount circuits parameter jobs) ≤ R) →
    chunksCost circuits E parameter c js ≤
      (((c + (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum) ^ 2 - c ^ 2 :
          ℕ) : ℝ≥0∞) / 2 ^ 257 +
        js.length * freshCost E R
  | [], c, _ => by simp [chunksCost]
  | jobs :: js, c, hR => by
    rw [chunksCost]
    have h1 := checkCost_le (E := E) c (batchCount circuits parameter jobs) R (hR jobs
        (List.mem_cons_self ..))
    have h2 := chunksCost_le parameter R js (c + checkKeys (batchCount circuits parameter jobs))
      fun j hj => hR j (List.mem_cons_of_mem _ hj)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    set k := checkKeys (batchCount circuits parameter jobs)
    set K := (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum
    have hsq : (c + k) ^ 2 - c ^ 2 + ((c + k + K) ^ 2 - (c + k) ^ 2) = (c +
        (k + K)) ^ 2 - c ^ 2 := by
      have h₁ : c ^ 2 ≤ (c + k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h₂ : (c + k) ^ 2 ≤ (c + k + K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [show c + (k + K) = c + k + K by ring]
      omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [← hsq, Nat.cast_add, ← ENNReal.div_add_div_same]
    push_cast
    ring

end Cost

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
noncomputable section
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Finset.univ
variable (circuits : Circuits) (settings : Settings)

theorem measure_le_maxBatch (measure : List Circuit → ℕ) (parameter : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) (enc : Vector (Fin CHAIN_LENGTH) V) (jobs : List Job)
    (hj : jobs ∈ chunks settings.batchSize topJobs ∨ jobs ∈ chunks settings.batchSize
        (bottomJobs b) ∨
      jobs ∈ chunks settings.batchSize (signJobs b enc)) :
    measure (runCircuits circuits parameter jobs) ≤ maxBatch circuits settings measure := by
  unfold maxBatch
  refine Finset.le_sup_of_le (b := (parameter, b, enc)) (s := Finset.univ)
    (f := fun x : PublicParam × Fin (2 ^ LAYER_HEIGHT) × Vector (Fin CHAIN_LENGTH) V =>
      (([topJobs, bottomJobs x.2.1, signJobs x.2.1 x.2.2].flatMap (chunks settings.batchSize)).map
        fun js => measure (runCircuits circuits x.1 js)).foldl max 0) ?_ ?_
  · apply Finset.mem_univ
  apply (le_foldl_max _ 0).2
  apply List.mem_map.mpr
  refine ⟨jobs, ?_, rfl⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] using hj

theorem length_chunks {α : Type} (size : ℕ) (js : List α) :
    (chunks size js).length = (js.length + size - 1) / size := by
  simp only [chunks, List.length_map, List.length_range]

theorem length_bottomJobs (b : Fin (2 ^ LAYER_HEIGHT)) :
    (bottomJobs b).length = (bottomJobs (0 : Fin (2 ^ LAYER_HEIGHT))).length := by
  simp [bottomJobs, List.length_flatMap]

theorem length_signJobs (b b' : Fin (2 ^ LAYER_HEIGHT)) (enc enc' : Vector (Fin CHAIN_LENGTH) V) :
    (signJobs b enc).length = (signJobs b' enc').length := by
  simp only [signJobs, List.length_map]

theorem length_chunks_signJobs (b b' : Fin (2 ^ LAYER_HEIGHT)) (enc enc' : Vector (Fin CHAIN_LENGTH) V) :
    (chunks settings.batchSize (signJobs b enc)).length =
      (chunks settings.batchSize (signJobs b' enc')).length := by
  rw [length_chunks, length_chunks, length_signJobs b b' enc enc']

theorem treeBatches_le_ceremonyBatches (tree : Tree) : treeBatches settings tree ≤ ceremonyBatches
    settings := by
  cases tree with
  | top => exact le_max_left _ _
  | bottom b =>
    simp only [treeBatches, ceremonyBatches]
    rw [length_chunks_signJobs settings b 0 _ (Vector.replicate V (digit 0))]
    simp only [length_chunks, length_bottomJobs]
    exact le_max_right _ _

theorem sum_map_le_length_mul {α : Type} (f : α → ℕ) (l : List α) (R : ℕ) (h : ∀ x ∈ l, f x ≤ R) :
    (l.map f).sum ≤ l.length * R := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem batchRounds_le_runRounds (mode : ReshareMode) (parameter : PublicParam) (jobs : List Job) :
    batchRounds circuits mode parameter jobs ≤ runRounds mode
        (runCircuits circuits parameter jobs) := by
  unfold batchRounds batchCount checkLabels runRounds runCircuits
  split_ifs <;> omega

theorem chunks_rounds_le (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT)) (enc : Vector (Fin CHAIN_LENGTH) V)
    (js : List (List Job))
    (hj : ∀ jobs ∈ js, jobs ∈ chunks settings.batchSize topJobs ∨ jobs ∈ chunks settings.batchSize
        (bottomJobs b) ∨
      jobs ∈ chunks settings.batchSize (signJobs b enc)) :
    (js.map (batchRounds circuits settings.mode parameter)).sum ≤
      js.length * maxBatch circuits settings (runRounds settings.mode) :=
  sum_map_le_length_mul _ _ _ fun jobs hmem =>
    (batchRounds_le_runRounds circuits settings.mode parameter jobs).trans
      (measure_le_maxBatch circuits settings _ parameter b enc jobs (hj jobs hmem))

variable {E : Type} [Fintype E]

def chunksBudget (E : Type) [Fintype E] (R B c : ℕ) : ℝ≥0∞ :=
  (((c + B * (R + 2)) ^ 2 - c ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 + B * freshCost E R

theorem checkKeys_le (cnt R : ℕ) (h : halvings cnt ≤ R) : checkKeys cnt ≤ R + 2 := by
  unfold checkKeys
  split_ifs <;> omega

theorem chunks_keys_le (parameter : PublicParam) (R : ℕ) (js : List (List Job))
    (h : ∀ jobs ∈ js, halvings (batchCount circuits parameter jobs) ≤ R) :
    (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum ≤ js.length * (R + 2) :=
  sum_map_le_length_mul _ _ _ fun jobs hj => checkKeys_le _ _ (h jobs hj)

theorem chunksCost_le_budget (parameter : PublicParam) (R B c : ℕ) (js : List (List Job))
    (hB : js.length ≤ B) (h : ∀ jobs ∈ js, halvings (batchCount circuits parameter jobs) ≤ R) :
    chunksCost circuits E parameter c js ≤ chunksBudget E R B c := by
  refine (chunksCost_le circuits parameter R js c h).trans ?_
  unfold chunksBudget
  have hkeys := (chunks_keys_le circuits parameter R js h).trans (Nat.mul_le_mul_right (R + 2) hB)
  gcongr

theorem chunksCost_prefix_budget (parameter : PublicParam) (R B : ℕ) (js : List (List Job))
    (h : ∀ jobs ∈ js, halvings (batchCount circuits parameter jobs) ≤ R) :
    chunksCost circuits E parameter 0 js +
      chunksBudget E R B ((js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum) ≤
        chunksBudget E R (js.length + B) 0 := by
  refine (add_le_add (chunksCost_le (E := E) circuits parameter R js 0 h) le_rfl).trans ?_
  set c := (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum
  have hsq : c ^ 2 ≤ (c + B * (R + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have heq : c ^ 2 + ((c + B * (R + 2)) ^ 2 - c ^ 2) = (c + B * (R + 2)) ^ 2 := by omega
  unfold chunksBudget
  simp only [zero_add, zero_pow (by omega : 2 ≠ 0), Nat.sub_zero]
  calc
    (c ^ 2 : ℕ) / (2 : ℝ≥0∞) ^ 257 + js.length * freshCost E R +
        (((c + B * (R + 2)) ^ 2 - c ^ 2 : ℕ) / (2 : ℝ≥0∞) ^ 257 + B * freshCost E R)
      = ((c + B * (R + 2)) ^ 2 : ℕ) / (2 : ℝ≥0∞) ^ 257 + (js.length + B) * freshCost E R := by
        calc _ = ((↑(c ^ 2) + (↑((c + B * (R + 2)) ^ 2 - c ^ 2 : ℕ) : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 257) +
            (↑js.length + ↑B) * freshCost E R := by rw [← ENNReal.div_add_div_same]; ring
          _ = _ := by rw [← Nat.cast_add, heq]
    _ ≤ _ := by
      have hc := chunks_keys_le circuits parameter R js h
      have hc' : c + B * (R + 2) ≤ (js.length + B) * (R + 2) := by
        dsimp only [c]; rw [Nat.add_mul]; omega
      gcongr
      simp only [Nat.cast_add, le_refl]

theorem freshCost_ne_top [Nonempty E] (R : ℕ) : freshCost E R ≠ ⊤ := by
  have hc : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (2 : ℝ≥0∞) / Fintype.card E ≠ ⊤ := ENNReal.div_ne_top (by simp) hc
  unfold freshCost
  finiteness

theorem chunksBudget_ne_top [Nonempty E] (R B c : ℕ) : chunksBudget E R B c ≠ ⊤ := by
  unfold chunksBudget
  have := freshCost_ne_top (E := E) R
  finiteness

theorem freshCost_toReal [Nonempty E] (R : ℕ) :
    (freshCost E R).toReal = (sliceBits : ℝ) / Fintype.card E + (R + 1 : ℕ) *
        (2 / Fintype.card E : ℝ) ^ challengeTries := by
  have hc : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (2 : ℝ≥0∞) / Fintype.card E ≠ ⊤ := ENNReal.div_ne_top (by simp) hc
  unfold freshCost
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_mul]

theorem chunksBudget_toReal [Nonempty E] (tree : Tree) :
    (chunksBudget E (maxBatch circuits settings fun js => halvings (tupleCount js))
      (treeBatches settings tree) 0).toReal = treeAbortError (E := E) circuits settings tree := by
  have hf := freshCost_ne_top (E := E) (maxBatch circuits settings fun js => halvings
      (tupleCount js))
  unfold chunksBudget treeAbortError coinFailure coinKeyCollision
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_mul, zero_add, zero_pow
        (by omega : 2 ≠ 0), Nat.sub_zero, freshCost_toReal]
  exact add_comm _ _
end ThresholdLeanXmssSecurity

