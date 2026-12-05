module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteBack

/-!
# Inner products after a fold

Gruen's slice fold and the halving step of Goyal and Song preserve a correct inner product claim.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset Polynomial

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E]

/-- A halving step of `check` with no errors keeps the claim `D = ∑ A k B k + ∑ A' k B' k` for the
low halves `A`, `B` and the high halves `A'`, `B'` (Goyal and Song, Protocol 14). -/
theorem sum_range_halving_fold [CharP E 2] (A B A' B' : ℕ → E) (n : ℕ) (ρ : E) :
    ∑ k ∈ range n, (A k + ρ * (A k + A' k)) * (B k + ρ * (B k + B' k)) =
      ∑ k ∈ range n, A k * B k +
        (∑ k ∈ range n, A k * B k + ∑ k ∈ range n, A' k * B' k +
          ∑ k ∈ range n, (A k + A' k) * (B k + B' k)) * ρ +
        (∑ k ∈ range n, (A k + A' k) * (B k + B' k)) * ρ ^ 2 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (-(A' k * B' k * ρ)) * two

/-- A slice step of `check` with no errors keeps the claim `D = t(0) + c t(1)` (Gruen, Section 3). -/
theorem sum_range_slice_fold [CharP E 2] (rest xs ys : ℕ → E) (n : ℕ) (ρ c D : E) (hc : c ≠ 0)
    (hD : D = ∑ k ∈ range n, rest k * xs k * ys k +
      c * ∑ k ∈ range n, rest k * xs (k + n) * ys (k + n)) :
    (1 + ρ) * ∑ k ∈ range n, rest k * xs k * ys k +
        ρ * ((D + ∑ k ∈ range n, rest k * xs k * ys k) / c) +
        ρ * (1 + ρ) * ∑ k ∈ range n, rest k * (xs k + xs (k + n)) * (ys k + ys (k + n)) =
      ∑ k ∈ range n, rest k * (xs k + ρ * (xs k + xs (k + n))) *
        (ys k + ρ * (ys k + ys (k + n))) := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have ht1 : (D + ∑ k ∈ range n, rest k * xs k * ys k) / c =
      ∑ k ∈ range n, rest k * xs (k + n) * ys (k + n) := by
    rw [div_eq_iff hc, hD]
    linear_combination (∑ k ∈ range n, rest k * xs k * ys k) * two
  rw [ht1]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (ρ * rest k * xs (k + n) * ys (k + n)) * two

omit [Field E] in
/-- A halving step keeps the low half and pads the high half, so the length shrinks at most by
half. -/
private theorem halvedLength_le (length : ℕ) :
    halvedLength length ≤ length ∧ length ≤ 2 * halvedLength length := by
  unfold halvedLength; split_ifs <;> omega

/-- The inner product of a vector of `length` elements is the inner product of its low halves plus
that of its high halves, which read the padding as zeros. -/
theorem sum_range_padded (A B : ℕ → E) (length : ℕ) :
    let half := halvedLength length
    let hi := fun (v : ℕ → E) k => if k + half < length then v (k + half) else 0
    ∑ k ∈ range length, A k * B k =
      ∑ k ∈ range half, A k * B k + ∑ k ∈ range half, hi A k * hi B k := by
  intro half hi
  obtain ⟨h1, h2⟩ := halvedLength_le length
  have hsplit := Finset.sum_range_add (fun k => A k * B k) half (length - half)
  rw [show half + (length - half) = length by omega] at hsplit
  rw [hsplit]
  congr 1
  have hfilter : (range half).filter (fun k => k + half < length) = range (length - half) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hi]
  split_ifs <;> simp [add_comm half k]

private theorem coinProduct_succ_low (τ : List E) (w a : ℕ) (ha : a < 2 ^ w) :
    coinProduct τ 0 (w + 1) a = coinProduct τ 0 w a := by
  unfold coinProduct
  rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow ha]
  simp

private theorem coinProduct_succ_high (τ : List E) (w a : ℕ) (ha : a < 2 ^ w) :
    coinProduct τ 0 (w + 1) (2 ^ w + a) = coinProduct τ 0 w a * τ.getD w 0 := by
  unfold coinProduct
  rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]
  simp only [Bool.not_false, ite_true, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hb)]

/-- The claim of a slice step splits at the top bit of the slice. -/
theorem slice_sum_split (τ : List E) (width w : ℕ) (hw : 0 < width) (X Y : ℕ → E) :
    ∑ k ∈ range (width * 2 ^ (w + 1)), coinProduct τ 0 (w + 1) (k / width) * X k * Y k =
      ∑ k ∈ range (width * 2 ^ w), coinProduct τ 0 w (k / width) * X k * Y k +
        τ.getD w 0 * ∑ k ∈ range (width * 2 ^ w),
          coinProduct τ 0 w (k / width) * X (k + width * 2 ^ w) * Y (k + width * 2 ^ w) := by
  rw [show width * 2 ^ (w + 1) = width * 2 ^ w + width * 2 ^ w by ring, Finset.sum_range_add]
  have hlt : ∀ k ∈ range (width * 2 ^ w), k / width < 2 ^ w := fun k hk =>
    (Nat.div_lt_iff_lt_mul hw).2 (by rw [mul_comm]; exact Finset.mem_range.1 hk)
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [coinProduct_succ_low τ w _ (hlt k hk)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.mul_add_div hw, coinProduct_succ_high τ w _ (hlt k hk), add_comm k]
    ring

section Shares

variable [Algebra Bit E] (K : Constants C E)

variable {K} in
/-- Adding Shamir shares gives shares of the sum. -/
theorem IsShamir.add {f g : C.Party → E} {a b : E} (hf : IsShamir K f a) (hg : IsShamir K g b) :
    IsShamir K (fun i => f i + g i) (a + b) :=
  (hf.lin hg 1 1).congr (fun i => by ring) (by ring)

variable {K} in
/-- Left multiplication by a scalar scales the shared value. -/
theorem IsShamir.mul_left {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => c * f i) (c * a) :=
  (hf.lin (IsShamir.const K 0) c 0).congr (fun i => by ring) (by ring)

variable {K} in
/-- Right multiplication by a scalar scales the shared value. -/
theorem IsShamir.mul_right {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => f i * c) (a * c) :=
  (hf.mul_left c).congr (fun i => by ring) (by ring)

variable {K} in
/-- Dividing each Shamir share by a scalar divides the shared value by that scalar. -/
theorem IsShamir.div {f : C.Party → E} {a : E} (hf : IsShamir K f a) (c : E) :
    IsShamir K (fun i => f i / c) (a / c) :=
  (hf.mul_left c⁻¹).congr (fun i => by ring) (by ring)

/-- The `MulSh` shares of two Shamir sharings sum to the product of their values. -/
private theorem sum_lagrangeAll_shamir [CharP E 2] {f g : C.Party → E} {a b : E} (hf : IsShamir K f a)
    (hg : IsShamir K g b) : ∑ i, lagrangeAll K i * (f i * g i) = a * b := by
  obtain ⟨P, hP, hP0, hPi⟩ := hf
  obtain ⟨Q, hQ, hQ0, hQi⟩ := hg
  have hdeg : (P * Q).natDegree ≤ C.n - 1 :=
    natDegree_mul_le.trans (by simp only [Committee.n]; omega)
  have := sum_lagrangeAll_mul_eval K (P * Q) hdeg
  simp only [eval_mul] at this
  rw [← hP0, ← hQ0, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [hPi, hQi]

private theorem sum_lagrangeAll_shamir_sum [CharP E 2] {f g : C.Party → ℕ → E} {a b : ℕ → E}
    (hf : ∀ k, IsShamir K (fun i => f i k) (a k)) (hg : ∀ k, IsShamir K (fun i => g i k) (b k))
    (n : ℕ) :
    ∑ i, lagrangeAll K i * ∑ k ∈ range n, f i k * g i k = ∑ k ∈ range n, a k * b k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => sum_lagrangeAll_shamir K (hf k) (hg k)

/-- The `MulSh` products of the operators sum to the inner product of the shared vectors. -/
theorem sum_productShare_shamir [CharP E 2] (ctx : C.Party → Context C)
    (self : ∀ i, (ctx i).self = i) (xv yv : C.Party → ℕ → E) (X Y : ℕ → E) (n : ℕ)
    (hx : ∀ k, IsShamir K (fun i => xv i k) (X k)) (hy : ∀ k, IsShamir K (fun i => yv i k) (Y k)) :
    ∑ i, productShare K (ctx i) (.shamir (xv i) (yv i) n) = ∑ k ∈ range n, X k * Y k := by
  simp only [productShare, mulSh, self]
  exact sum_lagrangeAll_shamir_sum K hx hy n

/-- The `MulRep` products of the operators sum to the products of the shared vectors. -/
theorem sum_productShare_replicated (ctx : C.Party → Context C) (self : ∀ i, (ctx i).self = i)
    (xv yv : C.Party → Shares C E) (X Y : Shares C E) (n : ℕ)
    (hx : ∀ i T, i ∈ C.holders T → xv i T = X T) (hy : ∀ i T, i ∈ C.holders T → yv i T = Y T) :
    ∑ i, productShare K (ctx i) (.replicated (xv i) (yv i) n) =
      ∑ g ∈ range n, (∑ T, X T g) * ∑ T, Y T g := by
  simp only [productShare]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : ∀ i, mulRep K (ctx i) (xv i) (yv i) g = ∑ AB ∈ K.pairs i, X AB.1 g * Y AB.2 g := by
    intro i
    unfold mulRep
    rw [self i]
    refine Finset.sum_congr rfl fun AB hAB => ?_
    obtain ⟨h1, h2⟩ := K.pairs_held i AB hAB
    rw [hx i AB.1 h1, hy i AB.2 h2]
  simp_rw [h]
  rw [sum_sum_pairs K (fun AB => X AB.1 g * Y AB.2 g), Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.univ_product_univ]

end Shares

end ThresholdLeanXmss.Mpc
