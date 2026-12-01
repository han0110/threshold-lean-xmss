module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search

/-!
# The four parts of the first hit

`HitOf` is the union of four events (`hitOf_iff`), and `HitPart` bounds one event in the game of
`SharedHit`. `sharedHit_of_parts` gives `SharedHit hitError` from the four statements, and
`hitError_eq` states that `hitError` is `privacyHitError`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C)

/-! ## The four events -/

/-- A counted call asks a PRF cell under the seed that an emulated operator holds for a term with
no corrupt holder. -/
def HitSeedOf (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  ∃ q ∈ r.2.2, ∃ (i : C.Party) (keys : Tsig.Keys C) (T : C.Term) (x : Tsig.Point), i ∉ D.1 ∧
    r.1.2.2.2.2 i = some keys ∧ i ∈ C.holders T ∧ ¬ KnownTo D.1 T ∧
      q = prims.prfCell (keys.seed T) x

/-- A counted call asks a digest cell under a salt of a term with no corrupt holder. The salts are
those of the hidden table at the end of the game. -/
def HitSaltOf (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  ∃ q ∈ r.2.2, ∃ (salt : List Bit) (history : Seed), salt ∈ hiddenSalts D r.2.1.2 ∧
    q = prims.setupCell (.digest salt history)

/-- An emulated seed of a term with no corrupt holder is a seed of the dealer. -/
def ClashOf (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  SeedClash D r.1.2.2.1 r.1.2.2.2.2

/-- An emulated operator holds a known key that is not the key of the dealer. -/
def MismatchOf (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  KeyMismatch D r.1.2.1 r.1.2.2.2.1 r.1.2.2.2.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A first hit is one of the four events. -/
theorem hitOf_iff (D : C.Coalition) (r : DealtOut C × LogState hs C) :
    HitOf prims D r ↔ HitSeedOf prims D r ∨ HitSaltOf prims D r ∨ ClashOf D r ∨ MismatchOf D r := by
  unfold HitOf FirstHit HitSeedOf HitSaltOf ClashOf MismatchOf SensitiveCell
  constructor
  · rintro (⟨q, hq, h | h⟩ | h | h)
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr (Or.inl ⟨q, hq, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩ | h | h)
    · exact Or.inl ⟨q, hq, Or.inl h⟩
    · exact Or.inl ⟨q, hq, Or.inr h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ## The mean over a shift -/

/-- A probability `p` that is at most the probability of `δ ∈ named` in one run for each `δ`,
with at most `N` named values at the end of each run, is at most `N` over the number of the
values. The bound is a mean over the run and over `δ`. -/
theorem prEvent_le_of_shiftMean {V Y : Type} [Fintype V] [SampleableType V] (p : ℝ≥0∞)
    (run : ProbComp Y) (named : Y → Finset V) (N : ℕ)
    (step : ∀ δ, p ≤ Pr{let y ← run}[δ ∈ named y])
    (count : ∀ y ∈ support run, (named y).card ≤ N) :
    p ≤ (N : ℝ≥0∞) / (Fintype.card V : ℝ≥0∞) := by
  have h₁ : p ≤ wp ($ᵗ V) (fun δ => wp run (fun y => if δ ∈ named y then 1 else 0)) := by
    calc p = wp ($ᵗ V) (fun _ => p) := (wp_const _ p).symm
      _ ≤ _ := wp_mono _ fun δ => (step δ).trans_eq (prEvent_eq_wp_indicator _ _)
  refine h₁.trans ?_
  rw [DkgSecurityProof.wp_swap]
  refine (wp_mono_of_support run fun y hy => ?_).trans_eq (wp_const run _)
  rw [← prEvent_eq_wp_indicator, SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  have hc : (Finset.univ.filter fun δ => δ ∈ named y).card ≤ N := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact count y hy
  exact_mod_cast hc

/-! ## The four statements -/

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The bound `bound q` of the event `event` in the game with the keys of the dealer and no
emulated run, the game of `SharedHit`. -/
def HitPart (event : C.Coalition → DealtOut C × LogState hs C → Prop) (bound : ℕ → ℝ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    dealtProb prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams (event D) ≤
      bound q

/-- The bound of `HitSeedOf`. The game has at most `n * termCount C` emulated seeds of hidden
terms. A counted call names the derive input of one of them or names the seed, so a call counts
two times. -/
def hitSeedError (C : Committee) (q : ℕ) : ℝ := ((2 * q * (C.n * termCount C) : ℕ) : ℝ) / 2 ^ 256

/-- The bound of `HitSaltOf`. Each call of a digest cell tests one value of a salt of a hidden
term, namely each of the `q` counted calls and each free call of another place. A pair of a salt
and a test has the probability `2^-256`. -/
def hitSaltError (C : Committee) (q : ℕ) : ℝ :=
  (((q + gameBatches settings runLimit * C.n * termCount C) *
    (gameBatches settings runLimit * C.n * termCount C) : ℕ) : ℝ) / 2 ^ 256

/-- The bound of `ClashOf`. An emulated seed of a hidden term at an operator meets one of the
`termCount C` seeds of the dealer as two independent values, or its derive cell has the input of a
programming query of one of the at most `termCount C` known terms. -/
def hitClashError (C : Committee) : ℝ := ((2 * (C.n * termCount C ^ 2) : ℕ) : ℝ) / 2 ^ 256

/-- The bound of `MismatchOf`, the bound of `SetupKnownMismatch` for the seed generation. -/
def hitMismatchError (C : Committee) (q : ℕ) : ℝ := seedGenHashError C q / 2

/-- The bound of a first hit from its four parts. -/
def hitError (C : Committee) (q : ℕ) : ℝ :=
  hitSeedError C q + hitSaltError settings runLimit C q + hitClashError C + hitMismatchError C q

/-- The statement that bounds `HitSeedOf`. -/
def HitSeed : Prop :=
  HitPart prims K circuits settings runLimit (HitSeedOf prims) (hitSeedError C)

/-- The statement that bounds `HitSaltOf`. -/
def HitSalt : Prop :=
  HitPart prims K circuits settings runLimit (HitSaltOf prims) (hitSaltError settings runLimit C)

/-- The statement that bounds `ClashOf`. -/
def HitClash : Prop := HitPart prims K circuits settings runLimit ClashOf fun _ => hitClashError C

/-- The statement that bounds `MismatchOf`. -/
def HitMismatch : Prop :=
  HitPart prims K circuits settings runLimit MismatchOf (hitMismatchError C)

omit [Fintype E] [DecidableEq E] in
/-- The four parts give the bound of a first hit. -/
theorem sharedHit_of_parts (seed : HitSeed prims K circuits settings runLimit)
    (salt : HitSalt prims K circuits settings runLimit)
    (clash : HitClash prims K circuits settings runLimit)
    (mismatch : HitMismatch prims K circuits settings runLimit) :
    SharedHit prims K circuits settings runLimit (hitError settings runLimit C) := by
  intro D A q bounded
  have h₁ := seed D A q bounded
  have h₂ := salt D A q bounded
  have h₃ := clash D A q bounded
  have h₄ := mismatch D A q bounded
  have c₁ := dealtProb_cover prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
    (HitOf prims D) (HitSeedOf prims D)
    (fun r => HitSaltOf prims D r ∨ ClashOf D r ∨ MismatchOf D r)
    fun r hr => (hitOf_iff prims D r).mp hr
  have c₂ := dealtProb_cover prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
    (fun r => HitSaltOf prims D r ∨ ClashOf D r ∨ MismatchOf D r) (HitSaltOf prims D)
    (fun r => ClashOf D r ∨ MismatchOf D r) fun _ hr => hr
  have c₃ := dealtProb_cover prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
    (fun r => ClashOf D r ∨ MismatchOf D r) (ClashOf D) (MismatchOf D) fun _ hr => hr
  unfold hitError
  linarith

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The bound of the four parts is `privacyHitError`. -/
theorem hitError_eq (C : Committee) (q : ℕ) :
    hitError settings runLimit C q = privacyHitError settings runLimit C q := by
  unfold hitError hitSeedError hitSaltError hitClashError hitMismatchError privacyHitError
  push_cast
  ring

end ThresholdLeanXmssSecurity.DkgSecurityProof
