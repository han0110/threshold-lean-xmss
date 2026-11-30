module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationRight
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.BindingTrace

/-!
# Proofs: the selection law of a new binding and the targets of the two lanes

A fresh base is a base input that the cache does not have at the new binding.
At a fresh base, the search selects a cached hit `y` with probability at most `W y / 2^128`.
The targets of the two lanes are stated on an instrumented prepared run.
The cached selection is charged only on a run with no guess of a seed.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld Partner.IsHit Partner.W Randomness
    Rom.AdaptiveFreshDigestCollisionWith SecretKey SigningCacheTrace chainLength digestBits
    keygenStructuralTargetInput numChains romImpl winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The selection law at a fresh base -/

/-- The cache does not have the base input of the binding of leaf index `e` to the message. -/
def FreshBase (c : QueryCache HashSpec) (key : IdealKey) (e : Xmss.LeafIndex)
    (message : Xmss.Message) : Prop :=
  c (baseInput key.publicParam .bottom e (key.seed .bottom e) message.toArray) = none

/-- The search of a new binding in the random oracle, from a cache. -/
noncomputable def searchRun (key : IdealKey) (e : Xmss.LeafIndex) (message : Xmss.Message)
    (c : QueryCache HashSpec) : ProbComp (Option Found × QueryCache HashSpec) :=
  (simulateQ HashSpec.romImpl
    (liftM (searchOfKey Xmss.Unforgeability.H key e message) : OracleComp OracleWorld _)).run c

/-- **The selection law of the actual binding step.**

At a fresh base, the selected randomizer has the law of the binding of the model.
The request and the cache are fixed before the draw. -/
def SearchLawAtFreshBase : Prop :=
  ∀ (key : IdealKey) (secretKey : SecretKey) (c : QueryCache HashSpec) (e : Xmss.LeafIndex)
    (message : Xmss.Message), secretKey.parameter = toDigest key.publicParam →
    FreshBase c key e message →
    (fun x => x.1.map fun f => toRandomness f.1) <$> searchRun key e message c =ᵈ
      (fun z => z.1.result.map (·.randomness)) <$>
        (simulateQ romImpl
          (bindLeaf secretKey (toLeafIndex e) (toMessage message))).run c

/-- **The search of a new binding selects a cached hit `y` with probability at most
`W y / 2^128`**, at a fresh base. -/
def SelectionAtFreshBase : Prop :=
  ∀ (key : IdealKey) (secretKey : SecretKey) (c : QueryCache HashSpec) (e : Xmss.LeafIndex)
    (message : Xmss.Message) (ρ : Randomness), secretKey.parameter = toDigest key.publicParam →
    FreshBase c key e message →
    Partner.IsHit c secretKey.parameter (toLeafIndex e) (toMessage message, ρ) →
    Pr{let x ← searchRun key e message c}[∃ f, x.1 = some f ∧ toRandomness f.1 = ρ] ≤
      Partner.W c secretKey.parameter (toLeafIndex e) (toMessage message, ρ) *
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹

/-- The selection law gives the bound of the selection, by `bindLeaf_select_le`. -/
theorem selectionAtFreshBase_of_law (hlaw : SearchLawAtFreshBase) : SelectionAtFreshBase := by
  intro key secretKey c e message ρ hparameter hfresh hhit
  refine le_trans (le_of_eq ?_)
    (bindLeaf_select_le secretKey (toLeafIndex e) (toMessage message) c ρ hhit)
  have h := (hlaw key secretKey c e message hparameter hfresh).prEvent_eq (· = some ρ)
  rw [prEvent_map, prEvent_map] at h
  refine (Eq.trans ?_ h).trans ?_
  · refine prEvent_congr_of_support _ _ _ fun x _ => ?_
    cases x.1 <;> simp
  · refine prEvent_congr_of_support _ _ _ fun z _ => ?_
    cases z.1.result <;> simp

/-! ## The targets of the lanes -/

/-- The result of an instrumented prepared run.

It has the outcome with the view, the ledger of the new bindings and the trace of the adversary.
The ledger is written during the run. A ledger that is chosen after the forgery gives no bound. -/
abbrev Instrumented := (Outcome × View) × SigningCacheTrace × List Event

/-- A binding of the ledger selected a randomizer whose digest was cached with another input. -/
def CachedSelection (x : Instrumented) : Prop :=
  ∃ t ∈ x.2.1, t.CachedSelectionCollision x.1.2.secretKey x.1.1.2

/-- An empty ledger has no cached selection. So the ledger must be the one of the run. -/
theorem not_cachedSelection_nil (z : Outcome × View) (trace : List Event) :
    ¬ CachedSelection (z, [], trace) := by
  simp [CachedSelection]

/-- The trace of the run has no guess of a seed. -/
def NoSeedGuess (x : Instrumented) : Prop :=
  ¬ SeedGuess x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2

/-- The final cache has a structural collision that is fresh after the model key generation. -/
def StructuralCollision (x : Instrumented) : Prop :=
  Rom.AdaptiveFreshDigestCollisionWith x.1.2.cache x.1.1.2
    (keygenStructuralTargetInput x.1.2.secretKey x.1.2.cache)

/-- **The target of the second lane**, `(q + 172) / 2^128`, on an instrumented run.

The cached selection is charged only with no guess of a seed. The seed lane has the guess. -/
def SecondLaneTarget
    (run : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA →
      ProbComp Instrumented) : Prop :=
  ∀ (q : ℕ) (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA),
    (∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) →
    q < 2 ^ 127 →
    Pr{let x ← run a}[x.1.1.1.2.2 = true ∧
        ((CachedSelection x ∧ NoSeedGuess x) ∨ StructuralCollision x)] ≤
      ((q + 172 : ℕ) : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞)

/-- The numerators of the three lanes give the numerator of the coarse target. -/
theorem lane_numerators (q : ℕ) :
    (q + 172 + forgeryProbeCount) + (q + 172) + (2 * q + seedLaneConstant) = 4 * q + 636 := by
  simp only [forgeryProbeCount, numChains, chainLength, winternitzBits, seedLaneConstant]
  omega

end LeanXmssStaged.CappedChain
