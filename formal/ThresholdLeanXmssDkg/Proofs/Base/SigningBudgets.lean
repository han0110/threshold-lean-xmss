import ThresholdLeanXmssDkg.Proofs.Base.SecureComputation
import ThresholdLeanXmssDkg.Proofs.Dkg
import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# The budgets of the signing proofs

The budgets of the signing that the proofs use.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmss

attribute [local instance] Classical.propDecidable

variable {C : Committee} (prims : Primitives)

/-- The bound `q / 2^127` for `q` calls. Each call costs two units of `2^-128`. One unit
pays a call whose output hits an honest output at its tweak. The other pays a call that meets a
hidden honest input, namely a chain value below an opened position or `ρ_e` before round 1, or the
output of a digest that a later search selects. -/
def signingHashError (q : ℕ) : ℝ := q / 2 ^ 127

/-! ## The budget of every party -/

/-! ## The budget of the forger alone -/

/-- The queries that `adversaryCost` counts, as a predicate. -/
def SigningOwnCounted : (LocalSpec C + TsigSpec C).Domain → Prop
  | .inl (.inr _) => True
  | .inr (.round2 ..) => True
  | _ => False

/-- The forger makes at most `q` own calls of `H` and `PRG` and round-2 requests together, on every
path of its program and for every answer. A rejected round-2 request counts too. -/
def HasSigningOwnBound (A : TsigAdversary C) (q : ℕ) : Prop :=
  ∀ pk top, IsQueryBoundP (A pk top) SigningOwnCounted q

/-- The slack of the budget of the signing, in calls. -/
def signingSlack : ℕ := 2 ^ 15 + 384

end ThresholdLeanXmss
