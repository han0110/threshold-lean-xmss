import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Clash
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Mismatch
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Claim
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Claim
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Claim
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.BadBound
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.RestCount
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.SeedGen
import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Monitor.UsedHit
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCosts
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomEnds
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomFields
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Eager
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndCells
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndProvenance
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndWorld
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Param
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopLaws

/-!
# `dkgSecurityPreservation` from the hops with the shared bad event

`dkgSecurityPreservation_of_leaves` applies `dkgSecurityPreservation_of_shared` to the proved hops.

Its premise is the hop `SharedStep`, as a proposition.

At `privacyHitError` and `privacyStepError`, the error `sharedError` is `dkgError` by definition.
-/

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives) (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The hop `SharedHit` at the error `privacyHitError`. -/
theorem sharedHit : SharedHit prims K circuits settings runLimit (privacyHitError settings runLimit C) := by
  intro D A q bounded
  exact (sharedHit_of_parts prims K circuits settings runLimit (hitSeed prims K circuits settings runLimit)
    (hitSalt prims K circuits settings runLimit) (hitClash prims K circuits settings runLimit)
    (hitMismatch prims K circuits settings runLimit) D A q bounded).trans (hitError_eq settings runLimit C q).le

/-- `dkgSecurityPreservation` from the hop `SharedStep`, as a proposition.

The error `dkgError` is `sharedError` at `privacyHitError` and `privacyStepError` by definition. -/
theorem dkgSecurityPreservation_of_leaves
    (step : SharedStep prims K circuits settings runLimit (privacyStepError settings runLimit C)) :
    CircuitsCompute circuits prims.Th →
      ThresholdLeanXmss.DkgSecurityPreservation prims K circuits settings runLimit (dkgReduction K circuits settings runLimit) :=
  dkgSecurityPreservation_of_shared prims K circuits settings runLimit (privacyHitError settings runLimit C)
    (privacyStepError settings runLimit C)
    (monitorErase prims K circuits settings runLimit)
    (UsedHit.usedHitHop_of_reductions K circuits settings runLimit prims
      (UsedHit.topSlotPartCosts K circuits settings runLimit prims)
      (UsedHit.topLawReal K circuits settings runLimit prims) (UsedHit.topLawFresh K circuits settings runLimit prims)
      (UsedHit.bottomSlotPartCosts K circuits settings runLimit prims)
      (UsedHit.bottomLawReal K circuits settings runLimit prims)
      (UsedHit.bottomLawFresh K circuits settings runLimit prims)
      (UsedHit.endPointsAgree K circuits settings runLimit prims)
      (UsedHit.hybridEnd_of_statements prims K circuits settings runLimit
        (eagerDraw K circuits settings runLimit prims)
        (keyProvenance prims K circuits settings runLimit) (keyParametric K circuits settings runLimit)
        (cellsCount prims K circuits settings runLimit)))
    (sharedStart prims K circuits settings runLimit) (sharedBadBound prims K circuits settings runLimit)
    (sharedRefDealer prims K circuits settings runLimit) (sharedSeedBound K circuits settings runLimit prims)
    (sharedSeedReal K circuits settings runLimit prims) (sharedSeedIdeal K circuits settings runLimit prims)
    (sharedSearch prims K circuits settings runLimit)
    (sharedHit prims K circuits settings runLimit) step
    (sharedEnd prims K circuits settings runLimit)
    (tableHop prims K circuits settings runLimit) fun _ _ => le_refl _

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmssSecurity

/-- The DKG preserves the security of the signing, from the open hop `SharedStep`.

It compares the real DKG with the earlier dealer, for a static coalition and the fixed `Th`.

The real DKG gives an adversary no more than the dealer gives the named forger `dkgReduction`.

This holds up to `dkgError` and the PRF advantage.

The cost of `dkgReduction` is at most `q + dkgOverhead` (Gurkan and others, Definition 8). -/
theorem dkgSecurityPreservation {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra Bit E] (prims : Primitives) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)
    (step : DkgSecurityProof.SharedStep prims K circuits settings runLimit (privacyStepError settings runLimit C)) :
    CircuitsCompute circuits prims.Th →
      DkgSecurityPreservation prims K circuits settings runLimit (dkgReduction K circuits settings runLimit) :=
  DkgSecurityProof.dkgSecurityPreservation_of_leaves prims K circuits settings runLimit step

end ThresholdLeanXmssSecurity
