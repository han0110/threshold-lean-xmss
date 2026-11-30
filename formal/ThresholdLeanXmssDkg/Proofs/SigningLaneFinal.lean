import ThresholdLeanXmssDkg.Proofs.SigningReleasedAlign
import ThresholdLeanXmssDkg.Proofs.SigningSignedSeparation
import ThresholdLeanXmssDkg.Proofs.SigningLaneInputLogged
import ThresholdLeanXmssDkg.Proofs.SigningLane2TraceLink

/-!
# Signing from the single capped lane

Actual released-selection alignment and signed-cache separation give the
released-partner link (`releasedLink`).
-/

open ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.SigningLaneFinal

variable {C : Committee} (prims : Primitives)

/-- The released-partner link for the actual signing game. -/
theorem releasedLink : SigningLinkPaidProof.ReleasedLink prims (C := C) :=
  SigningReleasedLinkProof.releasedLink_of_alignment_separation prims
    (SigningReleasedAlignProof.releasedSelectionAlignment prims)
    (SigningSignedSeparationProof.signedCacheSeparation prims)

end ThresholdLeanXmssSecurity.SigningLaneFinal
