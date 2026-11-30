module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Proof
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.Aligned

/-!
# Proofs: threshold leanXMSS is strongly unforgeable

An adversary that corrupts at most `t - 1` operators adaptively forges rarely.

Its probability of a forgery is at most `(q + slack) / 2^127` in the random-permutation model.

The source is PRAWNS, Definition 3.2, as `doc/sign.md`, Section 4.2, adapts it.
-/

@[expose] public section

namespace ThresholdLeanXmss

/-- Threshold leanXMSS with the trusted dealer is strongly unforgeable with adaptive corruption.

The adversary makes at most `q` calls of the permutation or of its inverse.

It makes at most `2^64` requests to the operators, and the committee has at most 32 operators. -/
theorem stronglyUnforgeable (C : Committee) : ThresholdLeanXmssStronglyUnforgeable C :=
  Reduction.stronglyUnforgeable_of_jointProgramAligned C
    LeanXmssStaged.CappedChain.jointProgramAligned

end ThresholdLeanXmss
