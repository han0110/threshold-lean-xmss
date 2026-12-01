module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Route
public import ThresholdLeanXmssDkg.Proofs.Correctness.Setup

/-!
# Two small facts of the cut of a bottom tree

`cutMonotone` proves `CutMonotone`: the rest of a bottom tree is a run in `streamWorld`, so the
hash cache only grows, and each collision of `GlobalEvent` stays.
`headFuel` proves `HeadFuel`: the first ceremony of a bottom tree is a part of the two ceremonies
that `bottomRounds_le` bounds by `treeFuel`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A global event stays in a larger hash cache. -/
theorem globalEvent_mono (prims : Primitives hs C) {w w' : StreamState hs C} (hle : w.1 ≤ w'.1)
    (h : GlobalEvent prims w) : GlobalEvent prims w' := by
  rcases h with h | h | h | h
  · exact Or.inl (SetupAgree.domainCollision_mono prims hle h)
  · exact Or.inr (Or.inl (SetupAgree.domainCollision_mono prims hle h))
  · exact Or.inr (Or.inr (Or.inl (SetupAgree.domainCollision_mono prims hle h)))
  · exact Or.inr (Or.inr (Or.inr (SetupAgree.domainCollision_mono prims hle h)))

omit [Fintype E] [DecidableEq E] in
/-- A global event at the cut stays to the end of the run. -/
theorem cutMonotone (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits)
    (settings : Settings) :
    CutMonotone prims K circuits settings := by
  intro D net b s st heads m w hw y hy
  exact globalEvent_mono prims (streamWorld_run_mono prims D _ w y hy) hw

/-- The head of a bottom tree has the rounds of its first ceremony within the fuel of a run. -/
theorem headFuel (circuits : Circuits) (settings : Settings) : HeadFuel circuits settings := by
  intro parameter b
  have h := bottomRounds_le circuits settings parameter b (Vector.replicate V (digit 0))
  rw [CheckTiming.firstRounds, CheckTiming.firstJobs,
    ← CheckTiming.batchesRounds_eq circuits settings parameter (bottomJobs b)]
  unfold Fuel.batchesRounds treeFuel
  omega

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
