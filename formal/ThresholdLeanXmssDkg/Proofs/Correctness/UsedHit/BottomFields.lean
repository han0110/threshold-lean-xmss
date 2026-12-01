module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomPause
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomSplit

/-!
# The laws of a bottom slot

`bottomLawReal` and `bottomLawFresh` prove `BottomLawReal` and `BottomLawFresh` with the head
split `bottomHeadSplit` and the parameter of the seed generation in `jointKeyWorld`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- Two honest operators that end the seed generation in `jointKeyWorld` with an output hold the
same parameter. -/
theorem seedParameterAgreeJoint (D : C.Coalition) : SeedParameterAgreeJoint (E := E) prims D := by
  intro net st w y hy i j Ki Kj hi hj hKi hKj
  refine SetupParameter.seedParameterAgree_any prims (jointKeyWorld prims D false) D
    ({ toNetAdversary := net, answer := fun _ l => l.elim } :
      HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) st w y ?_ i j Ki Kj hi hj hKi hKj
  simpa only [hybridExecutePhase_real] using hy

omit [DecidableEq E] in
theorem bottomLawReal : BottomLawReal prims K circuits settings runLimit :=
  bottomLawReal_of_split prims K circuits settings runLimit
    (bottomHeadSplit prims K circuits settings) (seedParameterAgreeJoint prims)

omit [DecidableEq E] in
theorem bottomLawFresh : BottomLawFresh prims K circuits settings runLimit :=
  bottomLawFresh_of_split prims K circuits settings runLimit
    (bottomHeadSplit prims K circuits settings) (seedParameterAgreeJoint prims)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end
