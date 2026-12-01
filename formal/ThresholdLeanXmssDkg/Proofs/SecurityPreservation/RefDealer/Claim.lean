module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Wrong
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.PassRest

/-!
# The hop to the reference dealer

`sharedRefDealer` proves `SharedRefDealer`.
A wrong honest output of one run has a bad check in the records of the run (`passWrongTop` for
the top tree, `passBottomHead` and `passBottomRest` for a bottom tree), so the outputs of a run
with no bad check are the reference outputs, and the signing phase couples with the phase of the
dealer (`ghostCouple_of_step`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography.HashSig (HashInput HashOutput)

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (Th : HashInput → HashOutput)

/-- `SharedRefDealer`. -/
theorem sharedRefDealer : SharedRefDealer prims K circuits settings runLimit Th := fun hsize hc
    lanes =>
  sharedRefDealer_of_bottomRest prims K circuits settings runLimit Th
    (passBottomRest prims K circuits settings hsize) hsize hc lanes

end ThresholdLeanXmssSecurity.DkgSecurityProof
