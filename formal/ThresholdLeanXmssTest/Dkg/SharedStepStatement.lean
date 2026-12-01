module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Theorem

/-!
# The premises of the exported claims of security preservation

`dkgSecurityPreservation` has the hop `TypedSharedStep` as its premise. The win bound at the joint
budget has the hop `SharedStep` at the typed primitives as its premise.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The exported claim on bytes takes the hop `TypedSharedStep`. -/
example : DkgSecurityPreservationStatement aes Th K circuits settings runLimit
    (TypedSharedStep K circuits settings runLimit aes Th) :=
  dkgSecurityPreservation aes Th K circuits settings runLimit

/-- The win bound on bytes for each adversary of joint budget `q` takes the hop `SharedStep`. -/
example
    (step : SharedStep (Primitives.typed (C := C) Th aes) K circuits settings runLimit Th
      (privacyStepError settings runLimit C))
    (hc : CircuitsCompute C circuits Th) (hn : C.n ≤ 32) (hb : 0 < settings.batchSize)
    (D : C.Coalition) (A : Adversary HashSpec C E) (q : ℕ)
    (hq : JointBounded circuits settings runLimit A q) :
    accepts (thCache Th) (dkgGame (byteWorld aes).hash circuits settings D runLimit K A) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (byteWorld aes) D K circuits settings runLimit A)).toReal +
        dkgError (E := E) circuits settings runLimit C q +
        streamAdvantage aes (byteWorld aes).hash (thCache Th) D
          fun h => dkgGame h circuits settings D runLimit K A.liftStreams :=
  accepts_dkgGame_le_of_sharedStep aes Th K circuits settings runLimit step hc hn hb D A q hq

end ThresholdLeanXmss.Dkg
