module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Whole
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Count
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Step
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Program

/-!
# The part `HitSalt` of the first hit

`hitSalt` gives `HitSalt` by `hitSalt_of_prov` from the four statements `SaltFullLogged`
(`saltFullLogged`), `SaltProv` (`saltProv`), `SaltProvStep` (`saltProvStep`) and `SaltProvCount`
(`saltProvCount`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E]
  [Algebra Bit E] (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The part `HitSalt` of the first hit. -/
theorem hitSalt : HitSalt prims K circuits settings runLimit :=
  hitSalt_of_prov prims K circuits settings runLimit
    (saltFullLogged (prims := prims) (K := K) (circuits := circuits) (settings := settings)
      (runLimit := runLimit))
    (saltProv prims K circuits settings runLimit) (saltProvStep prims)
    (saltProvCount prims K circuits settings runLimit)

end ThresholdLeanXmssSecurity.DkgSecurityProof
