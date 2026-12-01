module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Parts
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.UpToTouch
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CountsWalk
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoLaw
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.ListShiftLaw
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepCommitWalk
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepCommitMid

/-!
# The part `HitSeed` of the first hit

`hitSeed` gives `HitSeed` by `hitSeed_of_touch` from `SeedTouch` and `CompHit`.
`seedTouch_of_steps` gives `SeedTouch` from `partsStep` and `partsCount`.
`compHit_of_steps` gives `CompHit` from `echoCompare`, `listShift`, `listShiftStep_of_alias`,
`listCount` and `compLog`.
`listCount` needs `PrfKeyInjective`, which `prfKeyInjective_typed` proves for the typed model.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes4)

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- A PRF cell of the typed model fixes its key. -/
theorem prfKeyInjective_typed (Th : HashInput → HashOutput) (aes : Aes) :
    PrfKeyInjective (Primitives.typed (C := C) Th aes) := by
  intro key key' x x' h
  have h' : Tsig.tag "thlxmss-prf" ++ key.bytes.toList ++ x.encode.bytes.toList =
      Tsig.tag "thlxmss-prf" ++ key'.bytes.toList ++ x'.encode.bytes.toList := Sum.inl_injective h
  obtain ⟨hleft, -⟩ := List.append_inj h' (by simp)
  exact Lanes4.bytes_injective (Vector.toList_inj.mp (List.append_cancel_left hleft))

/-- The part `HitSeed` of the first hit. -/
theorem hitSeed (hinj : PrfKeyInjective prims) : HitSeed prims K circuits settings runLimit := by
  intro D A q h
  exact SeedCompare.hitSeed_of_touch prims K circuits settings runLimit
    (seedTouch_of_steps prims K circuits settings runLimit (partsStep prims K circuits settings
        runLimit)
      (partsCount prims K circuits settings runLimit))
    (compHit_of_steps prims K circuits settings runLimit (echoCompare prims K circuits settings
        runLimit)
      (listShift prims K circuits settings runLimit)
      (listShiftStep_of_alias prims K circuits settings runLimit
        (listAliasBound_of_shift prims (midShiftLaw_of_commit prims (midCommitLaw prims))))
      (listCount prims K circuits settings runLimit hinj) (compLog prims K circuits settings
          runLimit))
    D A q h

end ThresholdLeanXmssSecurity.DkgSecurityProof
