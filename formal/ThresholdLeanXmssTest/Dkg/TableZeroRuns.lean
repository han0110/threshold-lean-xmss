module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Games
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation

/-!
# The last hop on the games with the keys of the dealer

`TypedTableHop` states the last hop on the typed oracle, and it ends at the signing game.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput HashSpec)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The last hop on the typed oracle.
`dealtGame` with each run emulated wins at most as often as the forger `typedReduction` wins the
signing game with the dealer. -/
def TypedTableHop (aes : Aes) (Th : HashInput → HashOutput) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
    streamAccepts (Primitives.typed (C := C) Th aes) D
        (dealtGame (Primitives.typed (C := C) Th aes) K circuits settings runLimit
          ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
        (typedReduction D K circuits settings runLimit aes A)).toReal

/-- The right side of the last hop is the game on the keys of `prawnsKeyGen` with the signing
oracles of the hop games. -/
theorem advantage_typedReduction (aes : Aes) (Th : HashInput → HashOutput) (D : C.Coalition)
    (A : Adversary (DkgSpec C) C E) :
    Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
        (typedReduction D K circuits settings runLimit aes A) =
      Pr{let b ← EthLib.Cryptography.SufCma.runIn (model Th) (tsigGame (Tsig.romHash C)
        (typedReduction D K circuits settings runLimit aes A))}[b = true] := by
  rw [Tsig.advantage, game_eq_tsigGame]

end ThresholdLeanXmssSecurity.DkgSecurityProof
