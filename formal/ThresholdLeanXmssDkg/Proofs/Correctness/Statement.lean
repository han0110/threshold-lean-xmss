module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Ideal
public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.Hop

/-!
# The correctness claim of tree generation

Against a static coalition, each honest output of a ceremony is the tree of the dealer, and the
votes do not split, except with a fixed error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

variable {C : Committee} {E : Type}
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

variable [SampleableType E]

/-- **The correctness of tree generation** against a static coalition.

Take a coalition `D`, an oracle `X` and an adversary `A` as in `DkgTreeSecurity`, with at most
`ceremonies` ceremonies and at most `q` counted hash calls. The game `ceremonyTreeGame` runs the
real seed generation and the real ceremonies. It flags three events. The seeds of the honest
operators are not consistent after the seed generation. An honest operator keeps an output of a
ceremony that is not the tree of the dealer on those seeds and on the public parameter. One honest
operator keeps an output after a vote and another keeps none. The game flags with probability at
most

`ceremonyCorrectnessError q + keyHitError q + adv_AES(ceremonyTreeGame)`

* The property is the correctness of the ideal process with unanimous abort of Goldwasser and
  Lindell, Definitions 3 and 7. There each honest operator outputs the value of the dealer, or all
  honest operators abort. The game form has no source.
* The model, the budget `q` and the hypotheses are the ones of `DkgTreeSecurity`, with the same
  reasons.
* `ceremonyCorrectnessError` pays for inconsistent seeds, for a wrong tuple or a split view that
  passes a check (one time for each check, so linear in `ceremonies`), and for a collision of the
  copy hashes. `keyHitError` is the hash term of the hidden keys. The AES term is the PRF advantage
  of AES-128 of `prgReduction` on the game, with no number. -/
def DkgCorrectness : Prop :=
  RowCircuitsCompute circuits (fixedHash C Th) → RowCircuitsBounded circuits →
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : Coalition C) (X : TreeGeneration.KeyedAux HashSpec C)
        (A : CeremonyAdversary HashSpec C E (X.toAux (romHash C aes).toHash)) (q : ℕ),
        CeremonyHashBounded circuits settings ceremonies A q →
          accepts (baseCache Th)
              (ceremonyTreeGame (romHash C aes) K circuits settings D ceremonies A) ≤
            ceremonyCorrectnessError C E circuits settings ceremonies q + keyHitError C q +
              streamAdvantage aes (romHash C aes) (baseCache Th) D
                (fun h => ceremonyTreeGame h K circuits settings D ceremonies A.liftStreams)

end ThresholdLeanXmss.Dkg
