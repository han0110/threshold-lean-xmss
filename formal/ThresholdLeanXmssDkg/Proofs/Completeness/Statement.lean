module

public import ThresholdLeanXmssDkg.Proofs.TreeGeneration.Statements

/-!
# The completeness claim of tree generation

With no corrupt operator, the seed generation and one ceremony give each operator its keys and the
tree, and these outputs are close to the outputs of the dealer in each test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Mpc
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

open EthLib.Cryptography.SufCma (runIn)
open ENNReal

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **The completeness of tree generation** is about the honest run of the seed generation and of
one ceremony of `tree`, with no corrupt operator and with the two votes.

* An operator lacks its keys or the tree with probability at most
  `ceremonyAbortError tree + prssRandHashError C 0 + adv_AES(the game of this event)`.
* For each Boolean test of the outputs, the test on the honest outputs and the test on the outputs
  of the dealer `Tsig.dealerKeyGen` with its tree differ in probability by at most the same terms,
  with the AES advantage on the game of that test.
* The property is Goldwasser and Lindell, Definitions 3 and 7, with the empty coalition. There the
  ideal process gives each operator the output of the dealer. The test form has no source. A
  statistical distance has no such bound, because it is a supremum over the tests, and each test
  has its own reduction `prgReduction`.
* The model and the hypotheses are the ones of `DkgTreeSecurity`, with the same reasons. No
  adversary is present, so there is no budget.
* `ceremonyAbortError` pays for two equal derived keys and for the abort of an honest run of the
  program, at the worst public parameter. `prssRandHashError C 0` pays for two equal PRSS keys. The
  AES terms are PRF advantages of AES-128, with no number. -/
def DkgCompleteness : Prop :=
  RowCircuitsCompute circuits (fixedHash C Th) → RowCircuitsBounded circuits →
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ tree : Tree,
        (Pr{let r ← honestCeremonyOutputs aes Th K circuits settings tree}[∃ i,
              (r i).1 = none ∨ (r i).2 = none]).toReal ≤
            ceremonyAbortError C E circuits settings tree + prssRandHashError C 0 +
              streamAdvantage aes (romHash C aes) (baseCache Th) noCoalition
                (fun h => (fun r => decide (∃ i, (r i).1 = none ∨ (r i).2 = none)) <$>
                  honestCeremony h K circuits settings tree) ∧
          ∀ test : CeremonyOutputs C → Bool,
            |(Pr{let r ← honestCeremonyOutputs aes Th K circuits settings tree}[test r =
                  true]).toReal -
                (Pr{let r ← dealerCeremonyOutputs (C := C) aes Th tree}[test r = true]).toReal| ≤
              ceremonyAbortError C E circuits settings tree + prssRandHashError C 0 +
                streamAdvantage aes (romHash C aes) (baseCache Th) noCoalition
                  (fun h => test <$> honestCeremony h K circuits settings tree)

end ThresholdLeanXmss.Dkg
