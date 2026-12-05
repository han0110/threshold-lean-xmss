module

public import ThresholdLeanXmssDkg.Proofs.Signing.ForgeryGame

/-!
# The security preservation claim of the DKG

A forger against the system with the DKG gives the forger `dkgReduction` against the trusted
dealer, with a fixed loss, on the byte oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- **The security preservation of the DKG** (Gurkan and others, Definition 8, adapted), with the
top signature of each bottom root by signing sessions.

Take a forger `A` and a coalition `D` of at most `t - 1` operators, fixed before the seed
generation for the life of the keys. `A` plays `D` in the seed generation and in at most
`ceremonies` ceremonies that it starts. It asks the honest operators for bottom trees and signing
rounds of the forgery claim, and for the two rounds of a top session of each held bottom tree with
any quorum and any parts. Then it gives a forgery. The named forger `dkgReduction A` plays the game
`Tsig.game` of the signing library, with the dealer `Tsig.dealerKeyGen`. It uses at most
`q + dkgOverhead + s * topRequestCalls` hash calls and `r + dkgRequestOverhead` operator requests,
and

`Pr[A wins] ≤ Pr[dkgReduction A wins] + dkgPreservationError q r s + streamTerms + Pr[binding]`

* Both games are on the byte oracle of EthLib, with the table of the fixed function `Th` as in
  `DkgTreeSecurity`. No theorem bounds the win of `dkgReduction A` or the binding term in this
  model. The bound of `stronglyUnforgeable` is in the random-permutation model.
* `A` pays for at most `q` own hash calls, `r` requests of the forgery claim and `s` top requests
  on every path. `topRequestCalls` is about `2^34` at 16-of-31. `dkgRequestOverhead` is one
  corruption for each operator of `D` and one tree request for each bottom tree.
* The hypotheses on the circuits, at most 32 operators and the positive batch size are the ones of
  `DkgTreeSecurity`. The top session also encodes each quorum in 32 bits. The committee has at
  least two operators, because the hash count `genReductionCalls` inside `dkgOverhead` is too small
  for one operator.
* `dkgPreservationError` is the fixed error. Its ceremony term and its key term take the budget
  `signBudget C q (r + s)`, which adds the hash calls of the honest signing. The seed coupling
  costs `idealSeedError C q`, about `2^-97` at 16-of-31 and `q = 2^80`. The top sessions cost
  `topSessionError C (q + ceremonies * genReductionCalls C)`.
* Take 16-of-31, `q ≤ 2^80` and `r + s ≤ 2^50`. Assume a field of size `2^128`, at most `2^17`
  ceremonies, at most 30,208 batches in each ceremony and a check error of at most `2^-120` for
  each batch. Then `dkgPreservationError` is below `2^-80`. No theorem pins these four assumptions.
* `streamTerms` is the PRF advantage of AES-128 on the real ceremony game, with no number.
* The binding term is an event of `topBindingGame`, the game of the signing library with the forger
  `topReduction (dkgReductionTop A)`. In a simulated round 2 of an honest operator, its own part and
  the received parts sum to another value than the opened value of the dealer, with the same
  commitment of the top key. The commitments are in the table of `Th`, so no fixed expression
  bounds it.
* The adaptations of Definition 8 are these. The coalition is static, as Goyal and Song prove. The
  reduction is a named program with fixed costs, and the AES term and the binding term are extra
  terms (no source). A tree request gives the top signature of a bottom root before a top session,
  which gives the forger more than the system does (no source). The masked top rows and the
  commitments of the top keys deviate from the note, Section 2.1, with PRAWNS, Sections 3.1 and
  3.4, as the source. -/
def DkgSecurityPreservation : Prop :=
  RowCircuitsCompute circuits (fixedHash C Th) → RowCircuitsBounded circuits →
    2 ≤ C.n → C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : Coalition C) (A : DkgForger HashSpec C E) (q r s : ℕ),
        DkgForgerHashBounded circuits settings ceremonies A q → DkgForgerRequestBounded A r →
        DkgForgerTopBounded A s →
          (∀ out, IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
            (Tsig.IsAdversaryHash HashSpec C)
            (q + dkgOverhead C ceremonies + s * topRequestCalls C)) ∧
          (∀ out, IsQueryBoundP ((dkgReduction D K circuits settings ceremonies aes A).main out)
            (Tsig.IsAdversaryRequest HashSpec C) (r + dkgRequestOverhead C)) ∧
          accepts (baseCache Th) (dkgForgeryGame (romHash C aes) K circuits settings D ceremonies A) ≤
            (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (baseModel Th)
                (dkgReduction D K circuits settings ceremonies aes A)).toReal +
              dkgPreservationError C E circuits settings ceremonies q r s +
              streamTerms aes Th K circuits settings ceremonies D A +
              accepts (baseCache Th) (topBindingGame (Tsig.romHash C) D
                (dkgReductionTop D K circuits settings ceremonies aes A))

end ThresholdLeanXmss.Dkg
