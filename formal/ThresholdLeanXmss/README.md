# Threshold leanXMSS

Threshold leanXMSS splits a leanXMSS key among `n = 2t - 1` operators.
Any `t` of them sign a plain leanXMSS signature, and the security claim is that `t - 1` of them cannot forge one.
A trusted dealer deals the key, or the operators run a distributed key generation (DKG) for it.

This folder is the signing scheme with the trusted dealer, on the types and the algorithms of leanXMSS in EthLib.
The library code (`Types.lean`, `Tprf.lean`, `KeyGen.lean`, `Sign.lean`) is a model of the Rust crate in `src/`.
It imports Mathlib and VCVio, so it is a model for the proofs and not a specification that runs alone.
The test vectors in `ThresholdLeanXmssTest/Bytes/Vectors.lean` compare its byte layouts and hashes with byte strings that the Rust code printed for the committee `t = 2`, `n = 3`.
No theorem states that the Lean code and the Rust code compute the same values.

The DKG is in `ThresholdLeanXmssDkg/`, and it imports this folder.
Its operators end with `Tsig.Keys`, a top tree and bottom trees of this folder.
Its proofs compare it with the dealer `Tsig.dealerKeyGen` and with the game `Tsig.game` of this folder.

## Source

The scheme is the note "leanXMSS candidate" by Tom Wambsgans, in [`doc/leanXMSS.pdf`](../../doc/leanXMSS.pdf).
Its Sections 2.1 and 2.2 give the trees and their public data, and its Section 2.3 gives the two signing rounds.
The threshold PRF, the trusted dealer and the security game follow PRAWNS, "Threshold Hash-Based Signatures from Threshold PRFs", [ePrint 2026/2142](https://eprint.iacr.org/2026/2142), Sections 3.1 and 5 and Definition 3.2 with Figure 3.
The DKG follows Goyal and Song, "Malicious Security Comes Free in Honest-Majority MPC", [ePrint 2020/134](https://eprint.iacr.org/2020/134).
The protocol of the Rust crate is in [`doc/sign.md`](../../doc/sign.md) and [`doc/dkg.md`](../../doc/dkg.md), which also define the parts that the note and the papers do not give.
The game, the two budgets and the random-permutation model come from EthLib, `EthLib/Cryptography/Proofs/SufCma.lean` and `SufCma/Permutation.lean`.

## What is proved

A step of the Lean workflow checks that each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

### `ThresholdLeanXmss.stronglyUnforgeable`

The theorem is in `Proofs/Unforgeability.lean`, and it proves `ThresholdLeanXmssStronglyUnforgeable C` of `Proofs/Game.lean` for each committee `C`.
It is about full-tree signing with the trusted dealer `Tsig.dealerKeyGen`.
The dealer builds the full top tree and each requested bottom tree, each tree with all `2^16` keys.

The game `Tsig.game` is the strong-unforgeability game of EthLib with the threshold operators as the signer.
The adversary gets the public key and the top tree.
It asks the operators for bottom trees, for the two rounds of signing with any quorum, and for the keys of an operator.
The corruption is adaptive, and the operators refuse to release a new operator after `t - 1` distinct ones.
A verified forgery wins when fewer than `t` operators were released at its leaf index for its message.
These are the corrupt operators and the operators that answered round 2 there, over all quorums.
A verified forgery also wins when it differs from the signature that every honest quorum outputs there, also when no such signature exists.

The model is the random-permutation model of EthLib.
Each hash is Keccak-256 over one uniformly random permutation of the Keccak state, and the adversary asks for the permutation and for its inverse.
Take a committee with `n <= 32`.
Let `r <= 2^64` bound the operator requests of the adversary, refusals and repeats included.
Let `q` bound the forward and inverse permutation calls of the adversary itself.
Let `N = C(n, t - 1) + n^2` bound the hidden keys, which are the seeds of the terms and the pair keys.
Then the adversary wins with probability at most

```text
(q + 2^15 + 384 + r + ceil(N / 4) + 2) / 2^127
```

The calls of the dealer, of the operators and of the final verification are not in `q`.
The terms after `q` are the slack `securitySlack`, for the top keys, the verification, each operator request, the hidden keys and the sponge.
The note fixes `n = 2t - 1` for its DKG configuration, and `n` is odd, so `n <= 32` means `t <= 16`.
The Rust function `Group::new` in `src/prawns.rs` asserts `1 <= t <= 16`.

### `ThresholdLeanXmss.signingCorrectness`

The theorem is in `Proofs/Correctness.lean`, and it proves `SigningCorrectness C` of `Proofs/Correctness/Statement.lean` for each committee `C`.
It has no premise on the committee and no bound on the requests.

Its first part holds for every fixed hash and every dealer state.
An honest quorum may return no signature, but its end check, which compares each chain end with the public row, never fails.
Each signature that it returns verifies under the public key.

Its second part bounds the probability that an honest quorum returns no signature by

```text
2 (1 - CODE_SIZE / 2^128)^(2^32)
```

`CODE_SIZE` is the number of codewords of leanXMSS, and the factor `2` counts the search of the top signature and the search of the message.
This bound is in the random-oracle model on bytes, not in the random-permutation model.
It holds from any cache of the oracle that holds no trial input of either search.
EthLib defines the two cache predicates, `CacheAvoids` in `EthLib/Cryptography/Proofs/QueryAvoidance.lean` with `IsTopTrialQuery` and `IsBottomTrialQuery` in `EthLib/Cryptography/Proofs/Xmss/SignatureFailure.lean`.

### `ThresholdLeanXmss.Dkg.dkgSecurityPreservation`

The theorem is in `ThresholdLeanXmssDkg/Proofs/SecurityPreservation/Theorem.lean`.
It proves `DkgSecurityPreservationStatement` of `ThresholdLeanXmssDkg/Proofs/SecurityPreservation.lean`, with the hop `TypedSharedStep` as the premise of its win bound.
It assumes that the circuits of the DKG compute the fixed function `Th` (`CircuitsCompute`).
Its model is the random-oracle model on bytes from the table of `Th`.
In this model, `H` is `Th` on the inputs that the MPC evaluates, a chain step or the commitment `c_e`, and a lazy random oracle on each other input.

Take a committee with `n <= 32`, a positive batch size and a static coalition `D`, fixed before the seed generation for the life of the keys.
For each adversary `A`, the theorem names the forger `dkgReduction` and gives four clauses:

- If the hash calls and the round-2 requests of `A` are together at most `q`, then those of `dkgReduction` are together at most `q + dkgOverhead`.
- If `A` makes at most `q` hash calls, then `dkgReduction` makes at most `q + dkgOverhead`.
- If the forger of `A` makes at most `r` operator requests, then `dkgReduction` makes at most `r + (t - 1)`.
- If the hop holds and `A` makes at most `q` hash calls, then the probability that `A` wins the game with the real DKG, `dkgGame`, is at most the advantage of `dkgReduction` in `Tsig.game` plus `dkgError` plus the PRF advantage of AES.

Each cost bound holds on every path.
The first three clauses do not need the hop.
Under the hop `SharedStep` at the joint budget, `accepts_dkgGame_le_of_sharedStep` gives the same win bound for each `A` whose hash calls and round-2 requests are together at most `q`.
The hop at the hash budget implies the hop at the joint budget (`SharedStepHash.sharedStep`).
`Tsig.game` is the game of this folder with the dealer `Tsig.dealerKeyGen`, here with each hash as one query to the byte oracle.
The hop `TypedSharedStep` is the hop `SharedStepHash` in the world where each setup hash has its own typed oracle, for the hash budget, at the fixed error `privacyStepError`.
It states that the next real run of a tree becomes an emulated run.

### `ThresholdLeanXmss.Dkg.dkgCorrectness`

The theorem is in `ThresholdLeanXmssDkg/Proofs/Correctness/Theorem.lean`, and it proves `DkgCorrectnessStatement` of `ThresholdLeanXmssDkg/Proofs/Correctness.lean`.
It has the premise `CircuitsCompute` and the same model.
Take a committee with `n <= 32`, a positive batch size, a positive run limit, a static coalition and an adversary with at most `q` hash calls.
The bad events are inconsistent honest seeds, a split of the honest operators after a vote, and an honest tree output before its vote that differs from the tree of the signing side.
That tree is built on the seeds and the parameter of the game.
The probability of these events is at most `dkgCorrectnessError` plus the PRF advantage.
A common abort alone is no win.

### `ThresholdLeanXmss.Dkg.dkgCompleteness`

The theorem is in `ThresholdLeanXmssDkg/Proofs/Completeness/Theorem.lean`, and it proves `DkgCompletenessStatement` of `ThresholdLeanXmssDkg/Proofs/Completeness.lean`.
It has the premise `CircuitsCompute` and the same model.
Take a committee with `n <= 32`, a positive batch size, a positive run limit and no corrupt operator.
For each bottom tree `b`, some operator lacks its keys, the top tree or bottom tree `b` with probability at most `dkgAbortError`.
The outputs of all operators are within `dkgCompletenessError` of the outputs of `Tsig.dealerKeyGen` with its bottom tree `b` in statistical distance.

### The boundary between the two sides

The two signing theorems are about full-tree signing with the trusted dealer `Tsig.dealerKeyGen`, with adaptive corruption.
The forgery theorem bounds `Tsig.game` in the random-permutation model.
The three DKG theorems have one static coalition for the life of the keys, and they use the byte oracle with the table of the fixed `Th`.
`dkgSecurityPreservation` compares `dkgGame` with `Tsig.game` run by the named `dkgReduction`.
Its cost clauses are proved, and its win bound needs `TypedSharedStep`.

## What is not proved

- The hop `TypedSharedStep` is open, so the win bound of `dkgSecurityPreservation` is conditional.
- No theorem bounds a forgery in the system with the real DKG.
  A bound from the bound of `stronglyUnforgeable` needs three more steps.
  They are `TypedSharedStep`, a justification of the random-oracle heuristic for the fixed `Th`, and a step from the random-permutation model to the byte oracle for `Tsig.game`.
  The bound of the real DKG also stays conditional on a separate bound for `dkgReduction`.
- To apply the signing bound to `dkgReduction`, its request budget `r + (t - 1)` must meet the cap `2^64`.
- No theorem states that the circuits of the Rust crate compute Keccak-256 on a chain step and on the commitment.
- No bound on the PRF advantage of AES-128 is proved.
- Adaptive security is proved for trusted-dealer signing only.
  The DKG has a static coalition, and no text claims adaptive security for the system with the DKG.
- No theorem covers the pruned keys of the Rust code (`--leaves`), which build trees with fewer than `2^16` keys.
- The forgery guarantee says nothing beyond its caps of 32 operators and `2^64` operator requests.
  The three DKG theorems say nothing beyond 32 operators.
  The signing correctness theorem has neither cap.
- No theorem covers another committee than `n = 2t - 1`.
- No theorem states that the Lean model and the Rust crate compute the same values.
  The test vectors check one committee.
- The forgery guarantee holds in the random-permutation model only, so it says nothing about an attack that uses the structure of the Keccak permutation.

## Pins

Both sides build on EthLib at `48a333a41` and on VCVio at `f1e63c78`.
These two revisions were tested together.
