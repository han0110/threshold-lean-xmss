# Threshold leanXMSS

Threshold leanXMSS splits a leanXMSS key among `n = 2t - 1` operators.
Any `t` of them sign a plain leanXMSS signature, and the security claim is that `t - 1` of them cannot forge one.
A trusted dealer deals the key, or the operators run a distributed key generation (DKG) for it.

This folder is the signing scheme with the trusted dealer, on the types and the algorithms of leanXMSS in EthLib.
The library code (`Types.lean`, `Tprf.lean`, `KeyGen.lean`, `Sign.lean`) is a model of the Rust crate in `src/`.
It imports Mathlib and VCVio, so it is a model for the proofs and not a specification that runs alone.
The test vectors in `ThresholdLeanXmssTest/Bytes/Vectors.lean` compare its byte layouts and hashes with byte strings that the Rust code printed for the committee `t = 2`, `n = 3`.
No theorem states that the Lean code and the Rust code compute the same values.

The DKG is in `ThresholdLeanXmssDkg/`.
It uses an earlier copy of the scheme on the leanXMSS statement of leanVM.
No module imports both sides, because leanVM and EthLib define declarations with the same names.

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
(q + 2^15 + 384 + r + ceil(N / 4) + 2) / 2^126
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

### `ThresholdLeanXmssSecurity.dkgSecurityPreservation`

The theorem is in `ThresholdLeanXmssDkg/Proofs/SecurityPreservation.lean`, on the earlier scheme.
It takes the open hop `SharedStep` as a premise, and it also assumes that the circuits of the DKG compute the fixed function `Th` (`CircuitsCompute`).
Take a static coalition, fixed for the life of the keys.
Then the real DKG gives an adversary no more than the earlier dealer gives the named forger `dkgReduction`.
The difference is at most `dkgError` plus the PRF advantage of AES.
The cost of `dkgReduction` is at most `q + dkgOverhead`, and this part needs no `SharedStep`.
Both parts need a positive batch size, `0 < batchSize`.

### `ThresholdLeanXmssSecurity.dkgCorrectness`

The theorem is in `ThresholdLeanXmssDkg/Proofs/Correctness.lean`, with the premise `CircuitsCompute`.
Take a static coalition.
Honest operators can end with inconsistent seeds, a wrong tree output or a split after a vote.
The probability of these events is at most `dkgCorrectnessError` plus the PRF advantage.
A common abort alone is no win.
The theorem needs a positive batch size and a positive run limit, `0 < batchSize` and `0 < runLimit`.

### `ThresholdLeanXmssSecurity.dkgCompleteness`

The theorem is in `ThresholdLeanXmssDkg/Proofs/Completeness.lean`, with the premise `CircuitsCompute`.
With no corrupt operator, some operator lacks an output with probability at most `dkgAbortError`.
The outputs are within `dkgCompletenessError` of the outputs of the earlier dealer `dealerDkg` in statistical distance.
The theorem needs a positive batch size and a positive run limit, `0 < batchSize` and `0 < runLimit`.

### The boundary between the two sides

The two signing theorems are about full-tree signing with the trusted dealer `Tsig.dealerKeyGen` on EthLib types.
The forgery theorem bounds `Tsig.game` in the random-permutation model.
The three DKG theorems are about the earlier scheme.
`dkgSecurityPreservation` compares `dkgTsigGame` with the earlier `tsigGame` run by the named `dkgReduction`.
Both games run in `world` with the fixed `Th` and AES, for a coalition fixed for the life of the keys.
Its cost bound is proved, and its win bound needs `SharedStep`.
`dkgCompleteness` compares the honest DKG outputs with the earlier `dealerDkg`, and `dkgCorrectness` is about the earlier `dkgTreeGame`.

## What is not proved

- The forgery bound for the earlier `tsigGame` in `signingWorld` is no longer an end theorem.
  Its proof stays in `ThresholdLeanXmssDkg/Proofs/` until the next change removes it.
- No theorem transports an adversary, its budgets and its success probability from the earlier `tsigGame` to `Tsig.game`.
- No theorem relates the outputs of the earlier dealer to `Tsig.dealerKeyGen`, also not up to encoding.
- The hop `SharedStep` is open, so the win bound of `dkgSecurityPreservation` is conditional.
- A bound of the real DKG from the EthLib bound needs three more steps.
  They are `SharedStep`, a justification of the random-oracle heuristic for the fixed `Th`, and a game comparison.
  The bound of the real DKG also stays conditional on a separate bound for `dkgReduction`.
- Adaptive security is proved for trusted-dealer signing only.
  The DKG has a static coalition, and no text claims adaptive security for the system with the DKG.
- No theorem covers the pruned keys of the Rust code (`--leaves`), which build trees with fewer than `2^16` keys.
- The forgery guarantee says nothing beyond its caps of 32 operators and `2^64` operator requests.
  The correctness theorem has neither cap.
- No theorem covers another committee than `n = 2t - 1`.
- No theorem states that the Lean model and the Rust crate compute the same values.
  The test vectors check one committee.
- The forgery guarantee holds in the random-permutation model only, so it says nothing about an attack that uses the structure of the Keccak permutation.

## Pins

The signing side builds on EthLib at `48a333a41` and the DKG side on leanVM at `fdb31798`, the package `lean-xmss-security`.
Both build on VCVio at `f1e63c78`.
These three revisions were tested together, and they stay fixed until a change of the leanVM pin.
When leanVM changes its pin, inspect the merged manifest and select one upstream EthLib revision for the workspace.
Then test both sides and their controls from fresh dependency objects.
