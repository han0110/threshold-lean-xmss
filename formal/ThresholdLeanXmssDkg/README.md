# Threshold leanXMSS key generation

The signing library [ThresholdLeanXmss](../ThresholdLeanXmss/README.md) assumes a trusted dealer.
This library replaces the dealer by a setup among the `n` operators.
The seed generation, a setup with commit, reveal and echo, gives each operator the public parameter, its seeds and its pair keys.
Then one MPC program, the tree generation, makes the top tree and each bottom tree from these keys.
A ceremony is one run of the tree generation in a new session, and an attempt is one more ceremony for the same tree.
The seed generation and each ceremony end with one vote on an assumed broadcast channel, which makes the abort unanimous.
The top signature of the root of a bottom tree is a normal threshold signature of the signing protocol, not a step of the ceremony.
The protocol follows Goyal and Song ([ePrint 2020/134](https://eprint.iacr.org/2020/134)), and [`doc/dkg.md`](../../doc/dkg.md) describes the protocol of the Rust code.

## Layout

| Path | Content |
| --- | --- |
| `Hash.lean`, `Layouts.lean`, `Network.lean`, `Setup.lean`, `Vote.lean` | The hash calls and their bytes, the synchronous rounds, the seed generation and the vote |
| `Circuit.lean`, `Trees.lean`, `Run.lean`, `Check.lean`, `BuildingBlocks.lean` | The row circuits, the jobs of the trees, the MPC building blocks and the check |
| `Mpc/Program.lean` | The instruction set, the symbolic state and the executor |
| `Proofs/Mpc/` | The relation of two runs, the contract of each instruction, the generic games and claims |
| `Proofs/TreeGeneration/`, `Proofs/SeedGeneration/`, `Proofs/Dealer/`, `Proofs/IdealProcess/` | The tree generation as an MPC program, the seed generation, the dealer and the ideal process |
| `Proofs/Signing/`, `Proofs/TopSigning/`, `Proofs/ReductionBudget/` | The forgery game with the DKG, the top sessions and the cost of `dkgReduction` |
| `Proofs/<Claim>/Statement.lean`, `Proofs/<Claim>/Theorem.lean` | The statement and the theorem of each claim |
| `../ThresholdLeanXmssTest/Dkg/` | Witnesses of the hypotheses, a forger with no oracle call and the hash counts at one operator |

## What is proved

The four theorems are in the namespace `ThresholdLeanXmss.Dkg`.
Each statement docstring gives the full text, with each hypothesis and its reason.
All four are on the byte oracle of EthLib, with the table of a fixed function `Th` on the MPC inputs and on the commitments of the top keys, and lazy on each other input.
The coalition has at most `t - 1` operators, and it is fixed before the seed generation for the life of the keys.
Each theorem assumes at most 32 operators, a positive batch size, and row circuits that compute the rows with `Th` and are bounded.

- `dkgTreeSecurity` compares the real ceremonies with the dealer of each tree, for at most `ceremonies` ceremonies of any trees, attempts included.
  An oracle `X` reads the keys for each other use of them.
  The acceptance of the two games differs by at most `ceremonyIdealError + keyHitError + idealKeyHitError` plus two AES-128 PRF advantages, for an adversary with at most `q` hash calls.
- `dkgCorrectness` bounds the probability that an honest output is not the tree of the dealer, that the seeds are inconsistent, or that a vote splits.
  The bound is `ceremonyCorrectnessError + keyHitError` plus one AES-128 PRF advantage.
- `dkgCompleteness` is about the honest seed generation and one honest ceremony of a tree.
  An operator lacks its keys or the tree with probability at most `ceremonyAbortError + prssRandHashError C 0` plus one AES-128 PRF advantage.
  For each Boolean test of the outputs, the honest outputs and the outputs of the dealer pass it with probabilities within the same bound.
- `dkgSecurityPreservation` also assumes at least two operators.
  A forger with at most `q` hash calls, `r` requests and `s` top requests wins with probability at most the win of the named forger `dkgReduction` against the trusted dealer, plus `dkgPreservationError`, one AES-128 PRF advantage and the binding term of `topBindingGame`.
  `dkgReduction` makes at most `q + dkgOverhead + s * topRequestCalls` hash calls and `r + dkgRequestOverhead` requests.

The properties come from the papers.
The tree claims are the ideal process with unanimous abort of Goldwasser and Lindell ([ePrint 2002/040](https://eprint.iacr.org/2002/040), Definitions 3 and 7), with the simulator of Goyal and Song, Theorem 2, in game form.
`dkgSecurityPreservation` adapts Definition 8 of Gurkan and others ([ePrint 2021/005](https://eprint.iacr.org/2021/005)) to threshold signing with top sessions and a static coalition.
Its docstring names each adaptation.

At 16-of-31, `topRequestCalls` is about `2^34`.
Take `q <= 2^80` and `r + s <= 2^50`, and assume a field of `2^128` elements, at most `2^17` ceremonies, at most 30,208 batches in each ceremony and a check error of at most `2^-120` for each batch.
Then `dkgPreservationError` is below `2^-80`.

## The generic framework

A program of the MPC is a list of instructions (`Mpc/Program.lean`), and one executor runs it in a real run or in an emulated run.
The emulated run has the same instructions on the keys of the emulation, and at `open` it moves the term that the coalition lacks by the shift of the batch.
This is the simulator of the output phase of Goyal and Song, Theorem 2.
The contract of each instruction (`Proofs/Mpc/Contracts.lean`) says that the real run and the emulated run keep the relation of the two runs, with an error.
The generic theorem `Frame.emulates_of_contracts` gives the claim for each list that the symbolic state allows, with the sum of the errors.
The tree generation is one value `treeGenProgram` of this type, so each theorem applies a generic claim to it.

| Instruction | Protocol step | Error of its contract |
| --- | --- | --- |
| `input` | The sharing of the PRF values of a block, a `Rand` with chosen input (CDI05) | `0` |
| `and` | One AND layer by `F_mult` (Goyal and Song, Protocol 19, step 3) | `0` |
| `out` | The output sharing of the selected circuits | `0` |
| `rerand` | `Rerand` of the output sharing (BBY23, Section 4.3) | `0` |
| `check` | `F_multVerify` (Goyal and Song, Protocols 13 to 15), with the comparison of the views (CGH+18, Protocol 3.3) before the check (BGIN20, Section 4.2) | A wrong tuple that passes, and two views with one value under the weights |
| `open` | `OpenRep` of the output sharing (MPClan, App. B) | `0` |
| `public` | A public step with calls of `H` and no coin | `0` |

## What is not proved

- The coalition is static, as Goyal and Song prove.
  No theorem covers adaptive corruption of the system with the DKG.
- The rounds are synchronous, the channels are private, the adversary is rushing, and each vote uses an assumed broadcast channel.
- No theorem bounds a forgery in the world with the fixed `Th`.
  A bound there needs the random-oracle heuristic, so no theorem states that the system with the DKG is unforgeable.
- The binding term of `dkgSecurityPreservation` has no bound, because the commitments are in the table of `Th`.
- The PRF advantage of AES-128 is a named term with no number.
- The claims hold for at most 32 operators, and `dkgSecurityPreservation` for at least two.
- The fixed error is linear in the count of the ceremonies.
- No theorem pins the four assumptions of the number `2^-80`.
- No theorem shows that the row circuits of the Rust code compute the rows.
- The Rust code does not follow the `check` of the Lean protocol.
- No theorem states that the Lean model and the Rust code compute the same values.
