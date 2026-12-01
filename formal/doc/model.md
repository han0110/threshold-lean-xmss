# The game model

This file describes the model of the five claims.
All five claims are on leanXMSS of EthLib, and the DKG runs on the types of the signing side.
This file gives the model of the three DKG claims, and [ThresholdLeanXmss/README.md](../ThresholdLeanXmss/README.md) gives the model of the two signing claims.
`stronglyUnforgeable` is in the random-permutation model.
`signingCorrectness` proves the verification for each fixed hash, and it bounds the failure in the random-oracle model on bytes.
Each claim is a game with a fixed error expression.
No claim uses a simulation definition or a composition theorem.
The two signing claims, `dkgCorrectness` and `dkgCompleteness` are proved in this tree.
The theorem `dkgSecurityPreservation` proves its three cost clauses, and it takes the open hop `TypedSharedStep` as the premise of its win bound.

[statement.tex](../statement.tex) has the tables of the claims, of their models, preconditions and trivial cases (Section 1 and Section 3.2), of the state of each bound (the first table and Section 3.2), and of the error terms with their Lean names (Appendix B).
The adaptations of the published definitions are in [differences.md](./differences.md), Table B.3, and in the doc comment of each claim.

## 1. The oracle model and the place of the heuristic

`ThresholdLeanXmssDkg/Proofs/Model.lean` has the model of the three DKG claims.
It is the random-oracle model on bytes of EthLib from the table `thCache Th`.
In it, $H$ is the fixed function $\mathrm{Th}$ on the inputs that the MPC evaluates (`MpcInput`), and a lazy random oracle on each other input.
The inputs that the MPC evaluates are the chain steps and the commitment $c_e$.
`accepts cache game` is the probability that a game outputs true when its hash oracles are lazy from `cache`.
The signing side uses the same table through `model Th`, which is `Tsig.romFrom (thCache Th)`.
Each hash of the DKG is one query to the byte oracle (`romHash`).
Each setup hash starts with its own tag block (`setupTags`) and has a byte layout of `ThresholdLeanXmssDkg/Layouts.lean`, which models domain-separated hashing (Bellare, Davis and Günther, EUROCRYPT 2020).
The PRG is AES-128 under a hash of the key.

Each theorem of the setup has the premise `CircuitsCompute C circuits Th`, and it is stated for each `Th` and for each PRF `aes` that takes the place of AES-128.
The MPC evaluates $\mathrm{Th}$ by a circuit, and a random oracle has no circuit.
So the claims of the setup need the fixed $\mathrm{Th}$.

The proofs run in a second model, in which each setup hash has its own typed oracle (`typedHash`, `DkgSpec`).
Each constructor of `SetupQuery` is one domain of that oracle, and the hashes of the signing stay on the byte oracle.
`Transport.lean` sends a byte query at `setupBytes q` to the typed cell of `q`, and each other byte query to the byte oracle.
It proves that the lazy typed model of a routed computation is the lazy byte model of the computation.
`dkgSecurityPreservation_of_typed`, `dkgCorrectness_of_typed` and `dkgCompleteness_of_typed` move each claim from the typed model to the byte oracle.

`dkgSecurityPreservation` names its reduction, the forger `dkgReduction` of `Reduction.lean`.
It reads `aes` and no other part of the hash model.
It runs the adversary and plays the honest operators, with the coalition keys from `corrupt` and an own table for the setup inputs of $H$ (`byteCall`).
Each other hash call goes to the signing game.
Its openings are shifted, and outside the bad events of consistency and soundness they give the outputs of the dealer.
It sends the tree requests to the dealer.
A reviewer reads its code to see that it simulates the honest operators and makes no search for a secret.

Its emulated operators make no randomizer search.
They take the randomizer of the top signature from the answer of `tree b` and get the codeword from one hash.

The forger forwards a signing request when the emulated operator holds keys, a top tree and an output of the bottom tree.
It runs the forger of the adversary when an honest operator holds a top tree and outputs `idleForgery` if not.

The claim names the forger because $\mathrm{Th}$ is fixed and an adversary has no bound on its computation.
A search on $\mathrm{Th}$ costs no call, so a claim that some forger exists is empty.

With the named forger, the claim says that the real setup gives an adversary no more than `Tsig.game` gives `dkgReduction`, up to the stated errors `dkgError` and `streamAdvantage`.
It is a relative claim and no bound on a forgery.
[statement.tex](../statement.tex), Section 3.2, lists what a reader checks in its code.

The code of the forger differs from the game in five points.
Each point is an obligation of the proof, and it needs a coupling or a bad event with a bound.

| Point | Difference |
| --- | --- |
| The key of `forge` | The forger gives `forge` the public key and the top tree of the dealer, not those of the first honest holder of a top tree. |
| A failed search of the dealer | `tree b` gives no tree and the forger runs no tree run, but the state of the dealer game changed. |
| An early tree request | The forger asks `tree b` also when no run is allowed, so the dealer builds that bottom tree earlier than the game does. |
| No randomizer search | The emulated operators of a bottom run make no randomizer search. They take the result of the dealer. |
| A wrong emulated output | A signing request to an emulated operator with an output of the bottom tree goes to the dealer, also when that emulated output is wrong. |

The seed vote of the forger also differs.
Each emulated operator with keys votes on the parameter of the public key of the dealer.
The votes agree unless an emulated operator ends the seed generation with another parameter.

- The chain of hops covers all five points, on the condition that `TypedSharedStep` holds at `privacyStepError` (Section 4).
- For the second point, the bound must cover the first divergence that the adversary can see.
- For the fourth point, take the same public parameter and the same hash oracle, and outputs of the first ceremony that are those of the dealer.
- Then the result of the dealer is the result that the search of the game gives.

Let $\delta$ bound the probability that `dkgReduction` of an adversary $A$ wins `Tsig.game` in `model Th`, with the fixed $\mathrm{Th}$.
Then `dkgSecurityPreservation` gives a bound of `dkgGame`, under `TypedSharedStep`.

$$\Pr[A \text{ wins } \mathsf{dkgGame}] \le \delta + \mathsf{dkgError}(q) + \mathsf{streamAdvantage}$$

No theorem gives such a $\delta$.
No small $\delta$ holds for each query-bounded adversary with a fixed $\mathrm{Th}$, because a search on $\mathrm{Th}$ costs no call.
`stronglyUnforgeable` bounds the same game `Tsig.game` with the same dealer, in the random-permutation model.
To take its bound for $\delta$ needs the random-oracle heuristic for $\mathrm{Th}$, for an adversary that makes no search on $\mathrm{Th}$.
It also needs a step from the random-permutation model to the byte oracle for `Tsig.game`.
No theorem gives these steps, so no theorem joins `dkgSecurityPreservation` and `stronglyUnforgeable`.

## 2. The game with the real setup

`dkgGame` (`ThresholdLeanXmssDkg/Proofs/Game.lean`) is the signing game adapted from PRAWNS, Figure 3, with the real setup in the place of `Tsig.dealerKeyGen`.

| Point | Model |
| --- | --- |
| The adversary | One `Adversary` with one state plays a static coalition `D` of fewer than $t$ operators. `net` plays the corrupt operators in each run on the network. `forge` is the forger of the signing phase. It reads and writes the state of `net` by `StateSpec`. |
| The setup | The seed generation, the top tree and each bottom tree run as the real protocols on the network (`executePhase`, `treeRun`). No functionality is on the real side. One vote round on a broadcast channel follows the seed generation and each run of a tree (`voteRound`). |
| The inputs | The code of the game makes the inputs of each run from the outputs of the earlier runs. Each operator runs `newTree` on its own keys and its own top tree (`treeProgram`). After each phase an honest operator keeps only its keys and its tree outputs. |
| An abort | Each honest operator keeps its own keys and the first output of its own runs of each tree (`OperatorState`), after the vote of that run. A run of the top tree needs local keys, and a run of a bottom tree also needs a local top tree. The vote is the agreement step. Each operator keeps its output of a run only if all votes are one hash that is not `abort` (`decision`, `committed`). So each honest operator keeps its own output of the run, or each one discards it. Each corrupt receiver sees the vote of each honest operator, also in a run that the vote discards. A veto of a run leaves the outputs of earlier runs in place. |
| The votes | The seed vote hashes $P$, the vote of the top tree hashes its leaves and its root, and the vote of bottom tree $b$ hashes $b$, the rows, the commitments, the root and the top signature (`voteSeedBytes`, `voteTopBytes`, `voteBottomBytes`). |
| The runs of a tree | The top tree runs at most `runLimit` times, while an honest operator has no top tree. The adversary asks for each run of a bottom tree by `tree b`. A bottom tree runs at most `runLimit` times, and the first signing request on it ends its runs (`mayRun`). |
| The signing phase | The public key and the top tree are those of the first honest operator that holds a top tree (`topHolder`). With no such operator, the adversary does not win. `corrupt` gives nothing, because the coalition is corrupt from the start. Each honest operator answers `round1` and `round2` only with its own keys and trees (`heldAnswer`). |
| The win | `checkHeld` tests the forgery on the keys of each operator, $F$ on the seeds of the game and the first held output of each bottom tree. A verified forgery wins when the coalition and the round-2 releases at its key are fewer than $t$, or when it differs from the honest signature of the first held bottom tree. |
| The count | The budget $q$ counts the own hash calls of the adversary (`HashBounded`). The honest operators call $H$ with no count. The adversary has no bound on its computation. |

`HashBounded A q` asks for three numbers `start`, `step` and `forge`, with `start + gameRounds * step + forge ≤ q`.
The start of `net` makes at most `start` hash calls, each round of `net` at most `step`, and `forge` at most `forge`, on every path.
`gameRounds` is the most rounds of one game with its vote rounds, namely `setupRounds + (1 + runLimit * (1 + 2 ^ LAYER_HEIGHT) * (treeFuel + 1))`.
`RequestBounded A r` asks that `forge` makes at most `r` requests to the operators on every path.
`JointBounded A q` is `HashBounded` with each round-2 request of `forge` also charged.

`dkgTreeGame` runs the same game with a monitor.
Its output is a flag.
The flag holds when two honest operators hold inconsistent seeds after the seed generation (`seedsDiffer`), or when an honest operator ends a run of a tree with an output that is not the tree of the signing side on the seeds and the parameter of the game (`wrongOutput`).
Both tests take the outputs before the vote.
The flag also holds when one honest operator keeps the output of the seed generation or of a run after its vote and another keeps none (`split`).
The vote excludes this event on each path.
A common abort alone sets no flag.

## 3. The honest run and the dealer

`honestDkg b` runs the seed generation and then at most `runLimit` runs of the top tree and at most `runLimit` runs of bottom tree `b`, with no corrupt operator and an adversary that sends nothing.
The runs of a tree stop when each operator holds an output of it.
`dealerDkg b` runs `Tsig.dealerKeyGen` and gives bottom tree `b` of its trees to each operator.
Both give `SetupOutputs`, the keys, the top tree and bottom tree `b` of each operator.
`dkgCompleteness` bounds the probability that an operator of `honestDkg b` holds no such output, and the statistical distance of the two output laws.
It has no adversary and no budget, and it adds no PRF advantage.

## 4. The state of the bounds

The theorem `dkgCorrectness` proves the bound `dkgCorrectnessError` plus `streamAdvantage` of `dkgTreeGame` for the whole game.
The three cost clauses of `dkgSecurityPreservation` are proved with no hop.
No proof accounts for the whole game for the bound of `dkgSecurityPreservation` on the win probability yet.

The proof of the win bound is a chain of 13 hops in the typed model (`ThresholdLeanXmssDkg/Proofs/SecurityPreservation/Shared/HopsGlue.lean`).
Twelve hops are theorems.
The theorem `typedWinBound` gives the win bound in the typed model from the open hop `TypedSharedStep`, and the transport gives it on the byte oracle.
The theorem `dkgSecurityPreservation` takes the same hop as the premise of its win bound.
Under the hop `SharedStep` at the joint budget, `accepts_dkgGame_le_of_sharedStep` gives the same win bound for each adversary of joint budget `q` (`JointBounded`).
The hop at the hash budget implies the hop at the joint budget (`SharedStepHash.sharedStep`).

| Hop | Content | State |
| --- | --- | --- |
| `MonitorErase` | The stream-key event of the signing game is at most as likely as the one of the game with the monitor. | Proved |
| `UsedHitHop` | The bound `setupHybridError` of the stream-key event of the game with the monitor, in the world with the joint keys. | Proved |
| `SharedStart` | The records and the log of the shared event change no result of the real game. | Proved |
| `SharedBadBound` | The bound of the shared event in the real game, with one check term for each batch of each run. | Proved |
| `SharedRefDealer` | With no flag, each kept output is the output of `referenceTree`. | Proved |
| `SharedSeedBound`, `SharedSeedReal`, `SharedSeedIdeal` | The budget, the real end and the ideal end of the seed generation claim, with the shared event. | Proved |
| `SharedSearch` | The skip of a run of a bottom tree after a failed search of the dealer costs at most `2 ^ LAYER_HEIGHT * searchFailure`. | Proved |
| `SharedHit` | The bound of a first hit, one time, in the game with no emulated run. | Proved |
| `TypedSharedStep` | The next real run of a tree becomes an emulated run, at the cost `privacyStepError`. It is `SharedStepHash` in the typed model, for the hash budget. | Open |
| `SharedEnd` | The records and the log change no result in the last game. | Proved |
| `TableHop` | The game with each run emulated wins at most as often as the forger wins `Tsig.game`. | Proved |

- The error `dkgError` is the sum of the errors of the 13 hops.
  So it is the error of this proof and no tight bound.
- Its first parts are `dkgCorrectnessError` and one more hash error of the seed generation.
- Its other parts are one failed search of the dealer for each bottom tree and the two privacy terms.
- It grows with the third power of the run limit, through the PRSS setup term of `dkgCorrectnessError`.
- The privacy term `privacyStepError` belongs to the open hop, so a proof can change it.
- Its last term is four times `copyError`, and it is quadratic in the budget $q$.

## 5. What the model does not cover

| Point | Effect |
| --- | --- |
| Adaptive corruption during or after the setup | The coalition of `dkgGame` is static. No claim covers adaptive corruption of the system with the real setup, and the erasure of the state does not give it. |
| A random-oracle $\mathrm{Th}$ in the setup | The claims of the setup fix $\mathrm{Th}$. The step to a lazy $\mathrm{Th}$ is the heuristic of Section 1. |
| A signing request during a run of a tree | Each run is atomic. |
| More than `runLimit` runs of a tree | The game stops the runs at `runLimit`. |
| More than 32 operators | The three claims of the setup need `n <= 32`. |
| Concurrent runs or batches | The model has no concurrent run and no concurrent batch. The implementation runs batches concurrently. |
| Liveness | A corrupt operator can stop each run. `dkgCompleteness` has no corrupt operator. |
| The Rust code | No theorem connects the Rust proof of concept to the model. |
| The random-permutation model | Only `stronglyUnforgeable` is in it. The claims of the setup fix $\mathrm{Th}$. |

## 6. The model and the preconditions of each claim

`accepts (thCache Th)` answers $H$ with the fixed function $\mathrm{Th}$ on the inputs that the MPC evaluates, and every other input of $H$ with a lazy random oracle.
A coalition has at most $t - 1$ operators (`Committee.Coalition`), and the empty coalition is one of them.

| Claim | Model | Preconditions | Trivial cases |
| --- | --- | --- | --- |
| `stronglyUnforgeable` | random-permutation model of EthLib (`randomPermutationModel`) | `n <= 32`, own permutation calls at most `q`, operator requests at most `r <= 2^64` | none |
| `signingCorrectness` | each fixed hash, and the random-oracle model on bytes of EthLib for the failure bound | none, for each quorum, key and message, and a cache with no trial input for the failure bound | none |
| `dkgSecurityPreservation` | `accepts (thCache Th)`, and `Tsig.game` in `model Th` | `CircuitsCompute C circuits Th`, `n <= 32`, `0 < batchSize`. Each cost clause takes the joint budget `q`, the hash budget `q` or the request budget `r`. The win bound takes the hash budget `q` and `TypedSharedStep` | vacuous at `batchSize = 0` and at `n > 32`, and `A` never wins at `runLimit = 0`, because no top tree exists |
| `dkgCorrectness` | `accepts (thCache Th)` | `CircuitsCompute C circuits Th`, `n <= 32`, `0 < batchSize`, `0 < runLimit`, hash budget `q` of the adversary | vacuous at `batchSize = 0`, at `runLimit = 0` and at `n > 32` |
| `dkgCompleteness` | lazy from `thCache Th`, no corrupt operator | `CircuitsCompute C circuits Th`, `n <= 32`, `0 < batchSize`, `0 < runLimit` | vacuous at `batchSize = 0`, at `runLimit = 0` and at `n > 32` |

For a `Th` that the circuits do not compute, the three theorems of the setup say nothing.
A bound of `1` or more says nothing for the inequality on the probability.
The cost bounds of the reduction and the validity of an output signature stay meaningful.

## 7. Model

- There are $n = 2t - 1$ operators, synchronous rounds and private authenticated links (GS20, Section 3.1).
  At most $t - 1$ operators are corrupt.
- The setup also has a broadcast channel for one vote after the seed generation and after each whole run of a tree.
  So each honest operator keeps its own output of a run, or each honest operator discards it.
- The coalition of the setup is static, as in GS20 and in Gurkan and others.
  In `dkgGame` it is corrupt from the start and stays the same for the whole life of the keys.
  The adversary of `Tsig.game` corrupts adaptively, and a corruption gives only the keys of an operator (PRAWNS).
- Honest operators sign at most one message at each key over all quorums (the map `bound` of the signing log).
  The signing games enforce it.
  The PoC has the exchange of acknowledgements of `doc/sign.md` 4.1 for it, and a deployment must enforce it too.
- Messages carry values, not bytes.
  The model assumes that each encoding of the implementation is injective.
- $H$ is the byte oracle of EthLib, except $\mathrm{Th}$ on the inputs of the MPC.
  The PRG is AES-128 under a hash of the key.
  `dkgSecurityPreservation` and `dkgCorrectness` pay its multi-key PRF advantage.
- In the claims of the setup, the circuits compute the fixed $\mathrm{Th}$ (`CircuitsCompute`) on the chain steps and the commitment $c_e$.
  The gap between the table of $\mathrm{Th}$ and a lazy $H$ is the random-oracle heuristic for Keccak.
- A budget $q$ counts the hash calls of the adversary on every path of its program, for every answer of the oracles.
  The joint budget also charges each round-2 request.
  An adversary has no bound on its computation.
- Each bound is a fixed expression of $q$, of the committee and of the settings.
  The bounds of `dkgSecurityPreservation` and `dkgCorrectness` add the PRF advantage of `prgReduction` (`Streams.lean`).
  `dkgCompleteness` adds no PRF advantage.

The claims of the setup use the library `ThresholdLeanXmssDkg/`, which holds the hash calls with their byte layouts, the network, the MPC, the ceremonies and the votes, on the types of the signing side.
In `ThresholdLeanXmssDkg/Proofs/`, `Model.lean` holds the oracle model and `Game.lean` the adversary, its budgets and the games of the setup.
`Reduction.lean` holds the reduction of `dkgSecurityPreservation`, and `Bounds.lean` the error terms.
`SecurityPreservation.lean`, `Correctness.lean` and `Completeness.lean` state the three claims of the setup, each claim with its adaptations of the papers.
The signing claims are in `ThresholdLeanXmss/Proofs/Game.lean` and `ThresholdLeanXmss/Proofs/Correctness/Statement.lean`.
The experiment of `signingCorrectness` is `Tsig.honestRun`, not `Tsig.game`.

## 8. What no theorem states

- No theorem states a bound of `dkgGame` alone.
  It follows from `dkgSecurityPreservation` only with `TypedSharedStep` and a bound of `Tsig.game` for `dkgReduction` with the fixed $\mathrm{Th}$ (Section 1).
- No theorem fixes the basis or the bit encoding of the check field.
  The claims take every value of `Constants`.
  Its field `encode` gives `E` exactly $2^{128}$ elements, so `E` is isomorphic to $\mathrm{GF}(2^{128})$.
  No theorem states that the constants of the implementation are such a value.
- No theorem states security of the setup against adaptive corruption, connects the model to the Rust code, or puts the setup in the random-permutation model (Section 5).
