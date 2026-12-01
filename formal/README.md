# formal

This folder holds the Lean 4 model and the security proofs of threshold leanXMSS.
Both sides build on leanXMSS of EthLib, and the DKG runs on the types of the signing side.
Four of the five theorems are proved.
`dkgSecurityPreservation` proves its three cost clauses, and it proves its win bound from the open hop `TypedSharedStep`.
[ThresholdLeanXmss/README.md](./ThresholdLeanXmss/README.md) states each theorem with its scope, its sources and what it does not prove.

## The theorems

The two signing theorems are about full-tree signing with the trusted dealer `Tsig.dealerKeyGen`.
The forgery theorem bounds `Tsig.game` in the random-permutation model.
The three DKG theorems are for a static coalition, fixed for the life of the keys, and for at most 32 operators.
They are in the random-oracle model on bytes of EthLib, with the fixed function `Th` on the inputs that the MPC evaluates (`thCache Th`).
`dkgSecurityPreservation` compares the game with the real DKG, `dkgGame`, with `Tsig.game` run by the named forger `dkgReduction`.
`dkgCompleteness` compares the honest DKG outputs with the outputs of `Tsig.dealerKeyGen`.
`dkgCorrectness` compares each honest tree output before its vote with the tree that the signing side builds on the seeds and the parameter of the game.

| Theorem | File | Model | State |
| --- | --- | --- | --- |
| `ThresholdLeanXmss.stronglyUnforgeable` | `ThresholdLeanXmss/Proofs/Unforgeability.lean` | `Tsig.game` with `Tsig.dealerKeyGen`, random-permutation model, adaptive corruption, 127 bits | Proved |
| `ThresholdLeanXmss.signingCorrectness` | `ThresholdLeanXmss/Proofs/Correctness.lean` | Every fixed hash and dealer state, and the random-oracle model on bytes for the failure bound | Proved |
| `ThresholdLeanXmss.Dkg.dkgSecurityPreservation` | `ThresholdLeanXmssDkg/Proofs/SecurityPreservation/Theorem.lean` | `dkgGame` against `Tsig.game` for `dkgReduction`, byte oracle with the table of `Th`, static coalition, `n <= 32` | Cost clauses proved, win bound from `TypedSharedStep` |
| `ThresholdLeanXmss.Dkg.dkgCorrectness` | `ThresholdLeanXmssDkg/Proofs/Correctness/Theorem.lean` | `dkgTreeGame`, byte oracle with the table of `Th`, static coalition, `n <= 32` | Proved |
| `ThresholdLeanXmss.Dkg.dkgCompleteness` | `ThresholdLeanXmssDkg/Proofs/Completeness/Theorem.lean` | The honest DKG against `Tsig.dealerKeyGen`, byte oracle with the table of `Th`, `n <= 32` | Proved |

The statements of the three DKG theorems are in `ThresholdLeanXmssDkg/Proofs/SecurityPreservation.lean`, `Correctness.lean` and `Completeness.lean` of the same folder.
They also assume that the circuits of the DKG compute the fixed `Th` (`CircuitsCompute`).
[statement.tex](./statement.tex) is a short guide to the claims.
[doc/model.md](./doc/model.md) has the model of the DKG claims, and [doc/differences.md](./doc/differences.md) has each difference to the sources.

## The state of `dkgSecurityPreservation`

The theorem has four clauses.
The first three bound the cost of `dkgReduction`, and they do not need the hop.
The proof of the win bound runs in a world where each setup hash has its own typed oracle, and a proved transport moves the claim to the byte oracle.

| Part | Lean | State |
| --- | --- | --- |
| The joint cost of the forger, hash calls and round-2 requests together, at most `q + dkgOverhead` | `typedWorld_jointCostPreserved` | Proved |
| The hash cost of the forger, at most `q + dkgOverhead` | `typedWorld_hashCost` | Proved |
| The request cost of the forger, at most `r + (t - 1)` | `reductionIn_request_le` | Proved |
| Twelve hops of the chain, with the hop to the forger | `tableHop` and eleven more | Proved |
| The hop `TypedSharedStep`, in which one real run of a tree becomes an emulated run | The premise of the theorem | Open |
| The win bound from the hops, with the typed oracle | `typedWinBound` | Proved |
| The same win bound for each adversary of joint budget `q`, from the hop `SharedStep` at the joint budget | `accepts_dkgGame_le_of_sharedStep` | Proved |
| The transport from the typed oracle to the byte oracle | `dkgSecurityPreservation_of_typed` | Proved |

`TypedSharedStep` is the hop `SharedStepHash` in the world with the typed oracle, for the hash budget, at the fixed error `privacyStepError`.
The hop at the hash budget implies the hop `SharedStep` at the joint budget (`SharedStepHash.sharedStep`).
The win bound is a target until the hop has a proof, so a proof can change it.
The error `dkgError` is the sum of the errors of the 13 hops, and [doc/model.md](./doc/model.md), Section 4, lists the hops.

## Map of the claims

<!-- Update this map when a theorem changes or a claim is proved. -->

Green is proved in this tree, orange is stated with a target bound, and grey is an assumption.
A dashed box has no Lean statement.

```mermaid
flowchart TB
  classDef proved fill:#d4edda,stroke:#2e7d32,color:#000
  classDef target fill:#ffe0b2,stroke:#e65100,color:#000
  classDef assumed fill:#e9ecef,stroke:#6c757d,color:#000
  classDef remark fill:#ffffff,stroke:#6c757d,stroke-dasharray:5 5,color:#000

  subgraph SIG["Full-tree signing with the trusted dealer, on EthLib"]
    SUF["stronglyUnforgeable<br/>Tsig.game, random-permutation model,<br/>adaptive corruption, 127 bits,<br/>n = 2t - 1 at most 32, at most 2^64 requests"]:::proved
    SCOR["signingCorrectness<br/>every fixed hash and dealer state,<br/>failure bound in the random-oracle model"]:::proved
  end

  subgraph DKG["DKG on EthLib, static coalition, byte oracle with the table of Th, n at most 32"]
    DSEC["dkgSecurityPreservation<br/>dkgGame to Tsig.game for dkgReduction,<br/>cost clauses proved"]:::target
    DCOR["dkgCorrectness<br/>dkgTreeGame"]:::proved
    DCOMP["dkgCompleteness<br/>honest DKG near Tsig.dealerKeyGen"]:::proved
  end

  STEP["TypedSharedStep<br/>one real run of a tree becomes an emulated run,<br/>typed oracle, hash budget"]:::assumed
  E2E["Bound of dkgGame<br/>the end-to-end remark of statement.tex"]:::remark
  DELTA["A bound of Tsig.game for dkgReduction,<br/>byte oracle with the table of Th"]:::assumed
  HEUR["Random-oracle heuristic for Th"]:::assumed
  RPM["Step from the random-permutation model<br/>to the byte oracle for Tsig.game"]:::remark
  PRUNED["Signing with the pruned keys of the Rust code"]:::remark
  RULES["Deployment contract<br/>the 4 rules of statement.tex"]:::assumed

  style SIG fill:none,stroke:#999999
  style DKG fill:none,stroke:#999999

  DSEC -->|premise of the win bound| STEP
  E2E --> DSEC
  E2E -->|premise| STEP
  E2E -->|premise| DELTA
  DELTA -.->|no theorem| HEUR
  HEUR -.-> RPM
  RPM -.->|no theorem| SUF
  PRUNED -.->|no theorem| SUF
  DSEC -->|rules are code of the game| RULES
  SUF -->|rules 1 and 4| RULES
```

The top dashed box is the end-to-end bound of `dkgGame`.
Let `d` bound the success of `dkgReduction` in `Tsig.game`, on the byte oracle with the table of `Th`.
If `TypedSharedStep` holds, the bound of `dkgGame` is `d` plus `dkgError` plus the PRF advantage.
No theorem gives such a `d`, and no small `d` holds for each query-bounded adversary with a fixed `Th`.
To take the bound of `stronglyUnforgeable` for `d` needs the random-oracle heuristic for `Th` and a step from the random-permutation model to the byte oracle, and neither is a theorem.

## Files

| File | Content |
| --- | --- |
| [ThresholdLeanXmss.lean](./ThresholdLeanXmss.lean), [ThresholdLeanXmss/](./ThresholdLeanXmss/) | The signing scheme with the trusted dealer on EthLib types, Lake library `ThresholdLeanXmss` |
| [ThresholdLeanXmss/Proofs/](./ThresholdLeanXmss/Proofs/) | The game, the two signing claims and their proofs, Lake library `ThresholdLeanXmssProofs` |
| [ThresholdLeanXmssDkg.lean](./ThresholdLeanXmssDkg.lean), [ThresholdLeanXmssDkg/](./ThresholdLeanXmssDkg/) | The DKG on the signing types, with the hash calls and their byte layouts, the network, the MPC, the ceremonies and the votes, Lake library `ThresholdLeanXmssDkg` |
| [ThresholdLeanXmssDkg/Proofs/](./ThresholdLeanXmssDkg/Proofs/) | The oracle model, the games, `dkgReduction`, the three DKG claims and their proofs, Lake library `ThresholdLeanXmssDkgProofs` |
| [ThresholdLeanXmssTest/](./ThresholdLeanXmssTest/) | The controls of the claims and the test vectors from the Rust code |
| [statement.tex](./statement.tex) | The guide to the claims |
| [doc/model.md](./doc/model.md) | The model of the DKG claims |
| [doc/differences.md](./doc/differences.md) | Each difference to GS20, PRAWNS, the note, leanXMSS and Gurkan and others |

The library code imports no proof.
The signing side imports nothing of the DKG side, and the DKG side imports the signing side.
No library imports `ThresholdLeanXmssTest`.

## Build

```sh
cd formal
lake build                        # the four default libraries
lake build ThresholdLeanXmssTest  # the controls and the test vectors
```

CI also checks that the five theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
