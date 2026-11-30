# formal

This folder holds the Lean 4 model and the security proofs of threshold leanXMSS.
The signing side builds on leanXMSS of EthLib.
The DKG side builds on an earlier copy of the scheme with the leanXMSS statement of leanVM.
Four of the five theorems are proved, and `dkgSecurityPreservation` is proved from the open hop `SharedStep`.
[ThresholdLeanXmss/README.md](./ThresholdLeanXmss/README.md) states each theorem with its scope, its sources and what it does not prove.

## The theorems

The two signing theorems are about full-tree signing with the trusted dealer `Tsig.dealerKeyGen` on EthLib types.
The forgery theorem bounds `Tsig.game` in the random-permutation model.
The three DKG theorems are about the earlier scheme.
`dkgSecurityPreservation` compares `dkgTsigGame` with the earlier `tsigGame` run by the named `dkgReduction`.
Both games run in `world` with the fixed `Th` and AES, for a coalition fixed for the life of the keys.
Its cost bound is proved, and its win bound needs `SharedStep`.
`dkgCompleteness` compares the honest DKG outputs with the earlier dealer `dealerDkg`, and `dkgCorrectness` is about the earlier `dkgTreeGame`.
No theorem relates the earlier `tsigGame` to `Tsig.game`, or the earlier dealer to `Tsig.dealerKeyGen`.

| Theorem | File | Model | State |
| --- | --- | --- | --- |
| `ThresholdLeanXmss.stronglyUnforgeable` | `ThresholdLeanXmss/Proofs/Unforgeability.lean` | `Tsig.game` with `Tsig.dealerKeyGen`, random-permutation model, adaptive corruption, 126 bits | Proved |
| `ThresholdLeanXmss.signingCorrectness` | `ThresholdLeanXmss/Proofs/Correctness.lean` | Every fixed hash and dealer state, and the random-oracle model on bytes for the failure bound | Proved |
| `ThresholdLeanXmssSecurity.dkgSecurityPreservation` | `ThresholdLeanXmssDkg/Proofs/SecurityPreservation.lean` | `dkgTsigGame` against the earlier `tsigGame` for `dkgReduction`, fixed `Th`, static coalition | Cost bound proved, win bound from `SharedStep` |
| `ThresholdLeanXmssSecurity.dkgCorrectness` | `ThresholdLeanXmssDkg/Proofs/Correctness.lean` | The earlier `dkgTreeGame`, fixed `Th`, static coalition | Proved |
| `ThresholdLeanXmssSecurity.dkgCompleteness` | `ThresholdLeanXmssDkg/Proofs/Completeness.lean` | The honest DKG against the earlier dealer `dealerDkg`, fixed `Th` | Proved |

The three DKG theorems also assume that the circuits of the DKG compute the fixed `Th` (`CircuitsCompute`).
[statement.tex](./statement.tex) is a short guide to the claims.
[doc/model.md](./doc/model.md) has the model of the DKG claims, and [doc/differences.md](./doc/differences.md) has each difference to the sources.

## The state of `dkgSecurityPreservation`

| Part | Lean | State |
| --- | --- | --- |
| The cost bound of the forger | `dkgReduction_cost` | Proved |
| Twelve hops of the chain, with the hop to the forger | `tableHop` and eleven more | Proved |
| The hop `SharedStep`, in which one real run of a tree becomes an emulated run | None | Open |
| The theorem from `SharedStep` | `dkgSecurityPreservation_of_leaves` | Proved |

The win bound is a target until `SharedStep` has a proof, so a proof can change it.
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
    SUF["stronglyUnforgeable<br/>Tsig.game, random-permutation model,<br/>adaptive corruption, 126 bits,<br/>n = 2t - 1 at most 32, at most 2^64 requests"]:::proved
    SCOR["signingCorrectness<br/>every fixed hash and dealer state,<br/>failure bound in the random-oracle model"]:::proved
  end

  subgraph DKG["DKG on the earlier scheme, static coalition, fixed Th"]
    DSEC["dkgSecurityPreservation<br/>dkgTsigGame to the earlier tsigGame<br/>for dkgReduction, both in world"]:::target
    DCOR["dkgCorrectness<br/>the earlier dkgTreeGame"]:::proved
    DCOMP["dkgCompleteness<br/>honestDkg near the earlier dealerDkg"]:::proved
  end

  STEP["SharedStep<br/>one real run of a tree becomes an emulated run"]:::assumed
  E2E["Bound of dkgTsigGame<br/>the end-to-end remark of statement.tex"]:::remark
  DELTA["A bound of the earlier tsigGame in world<br/>for dkgReduction, with the fixed Th"]:::assumed
  HEUR["Random-oracle heuristic for Th"]:::assumed
  GAME["Game comparison<br/>the earlier tsigGame to Tsig.game"]:::remark
  DEALER["Dealer comparison<br/>the earlier dealerDkg to Tsig.dealerKeyGen"]:::remark
  PRUNED["Signing with the pruned keys of the Rust code"]:::remark
  RULES["Deployment contract<br/>the 4 rules of statement.tex"]:::assumed

  style SIG fill:none,stroke:#999999
  style DKG fill:none,stroke:#999999

  DSEC -->|premise| STEP
  E2E --> DSEC
  E2E -->|premise| STEP
  E2E -->|premise| DELTA
  DELTA -.->|no theorem| HEUR
  HEUR -.-> GAME
  GAME -.->|no theorem| SUF
  DCOMP -.->|no theorem| DEALER
  DEALER -.->|no theorem| SUF
  PRUNED -.->|no theorem| SUF
  DSEC -->|rules are code of the game| RULES
  SUF -->|rules 1 and 4| RULES
```

The top dashed box is the end-to-end bound of `dkgTsigGame`.
Let `d` bound the success of `dkgReduction` in the earlier `tsigGame`, in `world` with the fixed `Th`.
If `SharedStep` holds, the bound of `dkgTsigGame` is `d` plus `dkgError` plus the PRF advantage.
No theorem gives such a `d`, and no small `d` holds for each query-bounded adversary with a fixed `Th`.
To take the bound of `stronglyUnforgeable` for `d` needs the random-oracle heuristic for `Th` and the game comparison, and neither is a theorem.
The dealer comparison is a separate missing result.

## Files

| File | Content |
| --- | --- |
| [ThresholdLeanXmss.lean](./ThresholdLeanXmss.lean), [ThresholdLeanXmss/](./ThresholdLeanXmss/) | The signing scheme with the trusted dealer on EthLib types, Lake library `ThresholdLeanXmss` |
| [ThresholdLeanXmss/Proofs/](./ThresholdLeanXmss/Proofs/) | The game, the two signing claims and their proofs, Lake library `ThresholdLeanXmssProofs` |
| [ThresholdLeanXmssTest/](./ThresholdLeanXmssTest/) | The controls of the signing claims and the test vectors from the Rust code |
| [ThresholdLeanXmssDkg.lean](./ThresholdLeanXmssDkg.lean), [ThresholdLeanXmssDkg/Scheme.lean](./ThresholdLeanXmssDkg/Scheme.lean) | The earlier scheme with the DKG, the oracles, the network and its dealer, Lake library `ThresholdLeanXmssDkg` |
| [ThresholdLeanXmssDkg/Proofs/](./ThresholdLeanXmssDkg/Proofs/) | The games, `dkgReduction`, the three DKG claims and their proofs, Lake library `ThresholdLeanXmssDkgProofs` |
| [statement.tex](./statement.tex) | The guide to the claims |
| [doc/model.md](./doc/model.md) | The model of the DKG claims |
| [doc/differences.md](./doc/differences.md) | Each difference to GS20, PRAWNS, the note, leanXMSS and Gurkan and others |

## Build

```sh
cd formal
lake build                        # the four default libraries
lake build ThresholdLeanXmssTest  # the controls and the test vectors
```

CI also checks that the five theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, with one Lean process for each side.
