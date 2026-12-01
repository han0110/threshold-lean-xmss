module

public import ThresholdLeanXmssDkg.Proofs.Game

/-!
# Proofs: the error terms of the DKG claims

Each term is a fixed expression of the committee, the circuits, the settings, the run limit and
the hash budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

/-- The probability that all trials of one randomizer search miss the code, `(1 - |C| /
2^128)^(2^32)`. -/
def searchFailure : ℝ := (((2 ^ 128 - CODE_SIZE : ℕ) : ℝ) / 2 ^ 128) ^ MAX_RANDOMIZER_TRIALS

section

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The error terms of the setup -/

/-- The number `C(n, t - 1)` of terms of a committee. -/
def termCount (C : Committee) : ℕ := C.n.choose (C.t - 1)

/-- The hashes of two values of each term at each operator. -/
def termHashes (C : Committee) : ℕ := 2 * C.n * termCount C

/-- The checked batches of one run of a tree. -/
def treeBatches : Tree → ℕ
  | .top => (chunks settings.batchSize topJobs).length
  | .bottom b => (chunks settings.batchSize (bottomJobs b)).length +
      (chunks settings.batchSize (signJobs b (Vector.replicate V (digit 0)))).length

/-- The soundness error of one check with `d` coins and `R` halving steps (GS20, Lemmas 8 to 10),
with `q / |E|²` for each coin key that a counted call can hit. -/
def checkErrorOf (d R q : ℕ) : ℝ :=
  (d + 2 * (R + 1) : ℕ) / (Fintype.card E - 2 : ℝ) + ((R + 2) * q : ℕ) / (Fintype.card E : ℝ) ^ 2

/-- A bound on the probability that the coins of an honest check with `R` halving steps fail. -/
def coinFailure (R : ℕ) : ℝ :=
  (sliceBits : ℝ) / Fintype.card E + (R + 1 : ℕ) * (2 / Fintype.card E : ℝ) ^ challengeTries

/-- A bound on the probability that two of `k` coin keys collide. -/
def coinKeyCollision (k : ℕ) : ℝ := (k ^ 2 : ℕ) / 2 ^ 257

/-- A bound on the probability that an honest check of some batch of a tree aborts. -/
def treeAbortError (tree : Tree) : ℝ :=
  let batches := treeBatches settings tree
  let halvingCount := maxBatch circuits settings fun jobs => halvings (tupleCount jobs)
  batches * coinFailure (E := E) halvingCount + coinKeyCollision (batches * (halvingCount + 2))

/-- The honest points of `H` in the seed generation that a counted call must not hit. -/
def seedGenSecrets (C : Committee) : ℕ :=
  C.n * (1 + termCount C + C.n) + 1 + termCount C + C.n.choose 2 + C.n ^ 2

/-- The birthday bound of the counted calls and the honest points of the seed generation. -/
def seedGenHashError (C : Committee) (q : ℕ) : ℝ := ((q + seedGenSecrets C) ^ 2 : ℕ) / 2 ^ 256

/-- The honest points of `H` in a PRSS setup that a counted call must not hit. -/
def prssSetupSecrets (C : Committee) : ℕ :=
  C.n * (termCount C + C.n) + termCount C + C.n.choose 2 + C.n ^ 2

/-- The birthday bound of the counted calls and the honest points of a PRSS setup. -/
def prssSetupHashError (C : Committee) (q : ℕ) : ℝ := ((q + prssSetupSecrets C) ^ 2 : ℕ) / 2 ^ 256

/-- A bound on the probability that two derived keys of one kind are equal. -/
def derivedKeyCollision (C : Committee) : ℝ :=
  (termCount C ^ 2 + C.n.choose 2 ^ 2 : ℕ) / 2 ^ 256

/-- The PRSS keys of one setup, one for each term and one for each pair. -/
def prssKeyCount (C : Committee) : ℕ := termCount C + C.n.choose 2

/-- A bound on the probability that a counted call hits a hidden PRSS key or that two dealt keys are
equal. -/
def prssRandHashError (C : Committee) (q : ℕ) : ℝ := (prssKeyCount C *
    (q + prssKeyCount C) : ℕ) / 2 ^ 256

/-! ## The cost of the reduction -/

/-- The PRSS setups of a run of a tree. -/
def treeSetups : Tree → ℕ
  | .top => 1
  | .bottom _ => 2

/-- The points of the jobs of one run of a tree. -/
def treePoints : Tree → ℕ
  | .top => (topJobs.map (·.points.length)).sum
  | .bottom b => ((bottomJobs b).map (·.points.length)).sum + V

/-- An upper bound on the calls to `H` that `dkgReduction` forwards in one run of a tree. -/
def treeReductionCalls (C : Committee) : Tree → ℕ
  | .top => C.n * (2 * termCount C * treePoints .top + 2 ^ (LAYER_HEIGHT + 1) - 1)
  | .bottom b => C.n * (2 * termCount C * treePoints (.bottom b) + 2 ^ (LAYER_HEIGHT + 2) + 3 * V)

/-- An upper bound on the calls of `dkgReduction` beyond the calls of the adversary, for `runLimit`
runs of each tree. -/
def dkgOverhead (C : Committee) : ℕ :=
  runLimit * (treeReductionCalls C .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), treeReductionCalls C
      (.bottom b))

/-! ## The error of `DkgCorrectness` -/

/-- A bound on the probability that one of `n` new hash cells meets one of `k` earlier cells or
another new cell. -/
def splitRisk (k n : ℕ) : ℝ :=
  (((k + n : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) / (2 * 2 ^ 256)

/-- A bound on the probability that a coin key of a check of `count` tuples meets a cached key. -/
def soundHashError (count q : ℕ) : ℝ :=
  ((halvings count + 2) * (q + halvings count + 2) : ℕ) / 2 ^ 256

/-- An upper bound on the PRSS setups that a game tries, with the aborted tries. -/
def gameSetups : ℕ := runLimit * (1 + 2 * 2 ^ LAYER_HEIGHT)

/-- An upper bound on the checked batches of a game, with the aborted tries. -/
def gameBatches : ℕ :=
  runLimit * (treeBatches settings .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), treeBatches settings
      (.bottom b))

/-- An upper bound on the coin keys of the honest operators in a game. -/
def gameCoinKeys (C : Committee) : ℕ :=
  gameBatches settings runLimit * C.n * (maxBatch circuits settings (fun jobs => halvings
      (tupleCount jobs)) + 2)

/-- The history and digest cells of a game, of the adversary and of the honest operators. -/
def splitBudget (C : Committee) (q : ℕ) : ℕ := q + gameBatches settings runLimit * termHashes C

/-- The error of a collision of two echo hashes of the PRSS setups. -/
def echoError (C : Committee) (q : ℕ) : ℝ :=
  ((q + gameSetups runLimit * C.n ^ 2) ^ 2 : ℕ) / 2 ^ 257

/-- The error of a collision of two derived keys of the PRSS setups. -/
def reuseError (C : Committee) (q : ℕ) : ℝ :=
  ((q + gameSetups runLimit * C.n * (termCount C + C.n)) ^ 2 : ℕ) / 2 ^ 257

/-- The error of a PRSS setup of a run of `tree` that repeats the derivation input of a hidden key
of an earlier setup. -/
def freshError (C : Committee) (tree : Tree) : ℝ :=
  (treeSetups tree * prssKeyCount C * (gameSetups runLimit + treeSetups tree) : ℕ) / 2 ^ 256

/-- The error of a collision of two copy hashes. -/
def copyError (C : Committee) (q : ℕ) : ℝ := ((splitBudget settings runLimit C q) ^ 2 : ℕ) / 2 ^ 256

/-- The error of a collision of two history and digest cells. -/
def splitError (C : Committee) (q : ℕ) : ℝ := splitRisk 0 (splitBudget settings runLimit C q)

/-- The tuple counts of the batches of all ceremonies. -/
@[irreducible] def batchCounts : Finset ℕ :=
  Finset.univ.biUnion fun x : PublicParam × Fin (2 ^ LAYER_HEIGHT) × Vector (Fin CHAIN_LENGTH) V =>
    ((([topJobs, bottomJobs x.2.1, signJobs x.2.1 x.2.2].flatMap (chunks settings.batchSize)).map
      fun jobs => tupleCount (runCircuits circuits x.1 jobs)).toFinset)

/-- The error of the check of one batch of `count` tuples.
It has the soundness of the check, a coin key that meets a cached key, and the hiding of the
salted digests. -/
def batchCheckError (C : Committee) (q count : ℕ) : ℝ :=
  checkErrorOf (E := E) (coins count) (halvings count) (2 * q + 2 * gameCoinKeys circuits settings
      runLimit C) +
    soundHashError count (2 * q + 4 * gameCoinKeys circuits settings runLimit C) +
    ((C.terms.length * (6 * q + 2 * (gameBatches settings runLimit * termHashes C) +
        (C.n + 1) * C.terms.length) :
      ℕ) : ℝ) / 2 ^ 256

/-- The error of the check of one batch, at the worst tuple count. -/
def checkErrorMax (C : Committee) (q : ℕ) : ℝ :=
  ((batchCounts circuits settings).sup fun count =>
    (batchCheckError (E := E) circuits settings runLimit C q count).toNNReal : NNReal)

/-- The error of one run of `tree`, from the checks of its batches and its fresh hidden keys. -/
def runError (C : Committee) (q : ℕ) (tree : Tree) : ℝ :=
  treeBatches settings tree * checkErrorMax (E := E) circuits settings runLimit C q + freshError
      runLimit C tree

/-- The honest calls of `H` in the PRSS setups of a game. -/
def honestSetupCalls (C : Committee) : ℕ := gameSetups runLimit * C.n * (4 * C.n + termCount C)

/-- The honest known keys of the PRSS setups of a game. -/
def honestKnownKeys (C : Committee) : ℕ := gameSetups runLimit * C.n * (termCount C + C.n)

/-- A bound on a hit or a collision of the hidden PRSS keys, which are fresh in each PRSS setup of a
game. -/
def freshKeyError (C : Committee) (q : ℕ) : ℝ :=
  gameSetups runLimit * prssRandHashError C (q + honestKnownKeys runLimit C + gameSetups runLimit *
      prssKeyCount C)

/-- The error of `DkgCorrectness`.
It pays inconsistent seeds, a known hidden PRSS key, a collision of hashes, and a wrong output
of a run, for `runLimit` runs of each tree. -/
def dkgCorrectnessError (C : Committee) (q : ℕ) : ℝ :=
  seedGenHashError C q +
    (gameSetups runLimit * (prssSetupHashError C (2 * q + honestSetupCalls runLimit C) / 2) +
      freshKeyError runLimit C q) +
    echoError runLimit C q + reuseError runLimit C q + copyError settings runLimit C q +
    splitError settings runLimit C q +
    runLimit * (runError (E := E) circuits settings runLimit C q .top +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), runError (E := E) circuits settings runLimit C q (.bottom b))

/-! ## The error of `DkgSecurityPreservation` -/

/-- The error of a first hit.
A counted call hits a hidden seed, a derive input or a salt, a hidden emulated seed equals a
dealer seed, or the parameter or a known term seed differs from the dealer. -/
def privacyHitError (C : Committee) (q : ℕ) : ℝ :=
  ((2 * q * (C.n * termCount C) +
    (q + gameBatches settings runLimit * C.n * termCount C) *
      (gameBatches settings runLimit * C.n * termCount C) +
    2 * (C.n * termCount C ^ 2) : ℕ) : ℝ) / 2 ^ 256 + seedGenHashError C q / 2

/-- The target error of the step from one real run of `tree` to an emulated run. -/
def privacyStepError (C : Committee) (tree : Tree) (q : ℕ) : ℝ :=
  ((2 * treeBatches settings tree * termHashes C * splitBudget settings runLimit C q +
    treeSetups tree * prssKeyCount C * (2 * gameSetups runLimit + treeSetups tree) +
    treeBatches settings tree * (C.n * termCount C) *
      (gameBatches settings runLimit * (C.n * termCount C)) : ℕ) : ℝ) / 2 ^ 256 +
    4 * copyError settings runLimit C q

/-- The error of `DkgSecurityPreservation`, the sum of the errors of the hops of its proof.
It is a target bound. -/
def dkgError (C : Committee) (q : ℕ) : ℝ :=
  dkgCorrectnessError (E := E) circuits settings runLimit C q + seedGenHashError C q +
    2 ^ LAYER_HEIGHT * searchFailure + privacyHitError settings runLimit C q +
    runLimit * (privacyStepError settings runLimit C .top q +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), privacyStepError settings runLimit C (.bottom b) q)

/-! ## The errors of `DkgCompleteness` -/

/-- A bound on the probability that an honest operator has no keys, no top tree or no bottom tree
`b` after the honest run. -/
def dkgAbortError (C : Committee) (b : Fin (2 ^ LAYER_HEIGHT)) : ℝ :=
  derivedKeyCollision C + treeAbortError (E := E) circuits settings .top +
    treeAbortError (E := E) circuits settings (.bottom b) + searchFailure

/-- A bound on the distance of the honest run of the setup and of bottom tree `b` to
`dealerKeyGen`. -/
def dkgCompletenessError (C : Committee) (b : Fin (2 ^ LAYER_HEIGHT)) : ℝ :=
  derivedKeyCollision C + treeAbortError (E := E) circuits settings .top +
    treeAbortError (E := E) circuits settings (.bottom b)

end

end ThresholdLeanXmss.Dkg
