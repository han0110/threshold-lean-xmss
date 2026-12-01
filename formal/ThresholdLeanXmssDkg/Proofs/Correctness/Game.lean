module

public import ThresholdLeanXmssDkg.Proofs.Mpc.PhaseSplit
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Event
public import ThresholdLeanXmssDkg.Proofs.SeedGen.PrssRealRand
public import ThresholdLeanXmssDkg.Proofs.SigningSide
public import ThresholdLeanXmssDkg.Proofs.Transport.Lanes

/-!
# The game after the PRF hop and the statements of its hops

`firstRunWith` runs `dkgTreeGame` in `streamWorld`, where each stream under a hidden key is a
random function, and records the first bad event. Its parameter `ready` is the readiness test at
the start of a run, such as `RunReady`. The module states the hops of the game with their error
terms, gives `Part1With` from them, and counts the calls of the game by class.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The game after the PRF hop -/

/-- The stage of the first bad event.
The seeds differ after the seed generation, a run starts from a state that is not ready, or run
`index` of `tree` sets the flag. -/
inductive Stage
  | seeds
  | unready (tree : Tree) (index : ℕ)
  | run (tree : Tree) (index : ℕ)

/-- The state of the game after the PRF hop.
It is the state of the real game and the stage of the first bad event with the state of the
world at that time. -/
structure FirstState (hs : OracleSpec ι) (C : Committee) (σ : Type) where
  real : RealState C σ
  first : Option (Stage × StreamState hs C)

/-- The monad of the game after the PRF hop. -/
abbrev FirstM (hs : OracleSpec ι) (C : Committee) (σ : Type) :=
  StateT (FirstState hs C σ) (StateT (StreamState hs C) ProbComp)

/-- The monad of the real game in the world. -/
abbrev WorldM (hs : OracleSpec ι) (C : Committee) (σ : Type) :=
  RealM C σ (OracleComp (WorldSpec (RoSpec hs C)))

/-- The bounds of the hash cache and of the cache of the hidden streams at the start of a run. -/
structure StartBudget where
  split : ℕ
  coins : ℕ
  keys : ℕ
  salts : ℕ
  hiddenKeys : ℕ

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) (budget : StartBudget)

/-- A computation of the world, answered by `streamWorld`. -/
def inStream (D : C.Coalition) {σ β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    FirstM hs C σ β :=
  StateT.lift (simulateQ (streamWorld prims D) oa)

/-- The local oracles of the honest operators on the free copy, answered by `streamWorld`. -/
def firstLift (D : C.Coalition) {σ β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    FirstM hs C σ β :=
  inStream prims D (worldRoles.honest oa)

/-- `F` on the seeds of the game, answered by `streamWorld`. -/
def firstValue (D : C.Coalition) {σ : Type} (operators : C.Party → OperatorState C)
    (x : Tsig.Point) : FirstM hs C σ Digest :=
  firstLift prims D (Tsig.F prims.hash.toHash (gameSeeds D fun i => (operators i).keys) x)

/-- The hidden streams have at most `count` keys under each name. -/
def HiddenKeyBound (hidden : HiddenCache C) (count : ℕ) : Prop :=
  ∀ name, ∃ keys : Finset Seed, keys.card ≤ count ∧
    ∀ key ρ idx position, hidden ((name, key), ρ, idx, position) ≠ none → key ∈ keys

/-- The top tree of the dealer and its leaves on the seeds and the parameter of the game. -/
def referenceTop (keys : C.Party → Option (Tsig.Keys C)) (D : C.Coalition) :
    OracleComp (LocalSpec hs C) (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) := do
  let top ← Tsig.topTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys)
  let leaves ← topLeaves prims.hash.toHash (gameParam D keys) top.chainEnds
  pure (top, leaves)

/-- The keys, the top trees and the caches are ready for a run. The honest keys and top trees are
those of one dealing in `world`. The hash cache stays within `budget` for its history and digest
cells, its `SoundCache` ledger and its salts, and the hidden streams have at most
`budget.hiddenKeys` keys under each name. -/
def RunReady (D : C.Coalition) {σ : Type} (s : RealState C σ) (world : StreamState hs C) : Prop :=
  seedsDiffer D (fun i => (s.operators i).keys) = false ∧
    (∀ i, i ∉ D.1 → ∀ held, (s.operators i).top = some held →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) (worldRoles.honest
          (referenceTop prims (fun j => (s.operators j).keys) D))).run world),
        held = ⟨z.1.2, z.1.1.root⟩) ∧
    SplitCacheBound (splitRegionCache prims SplitHashDomain world.1) budget.split ∧
    (∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 world.1 seen keys ∧
      seen.card ≤ budget.coins ∧ keys.card ≤ budget.keys) ∧
    (∃ salts : Finset (List Bit), DigestSaltsCovered prims world.1 salts ∧
      salts.card ≤ budget.salts) ∧
    HiddenKeyBound world.2 budget.hiddenKeys

/-- One run of `tree` from the state `s`, answered by `streamWorld`.
It gives the outputs of the honest operators and the result of `wrongOutput`. -/
def streamTreeRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    StateT (StreamState hs C) ProbComp ((net.State × (C.Party → Option TreeOutput)) × Bool) :=
  simulateQ (streamWorld prims D) (do
    let r ← executePhase worldRoles D net (treeFuel circuits settings) s.adversary fun i =>
      treeProgram prims.hash K circuits settings i (s.operators i) tree
    let bad ← worldRoles.honest
      (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys) tree r.2)
    pure (r, bad))

/-- One run of a tree from a state of the game, answered by `streamWorld`.
It gives the state of the network, the outputs of the honest operators and the event of the run. -/
abbrev RunOf (hs : OracleSpec ι) (C : Committee) (σ : Type) :=
  Tree → RealState C σ →
    StateT (StreamState hs C) ProbComp ((σ × (C.Party → Option TreeOutput)) × Bool)

/-- One run as a block of the world between two reads of the world.
`out` reads the state of the network and the outputs from the result of the block, and `event`
reads the event from the world before the block, the result and the world after the block. -/
def blockRun {σ β : Type} (D : C.Coalition)
    (block : Tree → RealState C σ → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → σ × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool) :
    RunOf hs C σ := fun tree s => do
  let before ← get
  let z ← simulateQ (streamWorld prims D) (block tree s)
  let after ← get
  pure (out z, event before z after)

section First

variable (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

/-- One run of `tree` with the run `run` and the vote of `treeRun`.
The game first records a start that does not pass the readiness test `ready`, and then a run
with its event, each with the state of the world.
The record of a run has the world before the vote. -/
def firstTreeRunOf (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    FirstM hs C net.State Unit := do
  let s ← get
  let before ← StateT.lift get
  let first := s.first <|> if ready s.real before then none
    else some (.unready tree (s.real.runs tree), before)
  let ((state, outputs), bad) ← StateT.lift (run tree s.real)
  let after ← StateT.lift get
  let (state, ok) ← inStream prims D (voteRound worldRoles D net state fun i =>
    (outputs i).bind (treeVote prims.hash tree))
  set (⟨afterRun D s.real state outputs bad ok tree,
    first <|> if bad then some (.run tree (s.real.runs tree), after) else none⟩ :
      FirstState hs C net.State)

/-- At most `count` runs of `tree`, each while a run is allowed. -/
def firstTreeRunsOf (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    ℕ → FirstM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get).real tree then
      firstTreeRunOf prims D net run ready tree
      firstTreeRunsOf run ready tree count

/-- A request of bottom tree `b`, as `treeRequest`. -/
def firstTreeRequestOf (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT)) :
    FirstM hs C net.State (Option (Tsig.BottomTree × Digest)) := do
  firstTreeRunsOf prims runLimit D net run ready (.bottom b) 1
  let s ← get
  match heldBottom D s.real.operators b with
  | some tree => do
      let opened ← firstValue prims D s.real.operators (.randomizer .top (topKey b))
      pure (some (tree, opened))
  | none => pure none

end First

/-- One run of `tree`.
It is `treeRun` with `wrongOutput`, the instance of `firstTreeRunOf` at `streamTreeRun`. -/
def firstTreeRunWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    FirstM hs C net.State Unit :=
  firstTreeRunOf prims D net (streamTreeRun prims K circuits settings D net) ready tree

/-- At most `count` runs of `tree`, each while a run is allowed. -/
def firstTreeRunsWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) (count : ℕ) :
    FirstM hs C net.State Unit :=
  firstTreeRunsOf prims runLimit D net (streamTreeRun prims K circuits settings D net) ready tree
    count

/-- A request of bottom tree `b`, as `treeRequest`. -/
def firstTreeRequestWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT)) :
    FirstM hs C net.State (Option (Tsig.BottomTree × Digest)) :=
  firstTreeRequestOf prims runLimit D net (streamTreeRun prims K circuits settings D net) ready b

/-- A signing request to operator `i` at a leaf index, as `signRequest`. -/
def firstSignRequest (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) : FirstM hs C σ (Tsig.OperatorSpec C request) := do
  modify fun s : FirstState hs C σ => { s with real := { s.real with
    closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } }
  let s ← get
  let (answer, log) ← firstLift prims D
    (heldAnswer prims.hash.toHash D (s.real.operators i) s.real.log request)
  set { s with real := { s.real with log := log } }
  pure answer

/-- The operators with the run `run`, as `realOracles`. -/
def firstOraclesOf (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop) :
    QueryImpl (Tsig.OperatorSpec C) (FirstM hs C net.State) := fun request =>
  match request with
  | .corrupt _ => pure none
  | .tree b => firstTreeRequestOf prims runLimit D net run ready b
  | .round1 i J leafIndex message =>
      firstSignRequest prims D i leafIndex (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts =>
      firstSignRequest prims D i leafIndex (.round2 i J leafIndex message parts)

/-- The oracles of the forger with the run `run`, as `forgeImpl`. -/
def firstForgeImpl (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (FirstM hs C A.net.State) := fun t =>
  match t with
  | .inl t => inStream prims D (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))
  | .inr (.inl request) => firstOraclesOf prims runLimit D A.net run ready request
  | .inr (.inr .read) => (·.real.adversary) <$> get
  | .inr (.inr (.write state)) =>
      modify fun s => { s with real := { s.real with adversary := state } }

/-- The signing phase with the run `run`, as `signingPhase` without the win test. -/
def firstSigningOf (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    FirstM hs C A.net.State Unit := do
  match topHolder D (← get).real with
  | none => pure ()
  | some out => do
      let _ ← simulateQ (firstForgeImpl prims runLimit D A run ready) (A.forge out)

/-- The run of `dkgTreeGame` after the PRF hop with the run `run`, from the empty caches, with the
readiness test `ready` at the start of each run.
The record of the seeds has the world before the vote of the seed generation.
It gives the final state of the game and of the world. -/
def firstRunOf (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (run : RunOf hs C A.net.State)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ProbComp (FirstState hs C A.net.State × StreamState hs C) :=
  (do
    let (state, keys) ← simulateQ (streamWorld prims D) (realExecution D A.net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ())
    let world ← get
    let (state, ok) ← simulateQ (streamWorld prims D) (voteRound worldRoles D A.net state fun i =>
      (keys i).map fun k : Tsig.Keys C => prims.hash.voteSeed k.publicParam)
    let start := seedState D state keys ok
    let (_, s) ← (do
        firstTreeRunsOf prims runLimit D A.net run ready .top runLimit
        firstSigningOf prims runLimit D A run ready).run
      ⟨start, if start.flag then some (.seeds, world) else none⟩
    pure s).run (∅, ∅)

/-- The operators, as `realOracles`. -/
def firstOraclesWith (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    QueryImpl (Tsig.OperatorSpec C) (FirstM hs C A.net.State) :=
  firstOraclesOf prims runLimit D A.net (streamTreeRun prims K circuits settings D A.net) ready

/-- The signing phase, as `signingPhase` without the win test.
The win test comes after the last run, so it does not change the flag. -/
def firstSigningWith (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) : FirstM hs C A.net.State Unit :=
  firstSigningOf prims runLimit D A (streamTreeRun prims K circuits settings D A.net) ready

/-- The run of `dkgTreeGame` after the PRF hop, from the empty caches, with the readiness test
`ready` at the start of each run.
It gives the final state of the game and of the world.
It is the instance of `firstRunOf` at `streamTreeRun`. -/
def firstRunWith (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ProbComp (FirstState hs C A.net.State × StreamState hs C) :=
  firstRunOf prims runLimit D A (streamTreeRun prims K circuits settings D A.net) ready

/-! ## The events -/

/-- Two cells of the domain `P` of the hash cache have one output. -/
def DomainCollision (P : SetupQuery C → Prop) (cache : hs.QueryCache) : Prop :=
  CacheHasCollision (splitRegionCache prims P cache)

/-- The echo hashes of the PRSS setups. -/
def EchoDomain : SetupQuery C → Prop
  | .sharedKeys .prss _ => True
  | _ => False

/-- The derived keys of the PRSS setups. -/
def DeriveDomain : SetupQuery C → Prop
  | .derive .prss _ _ => True
  | _ => False

/-- The copy hashes of `OpenRep`. -/
def CopyDomain : SetupQuery C → Prop
  | .copy _ => True
  | _ => False

/-- The global events of the game.
Two echo hashes, two derived keys, two copy hashes, or two history and digest cells collide. -/
def GlobalEvent (world : StreamState hs C) : Prop :=
  DomainCollision prims EchoDomain world.1 ∨ DomainCollision prims DeriveDomain world.1 ∨
    DomainCollision prims CopyDomain world.1 ∨ DomainCollision prims SplitHashDomain world.1

/-- The probability of `event` on the final state of `firstRunWith`. -/
def firstProbWith (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (event : FirstState hs C A.net.State × StreamState hs C → Prop) : ℝ :=
  (Pr{let r ← firstRunWith prims K circuits settings runLimit D A ready}[event r]).toReal

/-- The probability that the first bad event has a world state with a collision in the domain
`P`. -/
def firstCollisionWith (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (P : SetupQuery C → Prop) : ℝ :=
  firstProbWith prims K circuits settings runLimit D A ready fun r =>
    ∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims P world.1

/-! ## The counts and the error terms -/

/-- The bounds at the start of each run for an adversary of budget `q`.
The adversary makes at most `q` calls, and the honest operators of the game add at most
`gameBatches * termHashes C` history and digest prims cells, `gameCoinKeys` coin keys and
expansion keys, and one key under each name in each setup. -/
def startBudget (C : Committee) (q : ℕ) : StartBudget :=
  ⟨splitBudget settings runLimit C q, q + gameCoinKeys circuits settings runLimit C,
    gameCoinKeys circuits settings runLimit C, splitBudget settings runLimit C q, gameSetups
        runLimit⟩

/-- The error of the proof of `DkgCorrectness`.
It is the sum of the hop terms.
`usedHit` is the bound of the stream-key event of the game. -/
def part1Error (C : Committee) (usedHit : ℕ → ℝ) (q : ℕ) : ℝ :=
  seedGenHashError C q + usedHit q + echoError runLimit C q + reuseError runLimit C q +
    copyError settings runLimit C q + splitError settings runLimit C q +
    runLimit * (runError (E := E) circuits settings runLimit C q .top +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), runError (E := E) circuits settings runLimit C q (.bottom b))

/-- The error of `UsedHitHop` from the hybrid.
Each slot adds the hidden half of one PRSS setup at budget `2 * q + honestSetupCalls`, and the
last hybrid adds `freshKeyError`. -/
def setupHybridError (C : Committee) (q : ℕ) : ℝ :=
  gameSetups runLimit * (prssSetupHashError C (2 * q + honestSetupCalls runLimit C) / 2) +
      freshKeyError runLimit C q

/-- The multi-key PRF advantage of `hiddenPrgReduction` on `game`, for AES-128 under the keys that
`D` lacks. -/
def worldStreamAdvantage (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (PRFScheme.prfAdvantage (hiddenStreams prims.aes) (hiddenPrgReduction prims D game)).toReal

/-- The PRF hop for each game.
The streams under the hidden keys become a random function, with the stream-key event and the
PRF advantage.
The right side keeps the final state of `streamWorld`. -/
def StreamHop (D : C.Coalition) : Prop :=
  ∀ game : OracleComp (WorldSpec (RoSpec hs C)) Bool,
    prims.accepts game ≤
      (Pr{let r ← (simulateQ (streamWorld prims D) game).run (∅, ∅)}[r.1 = true]).toReal +
        probBad_streamKey prims D game + worldStreamAdvantage prims D game

/-- The flag of `dkgTreeGame` in `streamWorld` comes with a first bad event of `firstRunWith`, for
each readiness test. -/
def FlagFirstHopW : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (ready : RealState C A.net.State →
      StreamState hs C →
      Prop),
    (Pr{let r ← (simulateQ (streamWorld prims D)
        (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)).run (∅, ∅)}[
        r.1 = true]).toReal ≤
      firstProbWith prims K circuits settings runLimit D A.liftStreams ready fun r => r.1.first ≠
          none

/-- The seeds differ after the seed generation with probability at most `seedGenHashError`, for each
readiness test. -/
def SeedsHopW : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop), DkgTsigHashBounded circuits
        settings runLimit A q →
    firstProbWith prims K circuits settings runLimit D A.liftStreams ready
        (fun r => ∃ world, r.1.first = some
        (.seeds, world)) ≤
      seedGenHashError C q

/-- The bound `ε tree` of a run of `tree` that sets the flag with no global event at its end, from
each start that passes the readiness test `ready` and has no flag. -/
def RunBadW (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (ε : Tree → ℝ) : Prop :=
  ∀ (tree : Tree) (s : RealState C net.State) (world : StreamState hs C), ready s world → s.flag =
      false →
    (Pr{let r ← (streamTreeRun prims K circuits settings D net tree s).run world}[
        r.1.2 = true ∧ ¬ GlobalEvent prims r.2]).toReal ≤ ε tree

/-- The union over the runs.
A first bad record of a run with no global event at its world has probability at most `runLimit`
times the sum of the bounds of one run, for each readiness test and bounds that are not
negative. -/
def RunsUnionHopW : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (ready : RealState C A.net.State →
      StreamState hs C →
      Prop)
    (ε : Tree → ℝ), (∀ tree, 0 ≤ ε tree) → RunBadW prims K circuits settings D A.liftStreams.net
        ready ε →
    firstProbWith prims K circuits settings runLimit D A.liftStreams ready (fun r =>
        ∃ tree index world, r.1.first = some (.run tree index, world) ∧ ¬ GlobalEvent prims world) ≤
      runLimit * (ε .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), ε (.bottom b))

/-- At the world of the first bad record, two cells of the domain `P` collide with probability at
most `error q`, for each readiness test. -/
def CollisionHopW (P : SetupQuery C → Prop) (error : ℕ → ℝ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop), DkgTsigHashBounded circuits
        settings runLimit A q →
    firstCollisionWith prims K circuits settings runLimit D A.liftStreams ready P ≤ error q

/-- The probability of `UsedHit` at the end of `game` in the world with the joint keys and
independent AES keys. -/
def usedHitProb (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let r ← (simulateQ (jointKeyWorld prims D false) game).run keyJointInitial}[UsedHit prims D
      r.2]).toReal

/-- The stream-key event of the game.
It lives in the world with the joint keys, before the step to `streamWorld`. -/
def UsedHitHop (usedHit : ℕ → ℝ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), DkgTsigHashBounded circuits
      settings
      runLimit A q →
    usedHitProb prims D (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)
        ≤ usedHit q

/-- The claim of `DkgCorrectness` with the error `error`, for each `prims` of the test `computes`,
which says that the circuits compute the fixed hash of `prims`. -/
def Part1With (computes : Primitives hs C → Prop) (error : ℕ → ℝ) : Prop :=
  0 < settings.batchSize → 0 < runLimit → ∀ prims : Primitives hs C, computes prims →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
      DkgTsigHashBounded circuits settings runLimit A q →
      prims.accepts (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
        error q + worldStreamAdvantage prims D
          (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)

/-- `StreamHop` holds for each game.
It joins `keyWorld_coupling` with the two experiments of `prgReduction`. -/
theorem streamHop (D : C.Coalition) : StreamHop prims D := by
  intro game
  have coupling := keyWorld_coupling prims D game
  have real : reductionReal prims D game =
      (Pr{let z ← ($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun keys =>
      (simulateQ (keyWorld prims D keys) game).run' ∅}[z = true]).toReal := by
    unfold reductionReal
    rw [prfRealExp_prgReduction]
    simp only [hiddenStreams, prEvent_bind_eq_tsum]
    exact congrArg ENNReal.toReal (tsum_congr fun x =>
      congrArg (· * _) (SampleableType.prEvent_uniformSample_inst_irrel _ _ _))
  have ideal : reductionIdeal prims D game =
      (Pr{let r ← (simulateQ (streamWorld prims D) game).run (∅, ∅)}[r.1 = true]).toReal := by
    unfold reductionIdeal
    rw [prfIdealExp_prgReduction, StateT.run'_eq, prEvent_map]
  have advantage : |reductionReal prims D game - reductionIdeal prims D game| = worldStreamAdvantage
      prims D game := by
    unfold reductionReal reductionIdeal worldStreamAdvantage PRFScheme.prfAdvantage
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
    exact (MeasureTheory.Measure.toReal_boolDist _ _).symm
  rw [← real] at coupling
  rw [← ideal]
  have h₁ := (abs_le.mp coupling).2
  have h₂ := (abs_le.mp advantage.le).2
  linarith

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- A call of `forge` in a class costs one in `forgeHashCost`. -/
theorem one_le_forgeHashCost {σ : Type} {c : HashClass}
    {t : ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain}
    (h : ForgeInClass prims c t) : 1 ≤ forgeHashCost (hs := hs) (C := C) t := by
  rcases t with (_ | _) | _
  · exact h.elim
  · exact le_rfl
  · exact h.elim

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- An adversary of hash budget `q` makes at most `q` calls in each class. -/
theorem dkgTsigHashBounded_classBounded {A : Adversary hs C E} {q : ℕ}
    (h : DkgTsigHashBounded circuits settings runLimit A q) :
    DkgTsigClassBounded prims circuits settings runLimit A fun _ => q := fun _ => by
  obtain ⟨start, step, forge, hsum, hst, hr, hf⟩ := h
  exact ⟨start, step, forge, hsum,
    isQueryBoundP_of_queryCostAtMost hst fun _ => one_le_ownCost prims,
    fun state sent => isQueryBoundP_of_queryCostAtMost (hr state sent) fun _ =>
      one_le_ownCost prims,
    fun out => isQueryBoundP_of_queryCostAtMost (hf out) fun _ => one_le_forgeHashCost prims⟩

/-! ## The assembly -/

omit [Fintype E] [DecidableEq E] in
theorem prReal_mono {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ a ∈ support mx, p a → q a) :
    (Pr{let a ← mx}[p a]).toReal ≤ (Pr{let a ← mx}[q a]).toReal :=
  ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_mono_of_support _ _ _ h)

omit [Fintype E] [DecidableEq E] in
theorem prReal_or_le {α : Type} (mx : ProbComp α) (p q : α → Prop) :
    (Pr{let a ← mx}[p a ∨ q a]).toReal ≤ (Pr{let a ← mx}[p a]).toReal +
        (Pr{let a ← mx}[q a]).toReal := by
  rw [← ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩)
      (prEvent_or_le _ _ _)

omit [Fintype E] [DecidableEq E] in
theorem prReal_or7_le {α : Type} (mx : ProbComp α) (p₁ p₂ p₃ p₄ p₅ p₆ p₇ : α → Prop) :
    (Pr{let a ← mx}[p₁ a ∨ p₂ a ∨ p₃ a ∨ p₄ a ∨ p₅ a ∨ p₆ a ∨ p₇ a]).toReal ≤
      (Pr{let a ← mx}[p₁ a]).toReal + (Pr{let a ← mx}[p₂ a]).toReal +
          (Pr{let a ← mx}[p₃ a]).toReal +
        (Pr{let a ← mx}[p₄ a]).toReal + (Pr{let a ← mx}[p₅ a]).toReal +
            (Pr{let a ← mx}[p₆ a]).toReal +
        (Pr{let a ← mx}[p₇ a]).toReal := by
  have u₁ := prReal_or_le mx p₁ fun a => p₂ a ∨ p₃ a ∨ p₄ a ∨ p₅ a ∨ p₆ a ∨ p₇ a
  have u₂ := prReal_or_le mx p₂ fun a => p₃ a ∨ p₄ a ∨ p₅ a ∨ p₆ a ∨ p₇ a
  have u₃ := prReal_or_le mx p₃ fun a => p₄ a ∨ p₅ a ∨ p₆ a ∨ p₇ a
  have u₄ := prReal_or_le mx p₄ fun a => p₅ a ∨ p₆ a ∨ p₇ a
  have u₅ := prReal_or_le mx p₅ fun a => p₆ a ∨ p₇ a
  have u₆ := prReal_or_le mx p₆ p₇
  linarith

omit [Field E] [DecidableEq E] [Algebra Bit E] in
theorem checkErrorMax_nonneg (q : ℕ) : 0 ≤ checkErrorMax (E := E) circuits settings runLimit C q :=
  NNReal.coe_nonneg _

omit [Fintype E] [DecidableEq E] in
/-- The first bad record splits into the seeds, a start that does not pass the test, a run that sets
the flag, and the four collisions at its world. -/
theorem firstProbWith_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) :
    firstProbWith prims K circuits settings runLimit D A ready (fun r => r.1.first ≠ none) ≤
      firstProbWith prims K circuits settings runLimit D A ready
          (fun r => ∃ world, r.1.first = some (.seeds, world)) +
      firstProbWith prims K circuits settings runLimit D A ready
        (fun r => ∃ tree index world, r.1.first = some (.unready tree index, world) ∧ ¬ GlobalEvent
            prims
            world) +
      firstProbWith prims K circuits settings runLimit D A ready (fun r =>
        ∃ tree index world, r.1.first = some (.run tree index, world) ∧ ¬ GlobalEvent prims world) +
      (firstCollisionWith prims K circuits settings runLimit D A ready EchoDomain +
        firstCollisionWith prims K circuits settings runLimit D A ready DeriveDomain +
        firstCollisionWith prims K circuits settings runLimit D A ready CopyDomain +
        firstCollisionWith prims K circuits settings runLimit D A ready SplitHashDomain) := by
  unfold firstCollisionWith firstProbWith
  set mx := firstRunWith prims K circuits settings runLimit D A ready
  have cover := prReal_mono mx (fun r => r.1.first ≠ none) (fun r =>
      (∃ world, r.1.first = some (.seeds, world)) ∨
      ((∃ tree index world, r.1.first = some (.unready tree index, world) ∧ ¬ GlobalEvent prims
          world) ∨
      ((∃ tree index world, r.1.first = some (.run tree index, world) ∧ ¬ GlobalEvent prims world) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims EchoDomain world.1) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims DeriveDomain
          world.1) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims CopyDomain world.1) ∨
      (∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims SplitHashDomain
          world.1)))))))
    (by
      intro r _ hfirst
      obtain ⟨⟨stage, world⟩, hsome⟩ := Option.ne_none_iff_exists'.mp hfirst
      cases stage with
      | seeds => exact Or.inl ⟨world, hsome⟩
      | unready tree index =>
        by_cases hglobal : GlobalEvent prims world
        · rcases hglobal with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, world, hsome, h⟩)))))
        · exact Or.inr (Or.inl ⟨tree, index, world, hsome, hglobal⟩)
      | run tree index =>
        by_cases hglobal : GlobalEvent prims world
        · rcases hglobal with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, world, hsome, h⟩)))))
        · exact Or.inr (Or.inr (Or.inl ⟨tree, index, world, hsome, hglobal⟩)))
  refine cover.trans ((prReal_or7_le mx _ _ _ _ _ _ _).trans ?_)
  linarith

omit [DecidableEq E] in
/-- `Part1With` with `part1Error` from the hops.
`ready prims q D A` is the readiness test of the game for the budget `q`.
The hops of the game hold for each test, the readiness hop and the bound of a run are at the
test `ready`, and `UsedHitHop` is on another game and has no test. -/
theorem part1_of_hopsW (computes : Primitives hs C → Prop) (usedHit : ℕ → ℝ)
    (ready : Primitives hs C → ℕ → C.Coalition → ∀ A : Adversary hs C E,
      RealState C A.net.State → StreamState hs C → Prop)
    (flagFirst : ∀ prims : Primitives hs C, FlagFirstHopW prims K circuits settings runLimit)
    (seeds : ∀ prims : Primitives hs C, SeedsHopW prims K circuits settings runLimit)
    (runsUnion : ∀ prims : Primitives hs C, RunsUnionHopW prims K circuits settings runLimit)
    (readyHop : ∀ (prims : Primitives hs C) (D : C.Coalition) (A : Adversary hs C E)
        (q : ℕ),
      DkgTsigHashBounded circuits settings runLimit A q →
      firstProbWith prims K circuits settings runLimit D A.liftStreams (ready prims q D A)
        (fun r => ∃ tree index world, r.1.first = some (.unready tree index, world) ∧ ¬ GlobalEvent
            prims
            world) = 0)
    (echo : ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit EchoDomain
        (echoError runLimit C))
    (usedHitHop : ∀ prims : Primitives hs C, UsedHitHop prims K circuits settings runLimit usedHit)
    (reuse : ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit
        DeriveDomain
        (reuseError runLimit C))
    (copy : ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit CopyDomain
        (copyError settings runLimit C))
    (split : ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit
        SplitHashDomain
        (splitError settings runLimit C))
    (run : 0 < settings.batchSize → ∀ prims : Primitives hs C, computes prims →
      ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
        DkgTsigHashBounded circuits settings runLimit A q →
        RunBadW prims K circuits settings D A.liftStreams.net (ready prims q D A)
          (runError (E := E) circuits settings runLimit C q)) :
    Part1With K circuits settings runLimit computes (part1Error
        (E := E) circuits settings runLimit C
        usedHit) := by
  intro batch _ prims compute D A q bounded
  have h₀ := streamHop prims D (World.dkgTreeGame prims.hash circuits settings D runLimit K
      A.liftStreams)
  have h₆ := (probBad_streamKey_le_usedHit prims D
      (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)).trans
    (usedHitHop prims D A q bounded)
  have h₁ := flagFirst prims D A (ready prims q D A)
  have hsplit := firstProbWith_le prims K circuits settings runLimit D A.liftStreams
      (ready prims q D A)
  have h₂ := seeds prims D A q (ready prims q D A) bounded
  have hsign : ∀ tree, 0 ≤ runError (E := E) circuits settings runLimit C q tree := fun tree =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (checkErrorMax_nonneg circuits settings runLimit q))
      (by unfold freshError; positivity)
  have h₃ := runsUnion prims D A (ready prims q D A) _ hsign (run batch prims compute D A q bounded)
  have h₄ := readyHop prims D A q bounded
  have h₅ := echo prims D A q (ready prims q D A) bounded
  have h₇ := reuse prims D A q (ready prims q D A) bounded
  have h₈ := copy prims D A q (ready prims q D A) bounded
  have h₉ := split prims D A q (ready prims q D A) bounded
  unfold part1Error
  linarith

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open ThresholdLeanXmss.Reduction.MapMonad (mapHash topTree_map_monad bottomTree_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace GameCount

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-! ## The calls of the monitor -/

/-- A call of `H` off the setup cells. -/
def SignCall : (RoSpec hs C).Domain → Prop
  | .inl t => ∀ q, prims.setupCell q ≠ t
  | .inr _ => False

/-- A local call of `H` off the setup cells. -/
def LocalSignCall : (LocalSpec hs C).Domain → Prop
  | .inl _ => False
  | .inr t => SignCall prims t

/-- Each call of `oa` is a call of `H` off the setup cells.
It is irreducible, so that unification never unfolds a deep computation. -/
@[irreducible] def OnlySign {α : Type} (oa : OracleComp (LocalSpec hs C) α) : Prop :=
  AllQueriesSatisfy oa (LocalSignCall prims)

theorem onlySign_iff {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    OnlySign prims oa ↔ AllQueriesSatisfy oa (LocalSignCall prims) := by
  unfold OnlySign; rfl

theorem onlySign_pure {α : Type} (a : α) :
    OnlySign prims (pure a : OracleComp (LocalSpec hs C) α) := by
  rw [onlySign_iff]; exact allQueriesSatisfy_pure _ _

theorem onlySign_bind {α β : Type} {oa : OracleComp (LocalSpec hs C) α}
    {f : α → OracleComp (LocalSpec hs C) β} (h : OnlySign prims oa)
    (hf : ∀ a, OnlySign prims (f a)) : OnlySign prims (oa >>= f) := by
  rw [onlySign_iff] at h ⊢
  exact allQueriesSatisfy_bind h fun a => (onlySign_iff prims _).1 (hf a)

theorem onlySign_map {α β : Type} {oa : OracleComp (LocalSpec hs C) α} (f : α → β)
    (h : OnlySign prims oa) : OnlySign prims (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact onlySign_bind prims h fun _ => onlySign_pure prims _

theorem onlySign_mapM {α β : Type} (xs : List α) (f : α → OracleComp (LocalSpec hs C) β)
    (hf : ∀ a, OnlySign prims (f a)) : OnlySign prims (xs.mapM f) := by
  induction xs with
  | nil => exact onlySign_pure prims _
  | cons a xs ih =>
    simp only [List.mapM_cons]
    exact onlySign_bind prims (hf a) fun _ => onlySign_bind prims ih fun _ => onlySign_pure prims _

/-- A computation whose calls all satisfy `p`. -/
def Only {κ : Type} {spec : OracleSpec κ} (p : κ → Prop) (α : Type) : Type :=
  {oa : OracleComp spec α // AllQueriesSatisfy oa p}

instance {κ : Type} {spec : OracleSpec κ} (p : κ → Prop) : Monad (Only (spec := spec) p) where
  pure a := ⟨pure a, allQueriesSatisfy_pure _ _⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, allQueriesSatisfy_bind x.2 fun a => (f a).2⟩

instance {κ : Type} {spec : OracleSpec κ} (p : κ → Prop) :
    LawfulMonad (Only (spec := spec) p) := LawfulMonad.mk'
  (id_map := fun x => Subtype.ext (by
    change (x.1 >>= fun b => pure (id b)) = x.1
    simp))
  (pure_bind := fun x f => Subtype.ext (by
    change (pure x >>= fun b => (f b).1) = (f x).1
    simp))
  (bind_assoc := fun x f g => Subtype.ext (by
    change ((x.1 >>= fun b => (f b).1) >>= fun c => (g c).1) =
      x.1 >>= fun b => ((f b).1 >>= fun c => (g c).1)
    simp))

/-- The computation of an element of `Only p`. -/
def onlyVal {κ : Type} {spec : OracleSpec κ} {p : κ → Prop} {β : Type}
    (x : Only (spec := spec) p β) :
    OracleComp spec β :=
  x.1

theorem allQueries_onlyVal {κ : Type} {spec : OracleSpec κ} {p : κ → Prop} {β : Type}
    (x : Only (spec := spec) p β) : AllQueriesSatisfy (onlyVal x) p :=
  x.2

/-- A decoded hash query at a cell off the setup cells calls `H` off the setup cells. -/
theorem onlySign_liftStreams_query {α : Type} {t : ι} (ht : ∀ q, prims.setupCell q ≠ t)
    (f : hs.Range t → α) :
    OnlySign prims (liftStreams (f <$> (query (spec := unifSpec + hs) (.inr t) :
      OracleComp (unifSpec + hs) _)) : OracleComp (LocalSpec hs C) α) := by
  have h : AllQueriesSatisfy (f <$> (query (spec := unifSpec + hs) (.inr t) :
      OracleComp (unifSpec + hs) _)) fun t' => match t' with
        | .inl _ => False
        | .inr t' => ∀ q, prims.setupCell q ≠ t' := by
    rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ht)
      fun _ => allQueriesSatisfy_pure _ _
  rw [onlySign_iff]
  refine AllQueriesSatisfy.simulateQ h fun t' ht' => ?_
  rcases t' with n | t'
  · exact ht'.elim
  · exact (allQueriesSatisfy_query_iff _ _).2 ht'

/-- The lanes hash on the arrays of the scheme, and a constant on the others. -/
def signLanes (input : Array UInt64) :
    OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4 :=
  if ∃ (a b c d : UInt64) (rest : List UInt64), d.toUInt8 ≠ 95 ∧ input = ⟨a :: b :: c :: d :: rest⟩
  then prims.hash.lanes input else pure default

theorem lanesAgree_signLanes : LanesAgree prims.hash.toHash.lanes (signLanes prims) :=
  fun a b c d rest hd => ite_eq_left ⟨a, b, c, d, rest, hd, rfl⟩

theorem onlySign_signLanes (input : Array UInt64) : OnlySign prims (signLanes prims input) := by
  unfold signLanes
  split_ifs with hsafe
  · obtain ⟨a, b, c, d, rest, hd, rfl⟩ := hsafe
    change OnlySign prims (liftStreams (prims.real.lanes _))
    rw [prims.lanes_eq]
    exact onlySign_liftStreams_query prims
      (fun q h => prims.lanesCell_ne_setupCell _ _ _ _ _ _ hd h.symm) _
  · exact onlySign_pure prims _

/-- The signing calls of `prims` with `signLanes`, as computations with calls of `H` off the setup
cells. -/
def onlyHash : Tsig.Hash C (Only (spec := LocalSpec hs C) (LocalSignCall prims)) where
  lanes input := ⟨signLanes prims input, (onlySign_iff prims _).1 (onlySign_signLanes prims input)⟩
  prf seed x := ⟨prims.hash.prf seed x, (onlySign_iff prims _).1 (by
    change OnlySign prims (liftStreams (prims.real.prf seed x))
    rw [prims.prf_eq]
    exact onlySign_liftStreams_query prims (fun q h => prims.prfCell_ne_setupCell _ _ q h.symm) _)⟩
  mask key x message J := ⟨prims.hash.mask key x message J, (onlySign_iff prims _).1 (by
    change OnlySign prims (liftStreams (prims.real.mask key x message J))
    rw [prims.mask_eq]
    exact onlySign_liftStreams_query prims
      (fun q h => prims.maskCell_ne_setupCell _ _ _ _ q h.symm) _)⟩

theorem mapHash_onlyHash :
    mapHash onlyVal (onlyHash prims) = { prims.hash.toHash with lanes := signLanes prims } := by
  simp only [mapHash, onlyHash, onlyVal]

/-- The monitor calls `H` only off the setup cells. -/
theorem onlySign_wrongOutput (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (tree : Tree) (outputs : C.Party → Option TreeOutput) :
    OnlySign prims (wrongOutput prims.hash.toHash D keys tree outputs) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff]
  unfold wrongOutput
  dsimp only
  rw [← topTree_withLanes hL, ← mapHash_onlyHash,
    ← topTree_map_monad (m := Only (spec := LocalSpec hs C) (LocalSignCall prims)) onlyVal
      (fun _ => rfl) (fun _ _ => rfl)]
  refine allQueriesSatisfy_bind (allQueries_onlyVal _) fun top => ?_
  rcases tree with _ | b
  · dsimp only
    rw [← topLeaves_withLanes hL, ← mapHash_onlyHash,
      ← topLeaves_map_monad (m := Only (spec := LocalSpec hs C) (LocalSignCall prims)) onlyVal
        (fun _ => rfl) (fun _ _ => rfl), map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_bind (allQueries_onlyVal _)
      fun _ => allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _
  · dsimp only
    rw [← bottomTree_withLanes hL, ← mapHash_onlyHash,
      ← bottomTree_map_monad (m := Only (spec := LocalSpec hs C) (LocalSignCall prims)) onlyVal
        (fun _ => rfl) (fun _ _ => rfl), map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_bind (allQueries_onlyVal _)
      fun _ => allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _

/-- A call of the free copy of `H` off the setup cells. -/
def MonitorCall : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr t => LocalSignCall prims t
  | _ => False

/-- A computation with only calls of `H` off the setup cells makes on the free copy only such
calls. -/
theorem allQueries_free {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : OnlySign prims oa) : AllQueriesSatisfy (free oa) (MonitorCall prims) := by
  rw [onlySign_iff] at h
  exact AllQueriesSatisfy.simulateQ h fun _ ht => (allQueriesSatisfy_query_iff _ _).2 ht

/-- The monitor `wrongOutput D` on the free copy makes no call of `Q` when `Q` excludes each call
of the free copy of `H` off the setup cells.
With `Q` the complement of `MonitorCall`, each call of the monitor is such a call. -/
theorem wrongOutput_noCall (D : C.Coalition) (Q : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (hQ : ∀ t, MonitorCall prims t → ¬ Q t) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    NoCall Q (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs)) := by
  refine (noCall_iff Q _).2 ?_
  have h' := (isQueryBoundP_zero_iff _ _).2
    ((allQueries_free prims (onlySign_wrongOutput prims D keys tree outputs)).mono hQ)
  exact (isQueryBoundP_congr_pred fun t => not_not).1 h'

/-! ## The honest calls of the setups -/

/-- A computation makes at most `n` calls of `p`.
It is irreducible, so that unification never unfolds a deep computation of the game. -/
@[irreducible] def Bound {κ α : Type} {spec : OracleSpec κ} (p : κ → Prop) (oa : OracleComp spec α)
    (n : ℕ) : Prop :=
  oa.IsQueryBoundP p n

theorem bound_iff {κ α : Type} {spec : OracleSpec κ} (p : κ → Prop) (oa : OracleComp spec α)
    (n : ℕ) : Bound p oa n ↔ oa.IsQueryBoundP p n := by
  unfold Bound; rfl

theorem bound_bind {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop} {oa : OracleComp spec α}
    {k : α → OracleComp spec β} {n m : ℕ} (h : Bound p oa n) (hk : ∀ a, Bound p (k a) m) :
    Bound p (oa >>= k) (n + m) := by
  rw [bound_iff] at h ⊢
  exact isQueryBoundP_bind h fun a _ => (bound_iff p _ _).1 (hk a)

theorem bound_mono {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop} {oa : OracleComp spec α}
    {n m : ℕ} (h : Bound p oa n) (hnm : n ≤ m) : Bound p oa m := by
  rw [bound_iff] at h ⊢
  exact h.mono hnm

theorem bound_pure {κ α : Type} {spec : OracleSpec κ} (p : κ → Prop) (a : α) :
    Bound p (pure a : OracleComp spec α) 0 := by
  rw [bound_iff]; trivial

/-- A cell of `H` in class `c`.
A cell of the table of `Th` is in no class. -/
abbrev CellIn (c : HashClass) (t : ι) : Prop := CellInClass prims c t

end GameCount

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
