module

public import ThresholdLeanXmssDkg.Proofs.JointCost
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.Append.Core

/-!
# Proofs: the oracle world of the proofs

The world with a counted copy of the oracles for the adversary and a free copy for the honest
operators on one cache, the programming of `H`, the cost of a run, and the games in that world.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The oracles -/

/-- A programming query asks to set `H` at one input to one output. -/
abbrev ProgramSpec (hs : OracleSpec ι) := ((t : ι) × hs.Range t) →ₒ Bool

/-- The oracles of the explicit simulator, namely the local oracles and the programming of `H`. -/
abbrev SimulatorSpec (hs : OracleSpec ι) := (unifSpec + hs) + ProgramSpec hs

/-- The oracles of a run, namely a counted copy of the oracles of the simulator and a free copy of
the local oracles. -/
abbrev WorldSpec (hs : OracleSpec ι) := SimulatorSpec hs + (unifSpec + hs)

/-- A computation on the counted copy. -/
def counted {α : Type} (oa : OracleComp (SimulatorSpec hs) α) : OracleComp (WorldSpec hs) α :=
  simulateQ (fun t => query (spec := WorldSpec hs) (.inl t)) oa

/-- A computation on the free copy. -/
def free {α : Type} (oa : OracleComp (unifSpec + hs) α) : OracleComp (WorldSpec hs) α :=
  simulateQ (fun t => query (spec := WorldSpec hs) (.inr t)) oa

/-- A computation on the local oracles as a computation of the simulator. -/
def ofLocal {α : Type} (oa : OracleComp (unifSpec + hs) α) : OracleComp (SimulatorSpec hs) α :=
  simulateQ (fun t => query (spec := SimulatorSpec hs) (.inl t)) oa

/-- The adversary runs on the counted copy and the honest operators on the free copy. -/
def worldRoles : Roles hs (OracleComp (WorldSpec hs)) := ⟨fun oa => counted (ofLocal oa), free⟩

/-! ## The world -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)

/-- `H` answers an input of the table `fixed` with its value, and every other input as a lazy
random oracle. -/
def hashAnswer : QueryImpl hs (StateT hs.QueryCache ProbComp) := fun t =>
  match fixed t with
  | some u => pure u
  | none => hs.randomOracle t

/-- Private sampling and `H`. -/
def localAnswer : QueryImpl (unifSpec + hs) (StateT hs.QueryCache ProbComp) :=
  unifFwdImpl hs + hashAnswer fixed

/-- A programming query.
It sets `H` at a random-oracle input with no value and returns `true`, and else it returns
`false`.
`G_rpRO` of CDG+18, Figure 10, also accepts a set point with the same value. -/
def programAnswer (x : (t : ι) × hs.Range t) : StateT hs.QueryCache ProbComp Bool := do
  let cache ← get
  if (fixed x.1).isSome ∨ (cache x.1).isSome then pure false else do
    set (cache.cacheQuery x.1 x.2)
    pure true

/-- The world without the query count. -/
abbrev worldAnswer : QueryImpl (WorldSpec hs) (StateT hs.QueryCache ProbComp) :=
  localAnswer fixed + programAnswer fixed + localAnswer fixed

/-- The world of the claims of the setup.
The adversary calls the counted copy and the honest parties call the free copy, on one cache.
`H` on an input of the table `fixed` costs nothing. -/
def world : QueryImpl (WorldSpec hs) (AddWriterT ℕ (StateT hs.QueryCache ProbComp)) :=
  QueryImpl.withAddCost (worldAnswer fixed)
    fun | .inl (.inl (.inl _)) => 0 | .inl (.inl (.inr t)) => if (fixed t).isSome then 0 else 1
        | .inl _ => 1 | .inr _ => 0

end World

/-! ## The cost of a computation -/

-- Copied from https://github.com/leanEthereum/leanVM/blob/f5f3672f2b72d3f89dbbaeff18a53a73c975d620/formal/Statement/RandomPermutation.lean
/-- `oa` makes queries of total cost at most `Q` on every path, whatever the oracles answer. -/
def QueryCostAtMost {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type} (oa : OracleComp spec α)
    (cost : κ → ℕ) (Q : ℕ) : Prop :=
  IsQueryBound oa Q (fun t b ↦ cost t ≤ b) (fun t b ↦ b - cost t)

/-- The cost of a call of the adversary on the network.
A call of `H` costs one. -/
def ownCost : (unifSpec + hs).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The cost of a hash call of `forge`.
A request and the state cost nothing. -/
def forgeHashCost {σ : Type} : ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

section Budgets

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The hash budget `q` of an adversary, as `DkgTsigBounded` with no cost for a request. -/
def DkgTsigHashBounded (A : Adversary hs C E) (q : ℕ) : Prop :=
  ∃ start step forge : ℕ, start + gameRounds circuits settings runLimit * step + forge ≤ q ∧
    QueryCostAtMost A.net.start (ownCost (hs := hs)) start ∧
    (∀ state sent, QueryCostAtMost (A.net.round state sent) (ownCost (hs := hs)) step) ∧
    (∀ out, QueryCostAtMost (A.forge out) (forgeHashCost (hs := hs)) forge)

end Budgets

/-! ## The games in the world -/

section Games

variable {m : Type → Type} [Monad m] (Ro : Roles hs m)
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)

/-- The honest run of the seed generation, of the top tree and of bottom tree `b` with the roles
`Ro`, with no corrupt operator, the three votes and at most `runLimit` runs of each tree. -/
def honestRun (b : Fin (2 ^ LAYER_HEIGHT)) : m (SetupOutputs C) := do
  let net : NetAdversary hs C E := honestNet
  let (state, keys) ← executePhase Ro noCoalition net setupRounds () fun i =>
    (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound Ro noCoalition net state fun i =>
      (keys i).map fun k => hash.voteSeed k.publicParam
  let (_, s) ← (do
      treeRuns Ro hash circuits settings noCoalition runLimit program net noMonitor .top runLimit
      treeRuns Ro hash circuits settings noCoalition runLimit program net noMonitor
          (.bottom b) runLimit).run
    (seedState noCoalition state keys ok)
  pure fun i => ((s.operators i).keys,
    (s.topOutput i).bind fun opened => (s.operators i).top.map fun held => (opened, held.leaves),
    (s.operators i).bottom b)

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The run of the game in the world, with the win, the seed vote and the last state. -/
def dkgTsigRun (A : Adversary hs C E) (monitor : TreeMonitor hs C) :
    OracleComp (WorldSpec hs) (Bool × Bool × RealState C A.net.State) :=
  gameRun worldRoles hash circuits settings D runLimit (treeProgram hash K circuits settings) A
    monitor

/-- The signing game with the real DKG in the place of the dealer, in the world. -/
def dkgTsigGame (A : Adversary hs C E) : OracleComp (WorldSpec hs) Bool :=
  (·.1) <$> dkgTsigRun hash circuits settings D runLimit K A noMonitor

/-- The game of inconsistent seeds, a wrong output of a tree or a split, in the world. -/
def World.dkgTreeGame (A : Adversary hs C E) : OracleComp (WorldSpec hs) Bool :=
  (·.2.2.flag) <$> dkgTsigRun hash circuits settings D runLimit K A (wrongOutput hash.toHash D)

/-- The honest run of the seed generation, of the top tree and of bottom tree `b`, in the
world. -/
def World.honestDkg (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (WorldSpec hs) (SetupOutputs C) :=
  honestRun (E := E) worldRoles hash circuits settings runLimit
    (treeProgram hash K circuits settings) b

/-- `KeyGen` of the dealer and its bottom tree `b` at each operator, on the free copy. -/
def World.dealerDkg (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (WorldSpec hs) (SetupOutputs C) :=
  free (Dkg.dealerDkg hash.toHash b)

end Games

end ThresholdLeanXmss.Dkg
