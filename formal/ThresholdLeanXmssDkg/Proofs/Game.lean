module

public import ThresholdLeanXmssDkg.Ceremony
public import ThresholdLeanXmssDkg.Vote
public import ThresholdLeanXmssDkg.Proofs.Model
public import Mathlib.Data.Fintype.Vector

/-!
# Proofs: the signing game with the real DKG

The adversary and its budgets, the seed generation, its vote, the runs of the trees with their
votes, and the signing phase on the state that the operators hold.
The coalition `D` is fixed before the seed generation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {m : Type → Type} [Monad m]

/-! ## The adversary and its budgets -/

/-- A read or a write of the state of the adversary. -/
inductive StateQuery (σ : Type)
  | read
  | write (state : σ)

/-- The state oracle of the adversary.
A read gives the state, and a write sets it. -/
def StateSpec (σ : Type) : OracleSpec (StateQuery σ)
  | .read => σ
  | .write _ => Unit

/-- An adversary of the signing game with the real DKG.
`net` plays the static coalition on the network, and `forge` is the forger of the signing phase.
Both share one state. -/
structure Adversary (hs : OracleSpec ι) (C : Committee) (E : Type) where
  net : NetAdversary hs C E
  forge : Tsig.PublicOutput →
    OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec net.State)) Tsig.Forgery

/-- A hash call of the adversary on the network. -/
def IsNetHash (hs : OracleSpec ι) : (unifSpec + hs).Domain → Prop
  | .inr _ => True
  | .inl _ => False

/-- A hash call of the forger. -/
def IsForgeHash (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- A query of the forger to the operators. -/
def IsForgeRequest (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

instance : DecidablePred (IsNetHash hs) := by
  rintro (_ | _) <;> simp only [IsNetHash] <;> infer_instance

instance {σ : Type} : DecidablePred (IsForgeHash hs C σ) := by
  rintro ((_ | _) | (_ | _)) <;> simp only [IsForgeHash] <;> infer_instance

instance {σ : Type} : DecidablePred (IsForgeRequest hs C σ) := by
  rintro ((_ | _) | (_ | _)) <;> simp only [IsForgeRequest] <;> infer_instance

/-! ## The rounds of a game -/

/-- The most of a measure over all batches of all ceremonies. -/
def maxBatch (circuits : Circuits) (settings : Settings) (measure : List Circuit → ℕ) : ℕ :=
  Finset.univ.sup fun x : PublicParam × Fin (2 ^ LAYER_HEIGHT) × Vector (Fin CHAIN_LENGTH) V =>
    (([topJobs, bottomJobs x.2.1, signJobs x.2.1 x.2.2].flatMap (chunks settings.batchSize)).map
      fun jobs => measure (runCircuits circuits x.1 jobs)).foldl max 0

/-- The batches of the ceremonies of a tree, at most. -/
def ceremonyBatches (settings : Settings) : ℕ :=
  (chunks settings.batchSize topJobs).length ⊔
    ((chunks settings.batchSize (bottomJobs 0)).length +
      (chunks settings.batchSize (signJobs 0 (Vector.replicate V (digit 0)))).length)

/-- A bound on the rounds of one ceremony. -/
def ceremonyFuel (circuits : Circuits) (settings : Settings) : ℕ :=
  setupRounds + ceremonyBatches settings * maxBatch circuits settings (runRounds settings.mode)

section Budgets

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The rounds of one run of a tree on the network. -/
def treeFuel : ℕ := setupRounds + ceremonyFuel circuits settings

/-- The most rounds of the adversary in one game, with the vote rounds. -/
def gameRounds : ℕ :=
  setupRounds + (1 + runLimit * (1 + 2 ^ LAYER_HEIGHT) * (treeFuel circuits settings + 1))

/-- The hash budget `q` of an adversary.
The bounds on the hash calls of its start, of each round and of the forger hold on every path,
and their worst-case sum is at most `q`. -/
def HashBounded (A : Adversary hs C E) (q : ℕ) : Prop :=
  ∃ start step forge : ℕ, start + gameRounds circuits settings runLimit * step + forge ≤ q ∧
    IsQueryBoundP A.net.start (IsNetHash hs) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step) ∧
    (∀ out, IsQueryBoundP (A.forge out) (IsForgeHash hs C A.net.State) forge)

/-- The request budget `r` of an adversary.
Its forger makes at most `r` queries to the operators on every path. -/
def RequestBounded (A : Adversary hs C E) (r : ℕ) : Prop :=
  ∀ out, IsQueryBoundP (A.forge out) (IsForgeRequest hs C A.net.State) r

end Budgets

/-! ## The dealer as the reference of the honest run -/

/-- `KeyGen` of the dealer with the leaves of its top tree, and its bottom tree `b`, at each
operator. -/
def dealerDkg (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OracleComp (unifSpec + hs) (SetupOutputs C) := do
  let dealer ← Tsig.dealerKeyGen hash
  let leaves ← topLeaves hash dealer.publicParam dealer.top.chainEnds
  let bottom ← Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b
  pure fun i => (some (dealer.keys i), some (dealer.top, leaves), bottom)

/-! ## The state of the game -/

/-- The log of the signing requests. -/
structure SignLog (C : Committee) where
  /-- The one message that the honest operators sign at a leaf index, over all quorums and
  aborts. -/
  bound : LeafIndex → Option Message
  /-- The honest operators whose round 2 gave chain parts at a leaf index for a message. -/
  released : List (LeafIndex × Message × C.Party)

/-- The state of the game after the seed generation. -/
structure RealState (C : Committee) (σ : Type) where
  adversary : σ
  operators : C.Party → OperatorState C
  /-- The output of the kept top run of each operator, with the opened chain ends.
  The game records it, and no operator holds it. -/
  topOutput : C.Party → Option Tsig.TopTree
  runs : Tree → ℕ
  closed : Fin (2 ^ LAYER_HEIGHT) → Bool
  flag : Bool
  log : SignLog C

/-- The seeds of the game, namely `seed_T` at the first honest holder of `T` with keys. -/
def gameSeeds (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) (T : C.Term) : Seed :=
  match C.parties.find? fun i => i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.seed T)).getD zeroSeed
  | none => zeroSeed

/-- The parameter `P` at the first honest operator with keys. -/
def gameParam (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) : PublicParam :=
  match C.parties.find? fun i => i ∉ D.1 ∧ (keys i).isSome with
  | some i => ((keys i).map (·.publicParam)).getD ⟨0, 0⟩
  | none => ⟨0, 0⟩

/-- Two honest operators hold different seeds of a term, different pair keys or different
parameters. -/
def seedsDiffer (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) : Bool :=
  decide (∃ i j ki kj, i ∉ D.1 ∧ j ∉ D.1 ∧ keys i = some ki ∧ keys j = some kj ∧
    (ki.publicParam ≠ kj.publicParam ∨ (∃ T, i ∈ C.holders T ∧ j ∈ C.holders T ∧ ki.seed T ≠
        kj.seed T) ∨
      (i ≠ j ∧ ki.pairKey j ≠ kj.pairKey i)))

/-- The state after the seed generation with the outputs `keys` and its vote `ok`.
The flag holds when the seeds differ before the vote or when the kept keys split. -/
def seedState {σ : Type} (D : C.Coalition) (state : σ) (keys : C.Party → Option (Tsig.Keys C))
    (ok : Bool) :
    RealState C σ :=
  ⟨state, fun i => ⟨committed ok keys i, none, fun _ => none⟩, fun _ => none, fun _ => 0, fun _ =>
      false,
    seedsDiffer D keys || split D (committed ok keys), ⟨fun _ => none, []⟩⟩

/-- What an operator keeps of an output of `tree`.
It keeps its first output.
Of a top output it keeps the leaves and the root. -/
def OperatorState.keep (operator : OperatorState C) (output : Option TreeOutput) : Tree →
    OperatorState C
  | .top => { operator with top := operator.top <|> match output with
      | some (.top tree leaves) => some ⟨leaves, tree.root⟩
      | _ => none }
  | .bottom b =>
      { operator with bottom :=
          Function.update operator.bottom b (operator.bottom b <|> match output with
      | some (.bottom tree) => some tree
      | _ => none) }

/-- The opened top tree that the game records for an operator after a run of `tree`. -/
def recordTop (recorded : Option Tsig.TopTree) (held : Option HeldTop)
    (output : Option TreeOutput) :
    Tree → Option Tsig.TopTree
  | .top => match held, output with
      | none, some (.top tree _) => some tree
      | _, _ => recorded
  | .bottom _ => recorded

/-- Bottom tree `b` at the first honest operator that holds one. -/
def heldBottom (D : C.Coalition) (operators : C.Party → OperatorState C) (b : Fin
    (2 ^ LAYER_HEIGHT)) :
    Option Tsig.BottomTree :=
  (C.parties.find? fun i => i ∉ D.1 ∧ ((operators i).bottom b).isSome).bind fun i =>
      (operators i).bottom b

/-- The public outputs at the first honest operator that holds a top tree, namely `pk` from its keys
and its root, and the opened top tree that the game recorded for it. -/
def topHolder {σ : Type} (D : C.Coalition) (s : RealState C σ) : Option Tsig.PublicOutput :=
  match C.parties.find? fun i => i ∉ D.1 ∧ (s.operators i).top.isSome with
  | some i => match (s.operators i).keys, (s.operators i).top, s.topOutput i with
    | some keys, some held, some opened => some ⟨⟨held.root, keys.publicParam⟩, opened⟩
    | _, _, _ => none
  | none => none

/-! ## The runs of the trees -/

/-- A test of the honest outputs after a run of a tree, before its vote. -/
abbrev TreeMonitor (hs : OracleSpec ι) (C : Committee) :=
  (C.Party → Option (Tsig.Keys C)) → Tree → (C.Party → Option TreeOutput) → OracleComp
      (unifSpec + hs) Bool

/-- The test that never fails. -/
def noMonitor : TreeMonitor hs C := fun _ _ _ => pure false

/-- An honest operator has an output that is not the tree of the dealer of the signing side on the
seeds and the parameter of the game.
A top output also has the leaves of that tree. -/
def wrongOutput (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (D : C.Coalition) : TreeMonitor hs C :=
  fun keys tree outputs => do
    let seeds := gameSeeds D keys
    let publicParam := gameParam D keys
    let top ← Tsig.topTree hash publicParam seeds
    let reference : Option TreeOutput ← match tree with
      | .top => (fun leaves =>
          some (TreeOutput.top top leaves)) <$> topLeaves hash publicParam top.chainEnds
      | .bottom b => (fun bottom =>
          bottom.map TreeOutput.bottom) <$> Tsig.bottomTree hash publicParam seeds top b
    pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ reference))

/-- The monad of the game after the seed generation. -/
abbrev RealM (C : Committee) (σ : Type) (m : Type → Type) := StateT (RealState C σ) m

/-- A run of `tree` is allowed.
The tree has fewer than `runLimit` runs, an honest operator has no output of it, and a bottom
tree has no signing request. -/
def mayRun (runLimit : ℕ) {σ : Type} (D : C.Coalition) (s : RealState C σ) : Tree → Prop
  | .top => s.runs .top < runLimit ∧ ∃ i, i ∉ D.1 ∧ (s.operators i).top = none
  | .bottom b =>
      s.closed b = false ∧ s.runs (.bottom b) < runLimit ∧ ∃ i, i ∉ D.1 ∧
          (s.operators i).bottom b = none

/-- The state after a run of `tree` with the outputs `outputs`, the answer `bad` of the monitor
before the vote and the vote `ok`.
Each operator keeps its first output that a vote keeps.
The flag records the monitor on the outputs before the vote and a split after it. -/
def afterRun {σ : Type} (D : C.Coalition) (s : RealState C σ) (state : σ)
    (outputs : C.Party → Option TreeOutput)
    (bad ok : Bool) (tree : Tree) : RealState C σ :=
  ⟨state, fun i => (s.operators i).keep (committed ok outputs i) tree,
    fun i => recordTop (s.topOutput i) (s.operators i).top (committed ok outputs i) tree,
    Function.update s.runs tree (s.runs tree + 1), s.closed, s.flag || bad || split D
        (committed ok outputs), s.log⟩

/-! ## The signing requests on the held state -/

/-- The answer of an operator from its held state, by the round of the signing side on its keys.
It refuses in the coalition, without its keys, the top tree or the bottom tree of the leaf index,
and for `corrupt`.
It builds no tree. -/
def heldAnswer (H : Tsig.Hash C m) (coalition : C.Coalition) (operator : OperatorState C)
    (log : SignLog C) :
    (request : Tsig.Request C) → m (Tsig.OperatorSpec C request × SignLog C)
  | .corrupt _ => pure (none, log)
  | .tree _ => pure (none, log)
  | .round1 i J leafIndex message =>
      match operator.keys, operator.top, operator.bottom (Tsig.treeOf leafIndex) with
      | some keys, some _, some _ =>
          if i ∈ coalition.1 ∨ i ∉ J.1 ∨ (log.bound leafIndex).any (· ≠ message) then pure
              (none, log) else do
            let part ← Tsig.eval H keys i J (.randomizer .bottom leafIndex) message
            pure (some part,
                { log with bound := Function.update log.bound leafIndex (some message) })
      | _, _, _ => pure (none, log)
  | .round2 i J leafIndex message parts =>
      match operator.keys, operator.top, operator.bottom (Tsig.treeOf leafIndex) with
      | some keys, some _, some tree =>
          if i ∈ coalition.1 ∨ i ∉ J.1 ∨ log.bound leafIndex ≠ some message then pure
              (none, log) else do
            let own ← Tsig.eval H keys i J (.randomizer .bottom leafIndex) message
            let values ← Tsig.signRound2 H keys i J tree.commitments[Tsig.keyOf leafIndex]
                leafIndex message
              (Function.update parts i own)
            pure (values, if values.isSome then
              { log with released := log.released ++ [(leafIndex, message, i)] } else log)
      | _, _, _ => pure (none, log)

/-- The coalition and the honest operators whose round 2 gave chain parts at a leaf index for a
message. -/
def signersHeld (coalition : C.Coalition) (log : SignLog C) (leafIndex : LeafIndex)
    (message : Message) : Finset C.Party :=
  coalition.1 ∪ ((log.released.filter fun r => r.1 = leafIndex ∧ r.2.1 = message).map
      (·.2.2)).toFinset

/-- The signature that every honest quorum outputs at a leaf index for a message, from a held bottom
tree and `F` on the seeds of the game. -/
def heldSignature (H : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tsig.BottomTree) (leafIndex : LeafIndex) (message : Message) : m
        (Option Signature) := do
  let opened ← Tsig.F H seeds (.randomizer .bottom leafIndex)
  let some (randomizer, x) ← Tsig.signCodeword H publicParam tree.commitments[Tsig.keyOf leafIndex]
    leafIndex message opened | return none
  let rows := tree.cpk[Tsig.keyOf leafIndex]
  let chainValues ← ofFnInOrder V fun l =>
    if x[l].val < CHAIN_LENGTH - 1 then
      (fun value => Tsig.unmask rows[l] x[l] value) <$> Tsig.F H seeds
          (.chain .bottom leafIndex l x[l])
    else pure rows[l].2.2
  let path ← Tsig.treePath H publicParam .bottom tree.ends leafIndex.toNat
  return some ⟨leafIndex, ⟨randomizer, chainValues, path⟩, tree.topSignature⟩

/-- The win test of the real game.
A verified forgery wins if the coalition and the round-2 releases are fewer than `t` operators,
or if it differs from the signature that the first held bottom tree of its leaf index gives.
With no held tree it differs. -/
def checkHeld {σ : Type} (H : Tsig.Hash C m) (coalition : C.Coalition) (s : RealState C σ)
    (publicKey : PublicKey)
    (forgery : Tsig.Forgery) : m Bool := do
  let verified ← verifyWith H.lanes publicKey forgery.message forgery.signature
  let leafIndex := forgery.signature.leafIndex
  let fresh ← if (signersHeld coalition s.log leafIndex forgery.message).card < C.t then pure true
      else
    match heldBottom coalition s.operators (Tsig.treeOf leafIndex) with
    | none => pure true
    | some tree => do
        let honest ← heldSignature H publicKey.publicParam (gameSeeds coalition fun i =>
            (s.operators i).keys) tree
          leafIndex forgery.message
        pure (decide (honest ≠ some forgery.signature))
  pure (verified && fresh)

/-! ## The runs on the network -/

variable (Ro : Roles hs m) (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits)
    (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ) (program : C.Party → OperatorState C → Tree → PartyM hs C E
      RealSpec TreeOutput)

/-- One run of `tree` on the network, as the programs `program` of the honest operators against the
coalition `D`, and its vote.
Each operator keeps its first output.
The flag records `monitor` on the outputs before the vote and a split after it. -/
def treeRun (A : NetAdversary hs C E) (monitor : TreeMonitor hs C)
    (tree : Tree) : RealM C A.State m Unit := do
  let s ← get
  let (state, outputs) ← StateT.lift (executePhase Ro D A (treeFuel circuits settings) s.adversary
      fun i =>
    program i (s.operators i) tree)
  let bad ← StateT.lift (Ro.honest (monitor (fun i => (s.operators i).keys) tree outputs))
  let (state, ok) ← StateT.lift (voteRound Ro D A state fun i => (outputs i).bind
      (treeVote hash tree))
  set (afterRun D s state outputs bad ok tree)

/-- At most `count` runs of `tree`, each while a run is allowed. -/
def treeRuns (A : NetAdversary hs C E) (monitor : TreeMonitor hs C)
    (tree : Tree) : ℕ → RealM C A.State m Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      treeRun Ro hash circuits settings D program A monitor tree
      treeRuns A monitor tree count

/-- A signing request to operator `i` at a leaf index.
It ends the runs of the bottom tree of the index. -/
def signRequest {σ : Type} (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C) :
    RealM C σ m (Tsig.OperatorSpec C request) := do
  modify fun s => { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
  let s ← get
  let (answer, log) ← StateT.lift (Ro.honest (heldAnswer hash.toHash D
      (s.operators i) s.log request))
  set { s with log := log }
  pure answer

/-- A request of bottom tree `b`.
It runs the tree once if a run is allowed, and it gives the first held output with the opened
randomizer value of its top key. -/
def treeRequest (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (b : Fin
    (2 ^ LAYER_HEIGHT)) :
    RealM C A.State m (Option (Tsig.BottomTree × Digest)) := do
  treeRuns Ro hash circuits settings D runLimit program A monitor (.bottom b) 1
  let s ← get
  match heldBottom D s.operators b with
  | some tree => do
      let opened ← StateT.lift (Ro.honest (Tsig.F hash.toHash (gameSeeds D fun i =>
          (s.operators i).keys)
        (.randomizer .top (topKey b))))
      pure (some (tree, opened))
  | none => pure none

/-- The operators of the real game.
`corrupt` gives nothing, `tree b` requests a run if allowed, and each honest operator signs from
its held state. -/
def realOracles (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) :
    QueryImpl (Tsig.OperatorSpec C) (RealM C A.State m) := fun request =>
  match request with
  | .corrupt _ => pure none
  | .tree b => treeRequest Ro hash circuits settings D runLimit program A monitor b
  | .round1 i J leafIndex message =>
      signRequest Ro hash D i leafIndex (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts =>
      signRequest Ro hash D i leafIndex (.round2 i J leafIndex message parts)

/-- The oracles of the forger, namely its coins and hash calls, the operators and its state cell. -/
def forgeImpl (A : Adversary hs C E) (monitor : TreeMonitor hs C) :
    QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        (RealM C A.net.State m) := fun t =>
  match t with
  | .inl t => StateT.lift (Ro.adversary (liftM ((unifSpec + hs).query t)))
  | .inr (.inl request) =>
      realOracles Ro hash circuits settings D runLimit program A.net monitor request
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The signing phase on the key of the first honest holder of a top tree, with no win if there is
none. -/
def signingPhase (A : Adversary hs C E) (monitor : TreeMonitor hs C) : RealM C A.net.State m
    Bool := do
  match topHolder D (← get) with
  | none => pure false
  | some out => do
      let forgery ← simulateQ (forgeImpl Ro hash circuits settings D runLimit program A monitor)
          (A.forge out)
      let s ← get
      StateT.lift (Ro.honest (checkHeld hash.toHash D s out.publicKey forgery))

/-- The run of the game, namely the seed generation of the honest programs `seedGen` against the
coalition `D` and its vote, the runs of the top tree with the tree programs `program` and the
signing phase.
It gives the win, the seed vote and the last state, with the flag of the monitor. -/
def gameRun (A : Adversary hs C E) (monitor : TreeMonitor hs C) : m
    (Bool × Bool × RealState C A.net.State) := do
  let state ← Ro.adversary A.net.start
  let (state, keys) ← executePhase Ro D A.net setupRounds state fun i =>
    (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound Ro D A.net state fun i => (keys i).map fun k => hash.voteSeed
      k.publicParam
  let (win, s) ← (do
      treeRuns Ro hash circuits settings D runLimit program A.net monitor .top runLimit
      signingPhase Ro hash circuits settings D runLimit program A monitor).run
          (seedState D state keys ok)
  pure (win, ok, s)

/-! ## The games -/

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The signing game with the real DKG in the place of the dealer.
The coalition `D` is fixed before the seed generation for the life of the keys. -/
def dkgGame (A : Adversary hs C E) : OracleComp (unifSpec + hs) Bool :=
  (·.1) <$> gameRun publicRoles hash circuits settings D runLimit
      (treeProgram hash K circuits settings) A noMonitor

/-- The game of inconsistent seeds, a wrong output of a tree or a split.
The tests on the seeds and on the outputs read the values before their vote, and the test of a
split reads the kept values. -/
def dkgTreeGame (A : Adversary hs C E) : OracleComp (unifSpec + hs) Bool :=
  (·.2.2.flag) <$> gameRun publicRoles hash circuits settings D runLimit
      (treeProgram hash K circuits settings) A (wrongOutput hash.toHash D)

/-- The empty coalition. -/
def noCoalition : C.Coalition := ⟨∅, by simp⟩

/-- The adversary of an honest run on the network.
It sends nothing. -/
def honestNet : NetAdversary hs C E := ⟨Unit, pure (), fun _ _ => pure ((), fun _ _ => none)⟩

/-- The honest run of the seed generation, of the top tree and of bottom tree `b` with the tree
programs `program`, with no corrupt operator, the three votes and at most `runLimit` runs of
each tree. -/
def honestDkgWith (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (unifSpec + hs) (SetupOutputs C) := do
  let net : NetAdversary hs C E := honestNet
  let (state, keys) ← executePhase publicRoles noCoalition net setupRounds () fun i =>
    (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound publicRoles noCoalition net state fun i =>
      (keys i).map fun k => hash.voteSeed k.publicParam
  let (_, s) ← (do
      treeRuns publicRoles hash circuits settings noCoalition runLimit program net noMonitor .top
          runLimit
      treeRuns publicRoles hash circuits settings noCoalition runLimit program net noMonitor
          (.bottom b) runLimit).run
    (seedState noCoalition state keys ok)
  pure fun i => ((s.operators i).keys,
    (s.topOutput i).bind fun opened => (s.operators i).top.map fun held => (opened, held.leaves),
    (s.operators i).bottom b)

/-- The honest run of the seed generation, of the top tree and of bottom tree `b`, with no corrupt
operator, the three votes and at most `runLimit` runs of each tree. -/
def honestDkg (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (unifSpec + hs) (SetupOutputs C) :=
  honestDkgWith hash circuits settings runLimit (treeProgram hash K circuits settings) b

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The probability that a game outputs `true` when its hash oracles are lazy from `cache`. -/
def accepts (cache : hs.QueryCache) (game : OracleComp (unifSpec + hs) Bool) : ℝ :=
  (Pr{let b ← runIn (lazyFrom cache) game}[b = true]).toReal

end ThresholdLeanXmss.Dkg
