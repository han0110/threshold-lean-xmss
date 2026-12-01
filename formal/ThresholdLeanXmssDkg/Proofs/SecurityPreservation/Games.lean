module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Signer
public import ThresholdLeanXmssDkg.Proofs.Reduction
public import ThresholdLeanXmssDkg.Proofs.SeedGen.StreamWorld
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenAlias

/-!
# The games of the hops of `dkgSecurityPreservation`

The games between `dkgTsigGame` and `Tsig.game` of the forger, as programs of the world.
`refGame` is the real game with the answers of a dealer on the seeds of the game.
`dealtGame m` has the seed generation of the simulator with the keys of `prawnsKeyGen` and the same
rest, in the mode `m`.
`tableNet` and `tableRest` are the adversary and the distinguisher of the seed generation claim.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The mode of the rest of a game. With `skip`, bottom tree `b` runs only when the search of the
dealer for `b` succeeds. Run number `r` of `tree` is an emulated run when `r < emulated tree`. -/
structure Mode where
  skip : Bool
  emulated : Tree → ℕ

/-- The mode of the real runs. -/
def Mode.real : Mode := ⟨false, fun _ => 0⟩

/-- The monad of a game of the world after the seed generation. -/
abbrev WorldRealM (hs : OracleSpec ι) (C : Committee) (σ : Type) :=
  RealM C σ (OracleComp (WorldSpec (RoSpec hs C)))

/-- A call of an honest operator on the free copy. -/
def realLift {σ β : Type} (oa : OracleComp (LocalSpec hs C) β) : WorldRealM hs C σ β :=
  StateT.lift (free oa)

/-- A step of the signing oracles of the dealer on the free copy. -/
def signLift {σ β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β) :
    StateT (TsigState C) (WorldRealM hs C σ) β :=
  StateT.mk fun st => realLift (x.run st)

/-- The keys of an operator with no output. -/
def noKeys : Tsig.Keys C := ⟨⟨0, 0⟩, fun _ => zeroSeed, fun _ => zeroSeed⟩

/-- The state after the seed generation with the outputs `keys`.
The flag holds when the seeds differ. -/
def startState {σ : Type} (D : C.Coalition) (state : σ) (keys : C.Party → Option (Tsig.Keys C)) :
    RealState C σ :=
  ⟨state, fun i => ⟨keys i, none, fun _ => none⟩, fun _ => none, fun _ => 0, fun _ => false,
    seedsDiffer D keys, ⟨fun _ => none, []⟩⟩

/-- The state after the vote of the seed generation, from the state `s` before the vote, the state
`state` of the adversary after the vote and the decision `ok`. The operators keep their keys after
the vote, and the flag also holds for a split, as in `seedState`. -/
def votedStart {σ : Type} (D : C.Coalition) (s : RealState C σ) (state : σ) (ok : Bool) :
    RealState C σ :=
  { s with
    adversary := state
    operators := fun i =>
      { s.operators i with keys := committed ok (fun j => (s.operators j).keys) i }
    flag := s.flag || split D (committed ok fun j => (s.operators j).keys) }

/-- The state after the vote from `startState` is `seedState`. -/
theorem votedStart_startState {σ : Type} (D : C.Coalition) (state state' : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    votedStart D (startState D state keys) state' ok = seedState D state' keys ok := rfl

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- The probability that a game gives `true` in `streamWorld`, from the empty caches. -/
def streamAccepts (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let r ← (simulateQ (streamWorld prims D) game).run (∅, ∅)}[r.1 = true]).toReal

end World

variable (prims : Primitives hs C) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## The dealer of the world -/

/-- The dealer on the parameter `publicParam`, the seeds `seeds` and the keys `dealt`, with its top
tree, as `Tsig.dealerKeyGen` builds it. -/
def worldDealer {σ : Type} (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) :
    WorldRealM hs C σ (Dealt C (OracleComp (LocalSpec hs C))) := do
  let top ← realLift (Tsig.topTree prims.hash.toHash publicParam seeds)
  pure (dealtWith prims.hash.toHash publicParam seeds dealt top)

/-- The answer of the dealer to `tree b`, with no state, as `tsigOracles` gives it. -/
def dealerTree {σ : Type} (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) : WorldRealM hs C σ (Option (Tsig.BottomTree × Digest)) := do
  let some tree ← realLift (dealer.bottom b) | pure none
  pure (some (tree, ← realLift (dealer.value (.randomizer .top (topKey b)))))

/-! ## The runs -/

/-- One emulated run of `tree` in the world, as `emulatedRun` of `Reduction.lean`, with its vote.
The emulated operator `i` has the keys `emu i` and the kept outputs of operator `i`. -/
def worldEmulatedRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (openings : List (List (List Bit)))
    (randomizer : Randomizer) (tree : Tree) : WorldRealM hs C net.State Unit := do
  let s ← get
  let buildingBlocks := shiftedBuildingBlocks prims.hash K circuits settings D (gameParam D emu)
    (gameSeeds D emu) openings
  let (state, outputs) ← StateT.lift (executePhase worldRoles D net (treeFuel circuits settings)
    s.adversary fun i =>
      emulatedProgram prims.hash K circuits settings buildingBlocks randomizer i
        ⟨emu i, (s.operators i).top, (s.operators i).bottom⟩ tree)
  let (state, ok) ← StateT.lift (voteRound worldRoles D net state fun i =>
    (outputs i).bind (treeVote prims.hash tree))
  set (afterRun D s state outputs false ok tree)

/-- One run of `tree` in the mode `m`. An emulated run takes its openings and its randomizer from
the
dealer. An emulated run of a bottom tree with a failed search of the dealer does nothing. -/
def secRun (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) : WorldRealM hs C net.State Unit := do
  let s ← get
  if s.runs tree < m.emulated tree then do
    let dealer ← worldDealer prims (σ := net.State) publicParam seeds dealt
    match tree with
    | .top =>
        worldEmulatedRun prims K circuits settings D net emu (topLeak settings dealer.top) ⟨0, 0⟩
          .top
    | .bottom b => do
      let answer ← dealerTree dealer b
      match answer with
      | some (bottom, ρ) =>
          worldEmulatedRun prims K circuits settings D net emu (bottomLeak settings b bottom ρ)
            bottom.topSignature.randomizer (.bottom b)
      | none => pure ()
  else
    treeRun worldRoles prims.hash circuits settings D (treeProgram prims.hash K circuits settings)
      net noMonitor tree

/-- At most `count` runs of `tree` in the mode `m`, each while a run is allowed, as `treeRuns`. -/
def secRuns (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) : ℕ → WorldRealM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      secRun prims K circuits settings m D net publicParam seeds dealt emu tree
      secRuns m D net publicParam seeds dealt emu tree count

/-! ## The signing phase with the answers of the dealer -/

/-- A request of bottom tree `b`, as `emulatedTreeRequest`. The dealer answers first. In the mode
`skip` the tree runs only when the dealer gave a tree. The answer is the output of the first honest
holder with the randomizer value of the dealer. -/
def secTreeRequest (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    StateT (TsigState C) (WorldRealM hs C net.State) (Option (Tsig.BottomTree × Digest)) := do
  let answer : Option (Tsig.BottomTree × Digest) ← signLift (treeOracle dealer b)
  if m.skip = false ∨ answer.isSome then
    StateT.lift (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu
      (.bottom b) 1)
  let s ← StateT.lift get
  match heldBottom D s.operators b, answer with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- A signing request to operator `i` at leaf index `e`, as `emulatedSignRequest`. It ends the runs
of the bottom tree of `e`. An operator with keys, a top tree and an output of the bottom tree of `e`
answers with the oracle of the dealer. -/
def secSignRequest {σ : Type} (dealer : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party)
    (e : LeafIndex) (request : Tsig.Request C) :
    StateT (TsigState C) (WorldRealM hs C σ) (Tsig.OperatorSpec C request) := do
  StateT.lift (modify fun s : RealState C σ =>
    { s with closed := Function.update s.closed (Tsig.treeOf e) true })
  let s ← StateT.lift get
  match (s.operators i).keys, (s.operators i).top, (s.operators i).bottom (Tsig.treeOf e) with
  | some _, some _, some _ => signLift (tsigOracles prims.hash.toHash dealer request)
  | _, _, _ => pure (noAnswer request)

/-- The signing oracles with the answers of the dealer, as `forgeOracles`. -/
def secOracles (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl (Tsig.OperatorSpec C) (StateT (TsigState C) (WorldRealM hs C net.State)) := fun q =>
  match q with
  | .corrupt i => pure (noAnswer (.corrupt i))
  | .tree b =>
      secTreeRequest prims K circuits settings runLimit m D net publicParam seeds dealt emu dealer b
  | .round1 i J e message => secSignRequest prims dealer i e (.round1 i J e message)
  | .round2 i J e message parts => secSignRequest prims dealer i e (.round2 i J e message parts)

/-- The signing phase with the answers of the dealer. With no honest holder of a top tree the
adversary does not win. `forge` gets the public key and the top tree of the dealer, and the win test
is `forgeryWins` on the dealer. -/
def secSigning (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) : WorldRealM hs C A.net.State Bool := do
  let s ← get
  match topHolder D s with
  | none => pure false
  | some _ => do
    let dealer ← worldDealer prims (σ := A.net.State) publicParam seeds dealt
    let forger : QueryImpl (LocalSpec hs C) (StateT (TsigState C) (WorldRealM hs C A.net.State)) :=
      fun t => StateT.lift (StateT.lift
        (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
    let cell : QueryImpl (StateSpec A.net.State)
        (StateT (TsigState C) (WorldRealM hs C A.net.State)) := fun q =>
      match q with
      | .read => StateT.lift ((·.adversary) <$> (get : WorldRealM hs C A.net.State _))
      | .write state =>
          StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
    let (forgery, st) ← (simulateQ
      (forger + (secOracles prims K circuits settings runLimit m D A.net publicParam seeds dealt emu
        dealer + cell))
      (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)).run (tsigStart D.1)
    realLift (forgeryWins prims.hash.toHash dealer st forgery)

/-- The rest of a game after the seed generation, namely the vote of the seed generation on the keys
of the state, the runs of the top tree and the signing phase, in the mode `m`. After the vote the
emulated operators keep `committed ok emu`. -/
def secRest (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) : WorldRealM hs C A.net.State Bool := do
  let s ← get
  let (state, ok) ← StateT.lift (voteRound worldRoles D A.net s.adversary fun i =>
    ((s.operators i).keys).map fun k => prims.hash.voteSeed k.publicParam)
  set (votedStart D s state ok)
  secRuns prims K circuits settings runLimit m D A.net publicParam seeds dealt (committed ok emu)
    .top runLimit
  secSigning prims K circuits settings runLimit m D A publicParam seeds dealt (committed ok emu)

/-! ## The games -/

/-- The seed generation of the simulator in the world, `idealExecution` of `FseedGen` with
`seedGenSimulator` and the keys of `prawnsKeyGen`. The emulated operators run `seedGenWith` on
fresh parts. The cells of `P` and of the seeds and pair keys that a corrupt operator holds get the
values of the dealer. -/
def worldSeedGen (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C))
      (net.State × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) ×
        (C.Party → Option (Tsig.Keys C))) := do
  let (state, early) ← observe net.start
  let (publicParam, seeds, dealt) ← free (liftComp (prawnsKeyGen (C := C)) _)
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps worldRoles D fun i =>
    (seedGenWith prims.hash i (parts i) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let ((state, steps, sent), calls) ← (stepRound observedRoles D net state steps).run
  let log := early ++ calls
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (extractReveal prims .seedGen log sent j i) i j
    else parts j
  let high ← free (liftComp ($ᵗ Seed) _)
  let _ ← programSeed prims (.derive .seedGen .parameter (C.parties.map fun j =>
    (view (seedGenFirstHonest D Finset.univ) j).parameter)) (seedGenFullParameter high publicParam)
  let _ ← C.terms.mapM fun T => match (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T) with
    | some j =>
      programSeed prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (seedGenFirstHonest D (C.holders T)) k).term T)) ((dealt j).seed T)
    | none => pure true
  let _ ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      programSeed prims (.derive .seedGen .pair
        [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((dealt j).pairKey i)
    else pure true
  let ((state, keys), _) ← (executeRounds observedRoles D net (setupRounds - 1) state steps).run
  pure (state, publicParam, seeds, dealt, keys)

/-- The game with the keys of the dealer in the mode `m`, with the parameter, the seeds and the keys
of the dealer and the keys of the emulated operators. An honest operator holds the key of the dealer
when its emulated operator ends the seed generation with keys. -/
def dealtRun (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C))
      (Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) ×
        (C.Party → Option (Tsig.Keys C))) := do
  let (state, publicParam, seeds, dealt, emu) ← worldSeedGen prims D A.net
  let keys := fun i => (emu i).map fun _ => dealt i
  let win ← (secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu).run'
    (startState D state keys)
  pure (win, publicParam, seeds, dealt, emu)

/-- The game with the keys of the dealer in the mode `m`. -/
def dealtGame (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  (·.1) <$> dealtRun prims K circuits settings runLimit m D A

/-! ## The adversary and the distinguisher with a private table -/

/-- A setup input of the class of the seed generation. -/
def isSeedGenQuery : SetupQuery C → Bool
  | .commit .seedGen _ _ _ => true
  | .derive .seedGen _ _ => true
  | .sharedKeys .seedGen _ => true
  | _ => false

/-- A cell of the class of the seed generation. -/
def IsSeedGenCell (t : ι) : Prop :=
  ∃ q : SetupQuery C, isSeedGenQuery q = true ∧ prims.setupCell q = t

section Table

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The local oracles with a private table. A call of `H` in the class of the seed generation and
each sampling go to the outer oracles. Each other call of `H` and each call of `PRG` get their
answer
from the table, with the fixed table of `prims` on its inputs. -/
def tableLocal :
    QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (LocalSpec hs C))) :=
  fun t => match t with
  | .inl n => StateT.lift (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) (.inl n)))
  | .inr (.inl q) =>
      if IsSeedGenCell prims q then
        StateT.lift (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q))))
      else StateT.mk fun s => liftComp ((prims.hashAnswer q).run s) (LocalSpec hs C)
  | .inr (.inr x) => StateT.mk fun s => liftComp ((prims.prgAnswer x).run s) (LocalSpec hs C)

/-- The adversary `net` with a private table in its state. -/
def tableNet (net : NetAdversary (RoSpec hs C) C E) : NetAdversary (RoSpec hs C) C E where
  State := net.State × hs.QueryCache
  start := (simulateQ (tableLocal prims) net.start).run ∅
  round st sent := do
    let ((state, out), table) ← (simulateQ (tableLocal prims) (net.round st.1 sent)).run st.2
    pure ((state, table), out)

/-- The world on a private table and a private table of the hidden streams, over the outer local
oracles. Both copies use `tableLocal`. A free stream under a hidden name is a lazy uniform table. A
programming query gives `false`. -/
def tableWorld (D : C.Coalition) :
    QueryImpl (WorldSpec (RoSpec hs C))
      (StateT (hs.QueryCache × HiddenCache C) (OracleComp (LocalSpec hs C))) := fun t =>
  let onTable := fun {α : Type} (m : StateT hs.QueryCache (OracleComp (LocalSpec hs C)) α) =>
    (StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> m.run st.1 :
      StateT (hs.QueryCache × HiddenCache C) (OracleComp (LocalSpec hs C)) α)
  match t with
  | .inl (.inl t) => onTable (tableLocal prims t)
  | .inl (.inr _) => pure false
  | .inr (.inr (.inr x)) =>
      if Hidden D x.1.1 then StateT.mk fun st => (fun r => (r.1, (st.1, r.2))) <$>
        liftComp (((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle x).run st.2)
          (LocalSpec hs C)
      else onTable (tableLocal prims (.inr (.inr x)))
  | .inr t => onTable (tableLocal prims t)

end Table

end ThresholdLeanXmssSecurity.DkgSecurityProof
