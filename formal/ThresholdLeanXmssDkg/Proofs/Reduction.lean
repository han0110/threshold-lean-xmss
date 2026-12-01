module

public import ThresholdLeanXmssDkg.Proofs.Streams
public import ThresholdLeanXmssDkg.Proofs.Encoding

/-!
# Proofs: the forger of the signing game with the dealer

`dkgReduction` turns an adversary of `dkgGame` into a forger of `Tsig.game`, as the proofs of
Lemmas 3 to 5 of Gurkan and others build one.
It plays the honest operators with an own table for the byte inputs of the setup, ideal streams
under the keys that the coalition lacks, and the simulator of an MPC run of GS20, Theorem 2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 digestEquiv)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The emulated runs of the trees -/

/-- The openings of each batch of a run of the top tree, from the top tree of the dealer. -/
def topLeak (settings : Settings) (top : Tsig.TopTree) : List (List (List Bit)) :=
  chunks settings.batchSize (topJobs.map fun job => match job.kind with
    | .chainEnd e l => bitsOfDigest (top.ends e.toNat)[l]
    | _ => [])

/-- The openings of each batch of a run of bottom tree `b`, from the answer `(tree, ρ)` of `tree
b`. -/
def bottomLeak (settings : Settings) (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)
    (ρ : Digest) : List (List (List Bit)) :=
  chunks settings.batchSize ((bottomJobs b).map fun job => match job.kind with
    | .chainRow e l =>
        let row := (tree.cpk[e.toNat % 2 ^ LAYER_HEIGHT]?.getD (Vector.replicate V
            (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)))[l]
        bitsOfDigest row.1 ++ bitsOfDigest row.2.1 ++ bitsOfDigest row.2.2
    | .commitment e => bitsOfDigest (tree.commitments[e.toNat % 2 ^ LAYER_HEIGHT]?.getD ⟨0, 0⟩)
    | .randomizer => bitsOfDigest ρ
    | _ => []) ++
  chunks settings.batchSize ((List.finRange V).map fun l => bitsOfDigest
      tree.topSignature.chainValues[l])

section Emulation

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (D : C.Coalition)

/-- A job in the clear on all seeds, by its circuit. -/
def evalJob (publicParam : PublicParam) (seeds : C.Term → Seed) (job : Job) : OracleComp
    (unifSpec + hs) (List Bit) := do
  let values ← job.points.mapM (Tsig.F hash.toHash seeds)
  pure ((circuits publicParam job.kind).eval (values.flatMap bitsOfDigest))

/-- `ceremonyOutput` of bottom tree `b` with `randomizer` in the place of the randomizer search. -/
def bottomOutputWith {m : Type → Type} [Monad m] (H : Tsig.Hash C m) (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (randomizer : Randomizer) : m (Option TreeOutput) := do
  let some outputs ← run (bottomJobs b) | pure none
  let (cpk, commitments, _) := bottomOpened outputs
  let unsigned : Tsig.BottomTree :=
    ⟨cpk, commitments, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT
        ⟨0, 0⟩⟩⟩
  let root ← Tsig.treeRoot H publicParam .bottom unsigned.ends b.val
  let digest ← messageDigest H.lanes publicParam .top (topKey b) root.toArray randomizer
  let some x := codeword? digest | pure none
  let some values ← run (signJobs b x) | pure none
  let path ← heldPath H publicParam held b
  let signature : LayerSignature := ⟨randomizer, Vector.ofFn fun l => digestAt
      (values.getD l.val []) 0, path⟩
  let topRoot ← layerRoot H.lanes publicParam .top b.val root.toArray signature
  if topRoot ≠ some held.root then pure none else
  pure (some (.bottom ⟨cpk, commitments, root, signature⟩))

/-- `newTreeWith` for bottom tree `b` with `bottomOutputWith`. -/
def newBottomWith (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs C E RealSpec)
    (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT)) (randomizer : Randomizer) :
    PartyM hs C E RealSpec TreeOutput := do
  let some output ← (bottomOutputWith (ceremonyHash hash) keys.publicParam
      (ceremonyRun hash K circuits settings buildingBlocks i keys) held b randomizer).run'
          (0, 0) | failure
  pure output

/-- The building blocks of an emulated run, after the simulator of GS20, Theorem 2. The opening of
batch `k` shifts the first lacked term by `openings` and the clear outputs (MPClan, Appendix B). -/
def shiftedBuildingBlocks (publicParam : PublicParam) (seeds : C.Term → Seed) (openings : List
    (List (List Bit)))
    (ctx : Context C) (k : ℕ) (batch : List Job) : RunBuildingBlocks hs C E RealSpec :=
  { realRunBuildingBlocks hash K ctx settings.mode with
    output := fun v count => do
      let clear ← StateT.lift (localStep (batch.mapM (evalJob hash circuits publicParam seeds)))
      let shift := fun g => ((openings.getD k []).flatten.getD g 0) + (clear.flatten.getD g 0)
      StateT.lift (openRep hash K ctx (fun T g => if lackedTerm D.1 = some T then v T g + shift g
          else v T g) count) }

/-- `treeProgram` with `buildingBlocks`, and for a bottom tree with the randomizer of the dealer in
the place of the search. -/
def emulatedProgram (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs C E RealSpec)
    (randomizer : Randomizer) (i : C.Party) (operator : OperatorState C) : Tree → PartyM hs C E
        RealSpec TreeOutput
  | .top => match operator.keys with
    | some keys => newTreeWith hash K circuits settings buildingBlocks i keys emptyHeld .top
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some held =>
        newBottomWith hash K circuits settings buildingBlocks i keys held b randomizer
    | _, _ => failure

variable {m : Type → Type} [Monad m] (Ro : Roles hs m) (runLimit : ℕ)

/-- One emulated run of `tree`, as `treeRun`, with the openings and the randomizer of the dealer and
no monitor. -/
def emulatedRun (A : NetAdversary hs C E) (openings : List (List (List Bit)))
    (randomizer : Randomizer)
    (tree : Tree) : RealM C A.State m Unit := do
  let s ← get
  let keys := fun i => (s.operators i).keys
  let buildingBlocks := shiftedBuildingBlocks hash K circuits settings D (gameParam D keys)
      (gameSeeds D keys) openings
  let (state, outputs) ← StateT.lift (executePhase Ro D A (treeFuel circuits settings) s.adversary
      fun i =>
    emulatedProgram hash K circuits settings buildingBlocks randomizer i (s.operators i) tree)
  let (state, ok) ← StateT.lift (voteRound Ro D A state fun i => (outputs i).bind
      (treeVote hash tree))
  set (afterRun D s state outputs false ok tree)

/-- At most `count` emulated runs of `tree`, as `treeRuns`. -/
def emulatedRuns (A : NetAdversary hs C E) (openings : List (List (List Bit)))
    (randomizer : Randomizer)
    (tree : Tree) : ℕ → RealM C A.State m Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      emulatedRun hash K circuits settings D Ro A openings randomizer tree
      emulatedRuns A openings randomizer tree count

end Emulation

/-! ## The state of the forger -/

/-- The oracles of the emulated setup, namely coins and the byte oracle of the signing game. -/
abbrev SetupSpec := unifSpec + HashSpec

/-- The oracles of a forger of the signing game. -/
abbrev ForgerSpec (C : Committee) := SetupSpec + Tsig.OperatorSpec C

/-- The state of the forger, namely its own tables of the setup hashes on bytes and on the typed
oracle, the ideal streams under the keys that the coalition lacks, and the logs of the setup
calls of the adversary. -/
structure TableState (C : Committee) where
  table : HashSpec.QueryCache
  typed : (TypedSetupSpec C).QueryCache
  streams : (StreamInput C →ₒ Bit).QueryCache
  log : List (HashInput × HashOutput)
  typedLog : List (SetupQuery C × HashOutput)

/-- The monad of the emulated setup.
It has no query to the operators. -/
abbrev SetupM (C : Committee) := StateT (TableState C) (OracleComp SetupSpec)

/-- The monad of the forger. -/
abbrev TableM (C : Committee) := StateT (TableState C) (OracleComp (ForgerSpec C))

/-- A query of coins or of the byte oracle to the signing game. -/
def forwardCall (t : SetupSpec.Domain) : SetupM C (SetupSpec.Range t) := StateT.lift (liftM
    (SetupSpec.query t))

/-- How the forger answers the oracles of the world of a claim.
`call logged` answers a call, and logs a setup call of the adversary.
`extract` reads a reveal from the log, and `writeDerived` programs the cell of a derived key if
it is empty. -/
structure ForgerWorld (hs : OracleSpec ι) (C : Committee) where
  hash : Hash C (OracleComp (unifSpec + hs))
  call : Bool → QueryImpl (unifSpec + hs) (SetupM C)
  extract : TableState C → Phase → List Seed → C.Party → C.Party → List Seed
  writeDerived : TableState C → Phase → KeyKind → List Seed → Seed → TableState C

/-- A call in the world of the forger with the stream oracle.
A stream under a key that the coalition lacks is uniform (CDI05, and GS20, Lemma 4, Hybrid 2). -/
def ForgerWorld.streamCall (w : ForgerWorld hs C) (logged : Bool) :
    QueryImpl (unifSpec + StreamWorld hs C) (SetupM C) := fun t =>
  match t with
  | .inl n => w.call logged (.inl n)
  | .inr (.inl x) => w.call logged (.inr x)
  | .inr (.inr x) => StateT.mk fun s => do
      let (y, streams) ← (liftM (((StreamInput C →ₒ Bit).randomOracle x).run s.streams : ProbComp
          _) :
        OracleComp SetupSpec _)
      pure (y, { s with streams := streams })

/-- The adversary and the emulated honest operators in the world of the forger. -/
def ForgerWorld.roles (w : ForgerWorld hs C) : Roles (StreamWorld hs C) (SetupM C) :=
  ⟨fun oa => simulateQ (w.streamCall true) oa, fun oa => simulateQ (w.streamCall false) oa⟩

/-- The hash calls of the emulated honest operators, with each stream under a hidden key from the
ideal streams of the forger. -/
def ForgerWorld.emulatedHash (w : ForgerWorld hs C) (D : C.Coalition) :
    Hash C (OracleComp (unifSpec + StreamWorld hs C)) :=
  hiddenHash w.hash D

/-! ## The world on bytes -/

/-- A hash call on the own table, lazy on private coins. -/
def tableCall (input : HashInput) : SetupM C HashOutput :=
  StateT.mk fun s => do
    let (y, table) ← (liftM ((HashSpec.randomOracle input).run s.table : ProbComp _) : OracleComp
        SetupSpec _)
    pure (y, { s with table := table })

/-- A call of coins or of the byte oracle.
A hash call on a setup input goes to the own table, and to the log when the adversary makes it
(CDG+18, Section 3).
Each other call goes to the signing game. -/
def byteCall (logged : Bool) : QueryImpl SetupSpec (SetupM C) := fun t =>
  match t with
  | .inl n => forwardCall (.inl n)
  | .inr input =>
      if ∃ q : SetupQuery C, setupBytes q = input then do
        let y ← tableCall input
        if logged then modify fun s => { s with log := s.log ++ [(input, y)] }
        pure y
      else forwardCall (.inr input)

/-- The 32-byte value of an answer of the byte oracle, as the scheme reads it. -/
def seedOfOutput (y : HashOutput) : Seed := Lanes4.read ⟨(digestEquiv y).toArray⟩ 0

/-- The answer of the byte oracle that the scheme reads as a 32-byte value. -/
def outputOfSeed (seed : Seed) : HashOutput := digestEquiv.symm seed.bytes

/-- The reveal of corrupt operator `j` to `i`, from the first logged call that is a commit input of
`j` to `i` with the commitment that `j` sent (CDG+18, Theorem 6). -/
def extractReveal (s : TableState C) (phase : Phase) (commitment : List Seed)
    (j i : C.Party) : List Seed :=
  (s.log.findSome? fun entry => match decodeCommit phase j i entry.1 with
    | some reveal => if commitment = [seedOfOutput entry.2] then some reveal else none
    | none => none).getD []

/-- A write of `value` into the cell of a derived key on bytes, if the cell is empty. -/
def writeTable (s : TableState C) (phase : Phase) (kind : KeyKind) (parts : List Seed)
    (value : Seed) : TableState C :=
  let input := deriveBytes phase kind parts
  if (s.table input).isSome then s else
      { s with table := s.table.cacheQuery input (outputOfSeed value) }

/-- The world of the end theorems, the byte oracle of EthLib with each setup hash on its tagged
bytes. -/
def byteWorld (aes : Aes) : ForgerWorld HashSpec C := ⟨romHash C aes, byteCall, extractReveal,
    writeTable⟩

/-! ## The world with the typed setup oracle -/

/-- The answer of the typed oracle that the scheme reads as a 32-byte value. -/
def outputOfLanes (seed : Seed) : HashOutput :=
  seed.w3.toBitVec ++ seed.w2.toBitVec ++ seed.w1.toBitVec ++ seed.w0.toBitVec

/-- A call of coins, of the byte oracle or of the typed setup oracle.
Each byte call goes to the signing game.
A setup call goes to the own typed table, and to the typed log when the adversary makes it. -/
def typedCall (logged : Bool) : QueryImpl (unifSpec + DkgSpec C) (SetupM C) := fun t =>
  match t with
  | .inl n => forwardCall (.inl n)
  | .inr (.inl input) => forwardCall (.inr input)
  | .inr (.inr q) => do
      let y ← StateT.mk fun s => do
        let (y, typed) ← (liftM (((TypedSetupSpec C).randomOracle q).run s.typed : ProbComp _) :
            OracleComp SetupSpec _)
        pure (y, { s with typed := typed })
      if logged then modify fun s => { s with typedLog := s.typedLog ++ [(q, y)] }
      pure y

/-- The reveal of corrupt operator `j` to `i` from the typed log. -/
def extractTypedReveal (s : TableState C) (phase : Phase) (commitment : List Seed)
    (j i : C.Party) : List Seed :=
  (s.typedLog.findSome? fun entry => match entry.1 with
    | .commit phase' j' i' reveal =>
        if phase' = phase ∧ j' = j ∧ i' = i ∧ commitment = [ofOutputLanes entry.2] then some reveal
            else none
    | _ => none).getD []

/-- A write of `value` into the typed cell of a derived key, if the cell is empty. -/
def writeTyped (s : TableState C) (phase : Phase) (kind : KeyKind) (parts : List Seed)
    (value : Seed) : TableState C :=
  if (s.typed (.derive phase kind parts)).isSome then s
  else { s with typed := s.typed.cacheQuery (.derive phase kind parts) (outputOfLanes value) }

/-- The world of the typed step, with the setup hashes on their typed oracle. -/
def typedWorld (aes : Aes) : ForgerWorld (DkgSpec C) C := ⟨typedHash C aes, typedCall,
    extractTypedReveal, writeTyped⟩

/-! ## The seed generation -/

/-- A party, which exists because `n ≥ 1`. -/
def firstParty (C : Committee) : C.Party := ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩

variable (w : ForgerWorld hs C) (D : C.Coalition)

/-- The derived keys that the forger writes into its table after the commit round, namely `P` of the
dealer with fresh high bytes, each seed that the coalition holds and each pair key of the
coalition with an honest operator. -/
def programKeys (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed)
    (view : C.Party → C.Party → Parts C) (s : TableState C) : TableState C :=
  let firstHonest := fun (S : Finset C.Party) => (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD
      (firstParty C)
  let s := w.writeDerived s .seedGen .parameter
    (C.parties.map fun j => (view (firstHonest Finset.univ) j).parameter) ⟨publicParam.lo,
        publicParam.hi, high.w2, high.w3⟩
  let s := C.terms.foldl (fun s T => match C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T with
    | some j => w.writeDerived s .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (firstHonest (C.holders T)) k).term T) (((corrupt j).map (·.seed T)).getD zeroSeed)
    | none => s) s
  C.parties.foldl (fun s j => C.parties.foldl (fun s i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      w.writeDerived s .seedGen .pair [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]
        (((corrupt j).map (·.pairKey i)).getD zeroSeed)
    else s) s) s

/-- The seed generation with emulated honest operators.
After the commit round, the forger reads the reveals of the coalition from the log and writes
the derived keys of the dealer into its table.
Then the rounds go on as in `executePhase`. -/
def seedGenEmulation (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (StreamWorld hs C) C E) (state : A.State) :
    SetupM C (A.State × (C.Party → Option (Tsig.Keys C))) := do
  let parts ← w.roles.honest (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps w.roles D fun i =>
    (seedGenWith (w.emulatedHash D) i (parts i) : PartyM (StreamWorld hs C) C E RealSpec
        (Tsig.Keys C))
  let (state, steps, sent) ← stepRound w.roles D A state steps
  let s ← get
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (w.extract s .seedGen (Msg.hashesOf
        (sent j i)) j i) i j else parts j
  let high ← w.roles.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  modify (programKeys w D publicParam corrupt (Tsig.lanes4 high) view)
  executeRounds w.roles D A (setupRounds - 1) state steps

/-! ## The oracles of the forger -/

/-- A step of the emulated setup as a step of the forger. -/
def toForger : QueryImpl SetupSpec (OracleComp (ForgerSpec C)) := fun t => liftM
    ((ForgerSpec C).query (.inl t))

/-- A computation of the emulated setup in the monad of the forger. -/
def liftSetup {α : Type} (x : SetupM C α) : TableM C α := StateT.mk fun s => simulateQ toForger
    (x.run s)

/-- A query to the operators of the signing game. -/
def operatorCall (request : Tsig.Request C) : TableM C (Tsig.OperatorSpec C request) :=
  StateT.lift (liftM ((ForgerSpec C).query (.inr request)))

/-- The answer `none` to each query to the operators. -/
def noAnswer : (request : Tsig.Request C) → Tsig.OperatorSpec C request
  | .corrupt _ => none
  | .tree _ => none
  | .round1 .. => none
  | .round2 .. => none

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The emulated runs of a tree in the monad of the forger. -/
def liftRuns {σ : Type} (x : RealM C σ (SetupM C) Unit) : RealM C σ (TableM C) Unit :=
  StateT.mk fun s => liftSetup (x.run s)

/-- A request of bottom tree `b`.
The forger asks `tree b`, and it runs the tree with the answer, or nothing when the answer is
`none`. -/
def emulatedTreeRequest (A : NetAdversary (StreamWorld hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    RealM C A.State (TableM C) (Option (Tsig.BottomTree × Digest)) := do
  let dealt ← StateT.lift (operatorCall (.tree b))
  match dealt with
  | some (tree, ρ) =>
      liftRuns (emulatedRuns (w.emulatedHash D) K circuits settings D w.roles runLimit A
      (bottomLeak settings b tree ρ) tree.topSignature.randomizer (.bottom b) 1)
  | none => pure ()
  let s ← get
  match heldBottom D s.operators b, dealt with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- A signing request to emulated operator `i`.
An operator that holds its keys and the trees of the leaf index sends the request to the signing
game. -/
def emulatedSignRequest {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    RealM C σ (TableM C) (Tsig.OperatorSpec C request) := do
  modify fun s => { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
  let s ← get
  match (s.operators i).keys, (s.operators i).top, (s.operators i).bottom
      (Tsig.treeOf leafIndex) with
  | some _, some _, some _ => StateT.lift (operatorCall request)
  | _, _, _ => pure (noAnswer request)

/-- The oracles of the forger of the adversary, as `forgeImpl` with the own table, the emulated
operators and the signing game. -/
def forgeOracles (A : NetAdversary (StreamWorld hs C) C E) :
    QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)) (RealM C A.State
        (TableM C)) := fun t =>
  match t with
  | .inl t => StateT.lift (liftSetup (w.call true t))
  | .inr (.inl (.corrupt i)) => pure (noAnswer (.corrupt i))
  | .inr (.inl (.tree b)) => emulatedTreeRequest w D K circuits settings runLimit A b
  | .inr (.inl (.round1 i J leafIndex message)) =>
      emulatedSignRequest i leafIndex (.round1 i J leafIndex message)
  | .inr (.inl (.round2 i J leafIndex message parts)) =>
      emulatedSignRequest i leafIndex (.round2 i J leafIndex message parts)
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- A forgery with zero entries. -/
def idleForgery : Tsig.Forgery :=
  ⟨⟨0, 0, 0, 0⟩, 0, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩

/-- The corruption requests of the forger, one for each operator of the coalition. -/
def corruptPhase : TableM C (C.Party → Option (Tsig.Keys C)) := do
  let keys ← C.parties.mapM fun i => if i ∈ D.1 then operatorCall (.corrupt i) else pure none
  pure fun i => keys.getD i.val none

/-- The emulated setup, namely the seed generation, its vote and the emulated runs of the top
tree. -/
def setupPhase (A : NetAdversary (StreamWorld hs C) C E) (out : Tsig.PublicOutput)
    (corrupt : C.Party → Option (Tsig.Keys C)) : SetupM C (RealState C A.State) := do
  let state ← w.roles.adversary A.start
  let (state, keys) ← seedGenEmulation w D out.publicKey.publicParam corrupt A state
  let (state, ok) ← voteRound w.roles D A state fun i =>
    (keys i).map fun _ => (w.emulatedHash D).voteSeed out.publicKey.publicParam
  let start : RealState C A.State := { seedState D state keys ok with flag := false }
  Prod.snd <$> (emulatedRuns (w.emulatedHash D) K circuits settings D w.roles runLimit A
    (topLeak settings out.top) ⟨0, 0⟩ .top runLimit).run start

/-- The forger for the static coalition `D` in world `w` (Gurkan and others, Lemmas 3 to 5).
It asks `corrupt i` for each operator of `D` and runs the setup with emulated operators.
Then it runs the forger of the adversary on the dealer key, or it gives `idleForgery` with no
honest top tree. -/
def reductionIn (A : Adversary hs C E) : Tsig.Adversary HashSpec C where
  main out := (do
    let corrupt ← corruptPhase D
    let s ← liftSetup (setupPhase w D K circuits settings runLimit A.liftStreams.net out corrupt)
    match topHolder D s with
    | none => pure idleForgery
    | some _ =>
        (simulateQ (forgeOracles w D K circuits settings runLimit A.liftStreams.net)
            (A.forge out)).run' s).run'
      ⟨∅, ∅, ∅, [], []⟩

/-- The named forger `dkgReduction` of the end theorem, in the world on bytes. -/
def dkgReduction (aes : Aes) (A : Adversary HashSpec C E) : Tsig.Adversary HashSpec C :=
  reductionIn (byteWorld aes) D K circuits settings runLimit A

/-- The forger of the typed step, the same code in the world with the typed setup oracle. -/
def typedReduction (aes : Aes) (A : Adversary (DkgSpec C) C E) : Tsig.Adversary HashSpec C :=
  reductionIn (typedWorld aes) D K circuits settings runLimit A

end ThresholdLeanXmss.Dkg
