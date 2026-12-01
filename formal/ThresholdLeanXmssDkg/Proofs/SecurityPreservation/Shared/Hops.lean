module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Games
public import ThresholdLeanXmssDkg.Proofs.Correctness.Game
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Outputs
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Basics

/-!
# The hop `SharedStep` of `dkgSecurityPreservation`

The games with the shared bad event in `loggedWorld`, with recorded runs, and the statement of the
hop `SharedStep`: the next real run of a tree becomes an emulated run.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]

/-! ## The recorded programs -/

section Programs

variable (hash : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (circuits : Circuits)
  (settings : Settings)

/-- The sharing that an operator opens, from the start of the check and the tag of the batch. -/
abbrev Opened (hs : OracleSpec ι) (C : Committee) (E : Type) :=
  BatchStart C → ℕ → PartyM hs C E RealSpec (Shares C Bit)

/-- The opened sharing of a real run, the sharing after `Rerand`. -/
def plainShares : Opened hs C E := fun b _ => pure b.v'

/-- The opened sharing of an emulated run, as `shiftedBuildingBlocks` shifts it. -/
def shiftedShares (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) : Opened hs C E := fun b k => do
  let clear ← localStep (b.jobs.mapM (evalJob hash circuits publicParam seeds))
  let shift := fun g => ((openings.getD k []).flatten.getD g 0) + (clear.flatten.getD g 0)
  pure fun T g => if lackedTerm D.1 = some T then b.v' T g + shift g else b.v' T g

/-- The hash calls of the signing side as local steps of a recorded ceremony. -/
def recHash : Tsig.Hash C (StateT (ℕ × ℕ) (RecM hs C E)) :=
  ⟨fun input => RecM.liftS (StateT.lift (localStep (hash.lanes input))),
    fun seed x => RecM.liftS (StateT.lift (localStep (hash.prf seed x))),
    fun key x message J => RecM.liftS (StateT.lift (localStep (hash.mask key x message J)))⟩

/-- The check and the opening of a batch with its record. It records the start `b` before the
check and the pass before the copy hashes and the exchange of `OpenRep`. -/
def passCheckOpen (opened : Opened hs C E) (b : BatchStart C) (k : ℕ) :
    StateT (ℕ × ℕ) (RecM hs C E) (Option (List (List Bit))) := do
  StateT.lift (RecM.record [.start b])
  let (_, s3) ← RecM.liftS (StateT.lift (((realRunBuildingBlocks (G := RealSpec) hash K b.ctx
    b.mode).verify (batchTuples K b.mode b.circuits b.inputs b.zs b.v')).run b.state))
  StateT.lift (RecM.record [.opened b.v' fun _ => none])
  let w ← RecM.liftS (StateT.lift (opened b k))
  let digests ← RecM.liftS (StateT.lift (localStep (C.terms.mapM fun T =>
    hash.copy (vector (outputsOf b.circuits).length (w T)))))
  let inbox ← RecM.liftS (StateT.lift (exchange
    (repOutbox K b.ctx.self w (outputsOf b.circuits).length digests)))
  let values ← RecM.liftS (StateT.lift
    (repRest hash K b.ctx.self w (outputsOf b.circuits).length inbox))
  StateT.lift (RecM.record [.output (assemble b.circuits values)])
  set (s3.label, k + 1)
  pure (some (assemble b.circuits values))

/-- One batch with its record. -/
def passBatch (opened : Opened hs C E) (ctx : Context C) (publicParam : PublicParam)
    (jobs : List Job) : StateT (ℕ × ℕ) (RecM hs C E) (Option (List (List Bit))) := do
  let (label, k) ← get
  let cs := jobs.map (circuits publicParam ·.kind)
  let B := realRunBuildingBlocks (G := RealSpec) hash K ctx settings.mode
  let inputs ← RecM.liftS (StateT.lift (jobs.mapM (inputShares hash ctx)))
  let (zs, s1) ← RecM.liftS (StateT.lift ((recLayers K B cs inputs (depth cs)).run
    ⟨fun _ => [], label, k⟩))
  let (v', s2) ← RecM.liftS (StateT.lift ((B.rerand (outputShares K cs
    (layerPrefix K B.mode cs inputs zs (depth cs)).1) (outputsOf cs).length).run s1))
  passCheckOpen hash K opened ⟨B.mode, jobs, publicParam, cs, inputs, zs, v', ctx, s2⟩ k

/-- One ceremony with its record. -/
def passRun (opened : Opened hs C E) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    StateT (ℕ × ℕ) (RecM hs C E) (Option (List (List Bit))) := do
  let prss ← RecM.liftS (StateT.lift (prssSetup hash i))
  batched settings.batchSize
    (passBatch hash K circuits settings opened ⟨i, keys, prss⟩ keys.publicParam) jobs

/-- The program of operator `i` in a run of `tree` with its record. With no randomizer it is
`treeProgram`, and with a randomizer it is `emulatedProgram`. -/
def passTree (opened : Opened hs C E) (randomizer : Option Randomizer) (i : C.Party)
    (operator : OperatorState C) : Tree → RecM hs C E TreeOutput
  | .top => match operator.keys with
    | some keys => do
      let some output ← (ceremonyOutput (recHash hash) keys.publicParam
          (passRun hash K circuits settings opened i keys) emptyHeld .top).run' (0, 0) | failure
      pure output
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some held => do
      let some output ← (match randomizer with
          | none => ceremonyOutput (recHash hash) keys.publicParam
              (passRun hash K circuits settings opened i keys) held (.bottom b)
          | some r => bottomOutputWith (recHash hash) keys.publicParam
              (passRun hash K circuits settings opened i keys) held b r).run' (0, 0) | failure
      pure output
    | _, _ => failure

end Programs

/-! ## The shared bad event of one run -/

section Event

variable (K : Constants C E)

/-- The tuples of check `k` at each operator, from the records of a run. -/
def passTuples (k : ℕ) (records : C.Party → Record C E) : C.Party → List (Tuple C) := fun i =>
  (((startsOf (records i))[k]?).map fun b =>
    batchTuples K b.mode b.circuits b.inputs b.zs b.v').getD []

/-- A bad check in the records of one run. Each honest operator recorded the start of check `k`, its
tuples have a wrong tuple or split copies, and an honest operator recorded its pass. The pass is
before the outgoing opening, and the correctness flag of the run needs such a check too. -/
def PassBad (D : C.Coalition) (records : C.Party → Record C E) : Prop :=
  ∃ k, (∀ i, i ∉ D.1 → ((startsOf (records i))[k]?).isSome) ∧
    (WrongTuple D (passTuples K k records) ∨
      ¬ MultVerifyAgree D (honestTuples D (passTuples K k records))) ∧
    ∃ i, i ∉ D.1 ∧ k < (openingsOf (records i)).length

/-- A PRSS key of the run under a hidden name has a stream cell in the hidden cache `hidden` of the
start of the run. Then a mask of the run is no fresh value. -/
def ReusedBefore (D : C.Coalition) (hidden : HiddenCache C) (records : C.Party → Record C E) :
    Prop :=
  ∃ name key, Hidden D name ∧
    (∃ i, i ∉ D.1 ∧ ∃ b ∈ startsOf (records i), NameKey i b.ctx.prss name key) ∧
    ∃ ρ idx position, hidden ((name, key), ρ, idx, position) ≠ none

end Event

/-! ## The rest of a game with the shared event -/

section Rest

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) {M : Type → Type} [Monad M] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)

/-- The monad of a game with the shared event, over a world with the state `W`. -/
abbrev SharedM (C : Committee) (M : Type → Type) (W σ : Type) :=
  StateT (RealState C σ) (StateT W M)

/-- A computation of the world in the game. -/
def inWorld {σ β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) : SharedM C M W σ β :=
  StateT.lift (simulateQ impl oa)

/-- The local oracles of the honest operators on the free copy. -/
def sharedLift {σ β : Type} (oa : OracleComp (LocalSpec hs C) β) : SharedM C M W σ β :=
  inWorld impl (free oa)

/-- A step of the signing oracles of the dealer on the free copy. -/
def sharedSignLift {σ β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β) :
    StateT (TsigState C) (SharedM C M W σ) β :=
  StateT.mk fun st => sharedLift impl (x.run st)

/-- The dealer, as `worldDealer`. -/
def sharedDealer {σ : Type} (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) :
    SharedM C M W σ (Dealt C (OracleComp (LocalSpec hs C))) := do
  let top ← sharedLift impl (Tsig.topTree prims.hash.toHash publicParam seeds)
  pure (dealtWith prims.hash.toHash publicParam seeds dealt top)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- One recorded run of `tree` with the programs `program`, and its vote as in `treeRun`. It sets
the flag for a bad check, a reused hidden key or a global event after the run, or a split after the
vote. The records and the world `after` are from before the vote. -/
def sharedRunWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (program : C.Party → RecM (RoSpec hs C) C E TreeOutput) (tree : Tree) :
    SharedM C M W net.State Unit := do
  let s ← get
  let before ← StateT.lift (view <$> get)
  let (state, steps) ← inWorld impl (executePhaseR worldRoles D net ([] : Record C E)
    (treeFuel circuits settings) s.adversary fun i => (program i).run.run)
  let after ← StateT.lift (view <$> get)
  let records := fun i => (steps i).record []
  let bad := decide (PassBad K D records ∨ ReusedBefore D before.2 records ∨
    GlobalEvent prims after)
  let (state, ok) ← inWorld impl (voteRound worldRoles D net state fun i =>
    ((steps i).output).bind (treeVote prims.hash tree))
  set (afterRun D s state (fun i => (steps i).output) bad ok tree)

/-- One run of `tree` in the mode `m`, as `secRun`, with its record. -/
def sharedRun (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) : SharedM C M W net.State Unit := do
  let s ← get
  if s.runs tree < m.emulated tree then do
    let dealer ← sharedDealer prims impl (σ := net.State) publicParam seeds dealt
    match tree with
    | .top =>
        sharedRunWith prims K circuits settings impl view D net (fun i =>
          passTree prims.hash K circuits settings
            (shiftedShares prims.hash circuits D (gameParam D emu) (gameSeeds D emu)
              (topLeak settings dealer.top)) (some ⟨0, 0⟩) i
            ⟨emu i, (s.operators i).top, (s.operators i).bottom⟩ .top) .top
    | .bottom b => do
      let some bottom ← sharedLift impl (dealer.bottom b) | pure ()
      let ρ ← sharedLift impl (dealer.value (.randomizer .top (topKey b)))
      sharedRunWith prims K circuits settings impl view D net (fun i =>
        passTree prims.hash K circuits settings
          (shiftedShares prims.hash circuits D (gameParam D emu) (gameSeeds D emu)
            (bottomLeak settings b bottom ρ))
          (some bottom.topSignature.randomizer) i
          ⟨emu i, (s.operators i).top, (s.operators i).bottom⟩ (.bottom b)) (.bottom b)
  else
    sharedRunWith prims K circuits settings impl view D net (fun i =>
      passTree prims.hash K circuits settings plainShares none i (s.operators i) tree) tree

/-- At most `count` runs of `tree`, each while a run is allowed. -/
def sharedRuns (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) : ℕ → SharedM C M W net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      sharedRun prims K circuits settings impl view m D net publicParam seeds dealt emu tree
      sharedRuns m D net publicParam seeds dealt emu tree count

/-- The signing oracles of the real game, as `realOracles`, with recorded runs. -/
def sharedOwnOracles (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    QueryImpl (Tsig.OperatorSpec C) (SharedM C M W net.State) := fun request =>
  let sign := fun (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C) =>
    (do
      modify fun s : RealState C net.State =>
        { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
      let s ← get
      let (answer, log) ← sharedLift impl (heldAnswer prims.hash.toHash D (s.operators i) s.log
        request)
      set { s with log := log }
      pure answer : SharedM C M W net.State (Tsig.OperatorSpec C request))
  match request with
  | .corrupt _ => pure none
  | .tree b => do
      sharedRuns prims K circuits settings runLimit impl view m D net publicParam seeds dealt emu
        (.bottom b) 1
      let s ← get
      match heldBottom D s.operators b with
      | some tree => do
          let opened ← sharedLift impl (Tsig.F prims.hash.toHash
            (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b)))
          pure (some (tree, opened))
      | none => pure none
  | .round1 i J leafIndex message => sign i leafIndex (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts => sign i leafIndex (.round2 i J leafIndex message parts)

/-- The signing oracles with the answers of the dealer, as `secOracles`, with recorded runs. -/
def sharedDealerOracles (m : Mode) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl (Tsig.OperatorSpec C) (StateT (TsigState C) (SharedM C M W net.State)) :=
  fun request =>
  let sign := fun (i : C.Party) (e : LeafIndex) (request : Tsig.Request C) =>
    (do
      StateT.lift (modify fun s : RealState C net.State =>
        { s with closed := Function.update s.closed (Tsig.treeOf e) true })
      let s ← StateT.lift get
      match (s.operators i).keys, (s.operators i).top, (s.operators i).bottom (Tsig.treeOf e) with
      | some _, some _, some _ =>
          sharedSignLift impl (tsigOracles prims.hash.toHash dealer request)
      | _, _, _ => pure (noAnswer request) :
        StateT (TsigState C) (SharedM C M W net.State) (Tsig.OperatorSpec C request))
  match request with
  | .corrupt i => pure (noAnswer (.corrupt i))
  | .tree b => do
      let answer : Option (Tsig.BottomTree × Digest) ← sharedSignLift impl (treeOracle dealer b)
      if m.skip = false ∨ answer.isSome then
        StateT.lift (sharedRuns prims K circuits settings runLimit impl view m D net publicParam
          seeds dealt emu (.bottom b) 1)
      let s ← StateT.lift get
      match heldBottom D s.operators b, answer with
      | some tree, some (_, ρ) => pure (some (tree, ρ))
      | _, _ => pure none
  | .round1 i J e message => sign i e (.round1 i J e message)
  | .round2 i J e message parts => sign i e (.round2 i J e message parts)

/-- The signing phase with the shared event. With `own` it is `signingPhase`, and with no `own` it
is `secSigning`. -/
def sharedSigning (own : Bool) (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) : SharedM C M W A.net.State Bool := do
  let s ← get
  match topHolder D s with
  | none => pure false
  | some out => do
    if own then do
      let oracles : QueryImpl ((unifSpec + RoSpec hs C) +
          (Tsig.OperatorSpec C + StateSpec A.net.State)) (SharedM C M W A.net.State) := fun t =>
        match t with
        | .inl t => inWorld impl
            (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t)))
        | .inr (.inl request) =>
            sharedOwnOracles prims K circuits settings runLimit impl view m D A.net publicParam
              seeds dealt emu request
        | .inr (.inr .read) => (·.adversary) <$> get
        | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }
      let forgery ← simulateQ oracles (A.forge out)
      let s ← get
      sharedLift impl (checkHeld prims.hash.toHash D s out.publicKey forgery)
    else do
      let dealer ← sharedDealer prims impl (σ := A.net.State) publicParam seeds dealt
      let forger : QueryImpl (LocalSpec hs C)
          (StateT (TsigState C) (SharedM C M W A.net.State)) :=
        fun t => StateT.lift (inWorld impl
          (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
      let cell : QueryImpl (StateSpec A.net.State)
          (StateT (TsigState C) (SharedM C M W A.net.State)) := fun q =>
        match q with
        | .read => StateT.lift ((·.adversary) <$> (get : SharedM C M W A.net.State _))
        | .write state =>
            StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
      let (forgery, st) ← (simulateQ
        (forger + (sharedDealerOracles prims K circuits settings runLimit impl view m D A.net
          publicParam seeds dealt emu dealer + cell))
        (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)).run (tsigStart D.1)
      sharedLift impl (forgeryWins prims.hash.toHash dealer st forgery)

/-- The rest of a game with the shared event, from the state `start`, as `secRest`. It starts with
the vote of the seed generation on the keys of `start`. It gives the result of the win test and the
flag. -/
def sharedRest (own : Bool) (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (start : RealState C A.net.State) :
    StateT W M (Bool × Bool) := do
  let (win, s) ← (do
      let s ← get
      let (state, ok) ← inWorld impl (voteRound worldRoles D A.net s.adversary fun i =>
        ((s.operators i).keys).map fun (k : Tsig.Keys C) => prims.hash.voteSeed k.publicParam)
      set (votedStart D s state ok)
      sharedRuns prims K circuits settings runLimit impl view m D A.net publicParam seeds dealt
        (committed ok emu) .top runLimit
      sharedSigning prims K circuits settings runLimit impl view own m D A publicParam seeds dealt
        (committed ok emu)).run start
  pure (win, s.flag)

/-- The rest with real runs after a seed generation with the keys `keys`, as `restOf`. -/
def sharedRestOf (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) : StateT W M (Bool × Bool) :=
  sharedRest prims K circuits settings runLimit impl view own Mode.real D A (gameParam D keys)
    (gameSeeds D keys) (fun i => (keys i).getD noKeys) (fun _ => none) (startState D state keys)

end Rest

/-! ## The first hit -/

section Hit

variable (prims : Primitives hs C)

/-- The salts of the digests of the terms with no corrupt holder. `randBits` draws the 256 bits of a
salt at the stream index 2, and no other draw has that index. -/
def hiddenSalts (D : C.Coalition) (hidden : HiddenCache C) : Set (List Bit) :=
  {salt | ∃ (T : C.Term) (key : Seed) (ρ : ℕ), ¬ KnownTo D.1 T ∧
    hidden ((.term T, key), ρ, 2, 0) ≠ none ∧
    salt = (List.range 256).map fun position => (hidden ((.term T, key), ρ, 2, position)).getD 0}

/-- A cell that the adversary must not ask. It is a PRF cell under the seed that an emulated
operator
holds for a term with no corrupt holder, or a digest cell under a salt of such a term. -/
def SensitiveCell (D : C.Coalition) (emu : C.Party → Option (Tsig.Keys C))
    (hidden : HiddenCache C) (q : ι) : Prop :=
  (∃ (i : C.Party) (keys : Tsig.Keys C) (T : C.Term) (x : Tsig.Point), i ∉ D.1 ∧
      emu i = some keys ∧ i ∈ C.holders T ∧ ¬ KnownTo D.1 T ∧ q = prims.prfCell (keys.seed T) x) ∨
    ∃ (salt : List Bit) (history : Seed), salt ∈ hiddenSalts D hidden ∧
      q = prims.setupCell (.digest salt history)

/-- An emulated seed of a term with no corrupt holder is a seed of the dealer. Then a free call of
the dealer, of the signing or of the win test asks a cell of the emulation. -/
def SeedClash (D : C.Coalition) (seeds : C.Term → Seed) (emu : C.Party → Option (Tsig.Keys C)) :
    Prop :=
  ∃ (i : C.Party) (keys : Tsig.Keys C) (T T' : C.Term), i ∉ D.1 ∧ emu i = some keys ∧
    i ∈ C.holders T ∧ ¬ KnownTo D.1 T ∧ keys.seed T = seeds T'

/-- The cell of a counted call of `H`. -/
def countedCells : (WorldSpec (RoSpec hs C)).Domain → List ι
  | .inl (.inl (.inr (.inl q))) => [q]
  | _ => []

/-- An emulated operator with keys holds another parameter than the dealer, or another seed of a
term with a corrupt holder. Either a write of `worldSeedGen` met a cell with a value, or the
operator derived the key from another view than the first honest holder and its echo passed. Then an
emulated run and a real run compute on different known inputs. -/
def KeyMismatch (D : C.Coalition) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∃ (i : C.Party) (keys : Tsig.Keys C), i ∉ D.1 ∧ emu i = some keys ∧
    (keys.publicParam ≠ publicParam ∨
      ∃ T : C.Term, i ∈ C.holders T ∧ KnownTo D.1 T ∧ keys.seed T ≠ (dealt i).seed T)

/-- The world of the games with the shared event, `streamWorld` with the log of the counted
calls. -/
abbrev LogState (hs : OracleSpec ι) (C : Committee) := StreamState hs C × List ι

/-- The result of `dealtRun` with the world and the log of the counted calls. -/
abbrev LoggedRun (hs : OracleSpec ι) (C : Committee) :=
  (Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) ×
    (C.Party → Option (Tsig.Keys C))) × LogState hs C

/-- A first hit at the end of a run of `dealtRun`. A counted call asked a sensitive cell, to the end
of the game, so also a cell of a run that aborted. Or an emulated seed is a seed of the dealer. Or
an
emulated operator holds a known key that is not the key of the dealer. -/
def FirstHit (D : C.Coalition) (r : LoggedRun hs C) : Prop :=
  (∃ q ∈ r.2.2, SensitiveCell prims D r.1.2.2.2.2 r.2.1.2 q) ∨ SeedClash D r.1.2.2.1 r.1.2.2.2.2 ∨
    KeyMismatch D r.1.2.1 r.1.2.2.2.1 r.1.2.2.2.2

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- `streamWorld` with the log of the counted calls of `H`. -/
def loggedWorld (D : C.Coalition) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (LogState hs C) ProbComp) := fun t =>
  StateT.mk fun st =>
    (fun r => (r.1, (r.2, st.2 ++ countedCells t))) <$> (streamWorld prims D t).run st.1

end Hit

/-! ## The games -/

section Games

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The game with the real seed generation and real runs, with the shared event. With `own` it is
`dkgTsigGame`, and with no `own` it is `refGame`. -/
def sharedReal (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    StateT (LogState hs C) ProbComp (Bool × Bool) := do
  let (state, keys) ← simulateQ (loggedWorld prims D) (realExecution D A.net setupRounds
    (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
    (fun _ => ()))
  sharedRestOf prims K circuits settings runLimit (loggedWorld prims D) Prod.fst own D A state keys

/-- The result of a game with the keys of the dealer, namely the win, the flag, and the parameter,
the seeds and the keys of the dealer with the keys of the emulated operators. -/
abbrev DealtOut (C : Committee) :=
  (Bool × Bool) × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) ×
    (C.Party → Option (Tsig.Keys C))

/-- The game with the keys of the dealer in the mode `m`, as `dealtRun`, with the shared event. -/
def sharedDealt (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    StateT (LogState hs C) ProbComp (DealtOut C) := do
  let (state, publicParam, seeds, dealt, emu) ←
    simulateQ (loggedWorld prims D) (worldSeedGen prims D A.net)
  let keys := fun i => (emu i).map fun _ => dealt i
  let r ← sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false m D A
    publicParam seeds dealt emu (startState D state keys)
  pure (r, publicParam, seeds, dealt, emu)

/-- The probability of `event` on the result of `sharedReal`. -/
def realProb (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (event : Bool × Bool → Prop) : ℝ :=
  (Pr{let r ← (sharedReal prims K circuits settings runLimit own D A).run ((∅, ∅), [])}[event
    r.1]).toReal

/-- The probability of `event` on the result of `sharedDealt` with the world and the log. -/
def dealtProb (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (event : DealtOut C × LogState hs C → Prop) : ℝ :=
  (Pr{let r ← (sharedDealt prims K circuits settings runLimit m D A).run ((∅, ∅), [])}[event
    r]).toReal

/-- The win with no flag. -/
def Clean (r : Bool × Bool) : Prop := r.1 = true ∧ r.2 = false

/-- A first hit in a game with the keys of the dealer. -/
def HitOf (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  FirstHit prims D ((r.1.1.1, r.1.2), r.2)

/-- The win with no flag and no first hit. -/
def CleanNoHit (D : C.Coalition) (r : DealtOut C × LogState hs C) : Prop :=
  Clean r.1.1 ∧ ¬ HitOf prims D r

/-! ## The hop -/

/-- The privacy of one run with the shared event, for the adversaries with the budget `Bounded`. The
next real run of `tree` becomes an emulated run. With no flag and no first hit the two games give
the adversary the same view. The error `slack tree q` is for a collision at a history or digest cell
of a hidden term that only one of the two runs makes. -/
def SharedStepFor (Bounded : Adversary (RoSpec hs C) C E → ℕ → Prop)
    (Th : HashInput → HashOutput) (slack : Tree → ℕ → ℝ) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th →
    ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (q : ℕ), Bounded A q →
      ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
        dealtProb prims K circuits settings runLimit ⟨true, level⟩ D A (CleanNoHit prims D) ≤
          dealtProb prims K circuits settings runLimit
            ⟨true, Function.update level tree (level tree + 1)⟩ D A (CleanNoHit prims D) +
            slack tree q

/-- The hop `SharedStep` with the budget of the hash calls and the `PRG` calls only. -/
def SharedStepHash (Th : HashInput → HashOutput) (slack : Tree → ℕ → ℝ) : Prop :=
  SharedStepFor prims K circuits settings runLimit (DkgTsigHashBounded circuits settings runLimit)
    Th slack

/-- The hop `SharedStep` with the joint budget of the hash calls, the `PRG` calls and the round-2
requests. -/
def SharedStep (Th : HashInput → HashOutput) (slack : Tree → ℕ → ℝ) : Prop :=
  SharedStepFor prims K circuits settings runLimit (JointBounded circuits settings runLimit) Th
    slack

/-- The hop at the hash budget gives the hop at the joint budget. -/
theorem SharedStepHash.sharedStep {Th : HashInput → HashOutput} {slack : Tree → ℕ → ℝ}
    (h : SharedStepHash prims K circuits settings runLimit Th slack) :
    SharedStep prims K circuits settings runLimit Th slack :=
  fun batch compute D A q bounded => h batch compute D A q
    ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).2 bounded.hashBounded)

end Games

/-! ## The premise of the public statements -/

section Public

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (aes : Aes) (Th : HashInput → HashOutput)

/-- The hop in the world with the typed setup oracle, as the premise of
`TypedSecurityPreservationStatement`. -/
def TypedSharedStep (slack : Tree → ℕ → ℝ) : Prop :=
  SharedStepHash (Primitives.typed (C := C) Th aes) K circuits settings runLimit Th slack

end Public

end ThresholdLeanXmssSecurity.DkgSecurityProof
