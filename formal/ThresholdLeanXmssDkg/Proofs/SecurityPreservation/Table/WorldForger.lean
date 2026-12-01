module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.SetupFrame

/-!
# The forger of the setup in the world

`forgerWorldGame` is the signing game of `reductionIn` with the tables of the forger moved into the
world. A call of `A` goes to the counted copy and a call of an emulated operator to the free copy.
A write of the forger is a programming query. `bodyR` is the body of `reductionIn` on its tables,
and `bodyW` is the same code in the world.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (Only onlyVal)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-! ## The operations in the world -/

/-- The world of the forger. The state is the log of the setup calls of `A` and the state of the
signing phase. -/
abbrev WorldM (hs : OracleSpec ι) (C : Committee) :=
  StateT (CallLog hs) (StateT (TsigState C) (OracleComp (WorldSpec (RoSpec hs C))))

/-- A computation of the world in the world of the forger. -/
def toWorld {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) : WorldM hs C α :=
  StateT.lift (StateT.lift oa)

/-- A call of `A` in the world, as `streamCall true`. -/
def worldAdversaryCall : QueryImpl (LocalSpec hs C) (WorldM hs C) := fun t =>
  match t with
  | .inr (.inl q) =>
      if isSetupCell prims q then do
        let y : hs.Range q ← toWorld (worldRoles.adversary (OracleComp.lift
          (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q)))))
        modify fun log : CallLog hs => log ++ [⟨q, y⟩]
        pure y
      else toWorld (worldRoles.adversary (OracleComp.lift
        (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q)))))
  | t => toWorld (worldRoles.adversary (OracleComp.lift (OracleSpec.query t)))

/-- A call of an emulated operator in the world, as `streamCall false`. -/
def worldHonestCall : QueryImpl (LocalSpec hs C) (WorldM hs C) := fun t =>
  toWorld (worldRoles.honest (OracleComp.lift (OracleSpec.query t)))

/-- `A` and the emulated operators in the world, as `ForgerWorld.roles`. -/
def forgerWorldRoles : Roles (RoSpec hs C) (WorldM hs C) :=
  ⟨fun oa => simulateQ (worldAdversaryCall prims) oa, fun oa => simulateQ worldHonestCall oa⟩

/-- A write of a derived key in the world, as `writeDerived`. -/
def worldWrite (q : SetupQuery C) (value : Seed) : WorldM hs C Unit := do
  let _ ← toWorld (programSeed prims q value)
  pure ()

/-- The hash of the signing game, on the free copy. -/
def worldHash : Tsig.Hash C (OracleComp (WorldSpec (RoSpec hs C))) :=
  mapHash free prims.hash.toHash

/-- A request to the signing oracles in the world, as `operatorCall`. -/
def worldTsig (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) (request : Tsig.Request C) :
    WorldM hs C (Tsig.OperatorSpec C request) :=
  StateT.lift (tsigOracles (worldHash prims) dealt request)

/-! ## The forger in the world -/

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ) (D : C.Coalition)

/-- `programKeys` in the world. -/
def programKeysW (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (high : Seed) (view : C.Party → C.Party → Parts C) : WorldM hs C Unit := do
  let firstHonest := fun (S : Finset C.Party) => (C.parties.find? fun i => i ∈ S ∧ i ∉ D.1).getD
      (firstParty C)
  worldWrite prims (.derive .seedGen .parameter
    (C.parties.map fun j => (view (firstHonest Finset.univ) j).parameter))
    ⟨publicParam.lo, publicParam.hi, high.w2, high.w3⟩
  for T in C.terms do
    match C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T with
    | some j =>
        worldWrite prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
          (view (firstHonest (C.holders T)) k).term T)) (((corrupt j).map (·.seed T)).getD zeroSeed)
    | none => pure ()
  for j in C.parties do
    for i in C.parties do
      if h : j ∈ D.1 ∧ i ∉ D.1 then
        let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
        worldWrite prims (.derive .seedGen .pair [(view i p.1.1).pair p.1.2,
          (view i p.1.2).pair p.1.1]) (((corrupt j).map (·.pairKey i)).getD zeroSeed)

/-- `seedGenEmulation` in the world. -/
def seedGenWorld (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (A : NetAdversary (RoSpec hs C) C E) (state : A.State) :
    WorldM hs C (A.State × (C.Party → Option (Tsig.Keys C))) := do
  let Ro := forgerWorldRoles prims
  let parts ← Ro.honest (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  let steps ← startSteps Ro D fun i =>
    (seedGenWith (hiddenHash prims.real D) i (parts i) : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))
  let (state, steps, sent) ← stepRound Ro D A state steps
  let log ← get
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (extractReveal prims .seedGen log sent j i) i j
    else parts j
  let high ← Ro.honest (liftM ($ᵗ BitVec 256 : ProbComp _))
  programKeysW prims D publicParam corrupt (Tsig.lanes4 high) view
  executeRounds Ro D A (setupRounds - 1) state steps

/-- `setupPhase` in the world. -/
def setupWorld (A : NetAdversary (RoSpec hs C) C E) (out : Tsig.PublicOutput)
    (corrupt : C.Party → Option (Tsig.Keys C)) : WorldM hs C (RealState C A.State) := do
  let state ← (forgerWorldRoles prims).adversary A.start
  let (state, keys) ← seedGenWorld prims D out.publicKey.publicParam corrupt A state
  let (state, ok) ← voteRound (forgerWorldRoles prims) D A state fun i =>
    (keys i).map fun _ => (hiddenHash prims.real D).voteSeed out.publicKey.publicParam
  let start : RealState C A.State := { seedState D state keys ok with flag := false }
  Prod.snd <$> (emulatedRuns (hiddenHash prims.real D) K circuits settings D
    (forgerWorldRoles prims) runLimit A (topLeak settings out.top) ⟨0, 0⟩ .top runLimit).run start

variable (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C))))

/-- `emulatedTreeRequest` in the world. -/
def emulatedTreeRequestW (A : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    RealM C A.State (WorldM hs C) (Option (Tsig.BottomTree × Digest)) := do
  let answer ← StateT.lift (worldTsig prims dealt (.tree b))
  match answer with
  | some (tree, ρ) =>
      emulatedRuns (hiddenHash prims.real D) K circuits settings D (forgerWorldRoles prims)
        runLimit A (bottomLeak settings b tree ρ) tree.topSignature.randomizer (.bottom b) 1
  | none => pure ()
  let s ← get
  match heldBottom D s.operators b, answer with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- `emulatedSignRequest` in the world. -/
def emulatedSignRequestW {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) : RealM C σ (WorldM hs C) (Tsig.OperatorSpec C request) := do
  modify fun s => { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
  let s ← get
  match (s.operators i).keys, (s.operators i).top, (s.operators i).bottom
      (Tsig.treeOf leafIndex) with
  | some _, some _, some _ => StateT.lift (worldTsig prims dealt request)
  | _, _, _ => pure (noAnswer request)

/-- `forgeOracles` in the world. -/
def forgeOraclesW (A : NetAdversary (RoSpec hs C) C E) :
    QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State))
      (RealM C A.State (WorldM hs C)) := fun t =>
  match t with
  | .inl (.inl n) => StateT.lift (worldAdversaryCall prims (.inl n))
  | .inl (.inr q) => StateT.lift (worldAdversaryCall prims (.inr (.inl q)))
  | .inr (.inl (.corrupt i)) => pure (noAnswer (.corrupt i))
  | .inr (.inl (.tree b)) => emulatedTreeRequestW prims K circuits settings runLimit D dealt A b
  | .inr (.inl (.round1 i J leafIndex message)) =>
      emulatedSignRequestW prims dealt i leafIndex (.round1 i J leafIndex message)
  | .inr (.inl (.round2 i J leafIndex message parts)) =>
      emulatedSignRequestW prims dealt i leafIndex (.round2 i J leafIndex message parts)
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The body of `reductionIn` in the world. -/
def bodyW (A : Adversary hs C E) (out : Tsig.PublicOutput) : WorldM hs C Tsig.Forgery := do
  let keys ← C.parties.mapM fun i =>
    if i ∈ D.1 then worldTsig prims dealt (.corrupt i) else pure none
  let s ← setupWorld prims K circuits settings runLimit D A.liftStreams.net out
    fun i => keys.getD i.val none
  match topHolder D s with
  | none => pure idleForgery
  | some _ =>
      (simulateQ (forgeOraclesW prims K circuits settings runLimit D dealt A.liftStreams.net)
        (A.forge out)).run' s

omit dealt in
/-- The signing game of `reductionIn` with the tables of the forger in the world. -/
def forgerWorldGame (A : Adversary hs C E) : OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let dealer ← free (Tsig.dealerKeyGen prims.hash.toHash)
  let dealt := dealtOf (worldHash prims) dealer
  let ((forgery, _), st) ← ((bodyW prims K circuits settings runLimit D dealt A
    ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩).run []).run (tsigStart ∅)
  forgeryWins (worldHash prims) dealt st forgery

/-! ## The body of `reductionIn` -/

omit prims dealt in
/-- The body of `reductionIn` on the tables of the forger. -/
def bodyR (w : ForgerWorld hs C) (A : Adversary hs C E) (out : Tsig.PublicOutput) :
    TableM C Tsig.Forgery := do
  let corrupt ← corruptPhase D
  let s ← liftSetup (setupPhase w D K circuits settings runLimit A.liftStreams.net out corrupt)
  match topHolder D s with
  | none => pure idleForgery
  | some _ =>
      (simulateQ (forgeOracles w D K circuits settings runLimit A.liftStreams.net)
        (A.forge out)).run' s

omit prims dealt in
theorem reductionIn_eq (w : ForgerWorld hs C) (A : Adversary hs C E) (out : Tsig.PublicOutput) :
    (reductionIn w D K circuits settings runLimit A).main out =
      (bodyR K circuits settings runLimit D w A out).run' ⟨∅, ∅, ∅, [], []⟩ := rfl

end ThresholdLeanXmssSecurity.DkgSecurityProof
