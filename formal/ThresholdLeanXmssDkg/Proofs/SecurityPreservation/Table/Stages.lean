module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.DealerFirstForger

/-!
# The two stages of `DealerFirstForger`

`givenDealerGame` is `dealerFirstGame` with the dealer of the first top tree passed to each run and
to the signing phase in the place of `worldDealer`. `ReplayStage` states that the two games win with
the same probability. `StructureStage` states that `givenDealerGame` wins at most as often as
`forgerWorldGame` in the typed world.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition)

/-- One run of `tree` in the mode `m`, as `secRun`, with the dealer `dealer` in the place of
`worldDealer`. -/
def secRunD (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) : WorldRealM hs C net.State Unit := do
  let s ← get
  if s.runs tree < m.emulated tree then do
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

/-- `secRuns` with the dealer `dealer`. -/
def secRunsD (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) : ℕ → WorldRealM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      secRunD prims K circuits settings D m net dealer emu tree
      secRunsD m net dealer emu tree count

/-- `secTreeRequest` with the dealer `dealer` also in the runs. -/
def secTreeRequestD (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    StateT (TsigState C) (WorldRealM hs C net.State) (Option (Tsig.BottomTree × Digest)) := do
  let answer : Option (Tsig.BottomTree × Digest) ← signLift (treeOracle dealer b)
  if m.skip = false ∨ answer.isSome then
    StateT.lift (secRunsD prims K circuits settings runLimit D m net dealer emu (.bottom b) 1)
  let s ← StateT.lift get
  match heldBottom D s.operators b, answer with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- `secOracles` with the dealer `dealer` also in the runs. -/
def secOraclesD (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl (Tsig.OperatorSpec C) (StateT (TsigState C) (WorldRealM hs C net.State)) := fun q =>
  match q with
  | .corrupt i => pure (noAnswer (.corrupt i))
  | .tree b => secTreeRequestD prims K circuits settings runLimit D m net emu dealer b
  | .round1 i J e message => secSignRequest prims dealer i e (.round1 i J e message)
  | .round2 i J e message parts => secSignRequest prims dealer i e (.round2 i J e message parts)

/-- `secSigning` with the dealer `dealer`. -/
def secSigningD (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    WorldRealM hs C A.net.State Bool := do
  let s ← get
  match topHolder D s with
  | none => pure false
  | some _ => do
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
      (forger + (secOraclesD prims K circuits settings runLimit D m A.net emu dealer + cell))
      (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)).run (tsigStart D.1)
    realLift (forgeryWins prims.hash.toHash dealer st forgery)

/-- `secRest` with the dealer `dealer`. -/
def secRestD (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    WorldRealM hs C A.net.State Bool := do
  let s ← get
  let (state, ok) ← StateT.lift (voteRound worldRoles D A.net s.adversary fun i =>
    ((s.operators i).keys).map fun k => prims.hash.voteSeed k.publicParam)
  set (votedStart D s state ok)
  secRunsD prims K circuits settings runLimit D m A.net dealer (committed ok emu) .top runLimit
  secSigningD prims K circuits settings runLimit D m A dealer (committed ok emu)

/-- The dealer of a run of its top tree. -/
def dealerOf (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree) :
    Dealt C (OracleComp (LocalSpec hs C)) :=
  dealtWith prims.hash.toHash r.1 r.2.1 r.2.2 top

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- `dealerFirstGame` with the dealer of the first top tree passed on. -/
def givenDealerGame (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let r ← free (liftComp (prawnsKeyGen (C := C)) (LocalSpec hs C))
  let top ← dealerTop prims r.1 r.2.1
  let o ← observe A.net.start
  let te ← seedGenTail prims D A.net o.1 o.2 r.1 r.2.2
  (secRestD prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A (dealerOf prims r top)
    te.2).run' (startState D te.1 (keysOf r.2.2 te.2))

/-- `dealerFirstGame` and `givenDealerGame` win with the same probability, for a positive run
limit. -/
def ReplayStage : Prop :=
  0 < runLimit → ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E),
    streamAccepts prims D (dealerFirstGame prims K circuits settings runLimit D A) =
      streamAccepts prims D (givenDealerGame prims K circuits settings runLimit D A)

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ) (Th : HashInput → HashOutput)
  (aes : Aes)

/-- `givenDealerGame` wins at most as often as `forgerWorldGame` in the typed world, for a positive
run limit. -/
def StructureStage : Prop :=
  0 < runLimit → ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
    streamAccepts (Primitives.typed Th aes) D
        (givenDealerGame (Primitives.typed Th aes) K circuits settings runLimit D A.liftStreams) ≤
      streamAccepts (Primitives.typed Th aes) D
        (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A)

/-- `DealerFirstForger` from the two stages. -/
theorem dealerFirstForger_of_stages
    (replay : ReplayStage (Primitives.typed Th aes) K circuits settings runLimit)
    (structure' : StructureStage K circuits settings runLimit Th aes) :
    DealerFirstForger K circuits settings runLimit Th aes := fun hrun D A => by
  rw [replay hrun D A.liftStreams]
  exact structure' hrun D A

end ThresholdLeanXmssSecurity.DkgSecurityProof
