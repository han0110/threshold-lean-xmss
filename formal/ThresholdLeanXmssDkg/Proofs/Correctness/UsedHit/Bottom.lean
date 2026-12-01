module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Cores
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Slots

/-!
# The hybrid of the hop on the used keys, the bottom slots

`bottomReduction` is the reduction of a bottom slot as code. It pauses the game at the request of
the run of slot `j` (`BottomPause`). `BottomSlotPartCosts`, `BottomLawReal` and `BottomLawFresh`
state its cost and its two laws, and `EndPointsAgree` relates the end points of the two numberings.
`usedHitHop_of_reductions` proves `UsedHitHop` at the error `setupHybridError` from these, from the
statements of the top slots and from `HybridEnd`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The setup of a bottom run that slot `j` takes, `0` or `1`. -/
def slotParity (j : ℕ) : ℕ := (j - runLimit) % 2

/-- The result of the head of a bottom run at one operator, as `bottomHead` gives it. -/
abbrev HeadOut := (List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) × (ℕ × ℕ)

/-- A call of the lifted `forge` in class `c`, namely a local call in class `c`. -/
def LocalForgeInClass {σ : Type} (c : HashClass) :
    ((LocalSpec hs C) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inl t => InClass prims c t
  | .inr _ => False

/-! ## The programs of an operator around the two setups of a bottom run -/

/-- The batches of `jobs` at operator `i` with the PRSS keys `prss`, as `ceremonyRun` after its
setup. -/
def batchesWith (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C) (jobs : List Job) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List (List Bit))) := do
  let outputs ← (chunks settings.batchSize jobs).mapM
    (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam)
  pure (outputs.foldlM (fun acc batch => batch.map (acc ++ ·)) [])

/-- `CheckTiming.firstPart` after its PRSS setup, with the PRSS keys `prss`. -/
def firstAfter (i : C.Party) (keys : Tsig.Keys C) (b : Fin (2 ^ LAYER_HEIGHT)) (prss : PrssKeys C) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let some outputs ← batchesWith prims K circuits settings i keys prss (bottomJobs b) | pure none
  let root ← stepLift (Tsig.treeRoot (roTsig prims) keys.publicParam .bottom
      (unsignedOf outputs).ends b.val)
  let lanes ← stepLift ((roTsig prims).lanes (thInput keys.publicParam (.rnd .top (topKey b))
      ((bottomOpened outputs).2.2.toArray ++ root.toArray)))
  let some (randomizer, x) ← stepLift (Internal.findCodeword (roTsig prims).lanes
      keys.publicParam .top (topKey b) root.toArray (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS)
    | pure none
  pure (some (outputs, root, randomizer, x))

/-- `CheckTiming.secondPart` after its PRSS setup, with the PRSS keys `prss`. -/
def secondAfter (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (prss : PrssKeys C) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option TreeOutput) := do
  let some values ← batchesWith prims K circuits settings i keys prss (signJobs b x.2.2.2)
    | pure none
  let path ← stepLift (heldPath (roTsig prims) keys.publicParam held b)
  let topRoot ← stepLift (layerRoot (roTsig prims).lanes keys.publicParam .top b.val
      x.2.1.toArray (signatureOf x.2.2.1 values path))
  if topRoot ≠ some held.root then pure none else
  pure (some (.bottom ⟨(bottomOpened x.1).1, (bottomOpened x.1).2.1, x.2.1,
    signatureOf x.2.2.1 values path⟩))

/-- The PRSS keys `prss` with the hidden coordinates of `fresh`, when a fresh draw exists. -/
def withFresh (D : C.Coalition) (i : C.Party) (fresh : Option (FreshKeys C)) (prss : PrssKeys C) :
    PrssKeys C :=
  (fresh.map (prssOverlay D i prss)).getD prss

/-- The head of a bottom run in the hybrid: the first setup with the fresh keys `fresh`, the first
ceremony and the search. It is `CheckTiming.bottomHead` with the overlay. -/
def headWith (D : C.Coalition) (fresh : Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    PartyM (RoSpec hs C) C E RealSpec HeadOut :=
  match operator.keys, operator.top with
  | some keys, some _ => prssSetup prims.hash i >>= fun prss =>
      (firstAfter prims K circuits settings i keys b (withFresh D i fresh prss)).run (0, 0) >>=
        fun p => p.1.elim failure fun x => pure (x, p.2)
  | _, _ => failure

/-- The rest of a bottom run after its first setup, from the output `out` of that setup. -/
def afterFirstSetup (i : C.Party) (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (out : Option (Tsig.Keys C)) : PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match operator.keys, operator.top, out with
  | some keys, some _, some k =>
      (firstAfter prims K circuits settings i keys b ⟨k.seed, k.pairKey⟩).run (0, 0) >>= fun p =>
        p.1.elim failure fun x =>
          CheckTiming.bottomTail prims K circuits settings i operator b (x, p.2)
  | _, _, _ => failure

/-- The rest of a bottom run after its second setup, from the head `head` and the output `out` of
that setup. -/
def afterSecondSetup (i : C.Party) (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (head : Option HeadOut) (out : Option (Tsig.Keys C)) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match operator.keys, operator.top, head, out with
  | some keys, some held, some x, some k =>
      (secondAfter prims K circuits settings i keys held b x.1 ⟨k.seed, k.pairKey⟩).run x.2 >>=
        fun p => p.1.elim failure pure
  | _, _, _, _ => failure

/-- The game at the request of the run of slot `j`: the state at the start of the run, the public
output of the signing phase, the tree, and the continuation of `forge`. -/
structure BottomPause (hs : OracleSpec ι) (C : Committee) (σ : Type) where
  state : RealState C σ
  out : Tsig.PublicOutput
  b : Fin (2 ^ LAYER_HEIGHT)
  next : Option (Tsig.BottomTree × Digest) →
    OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec σ)) Tsig.Forgery

/-- The place of a bottom slot after the prefix. -/
inductive BottomPlace (hs : OracleSpec ι) (C : Committee) (σ : Type)
  /-- The game ended before the run of the slot. The slot is absent. -/
  | finished
  /-- The run of the slot has an honest operator without keys or top tree. The slot is dead. -/
  | dead (p : BottomPause hs C σ)
  /-- The setup of the slot starts with each honest operator alive, from the state `adversary` of
  the adversary. For the second setup `heads` holds the head of each operator. -/
  | live (p : BottomPause hs C σ) (adversary : σ) (heads : C.Party → Option HeadOut)
  /-- Second setup only. The head stopped an honest operator, so the slot is dead. -/
  | skip (p : BottomPause hs C σ) (adversary : σ) (heads : C.Party → Option HeadOut)

/-- The oracles of `forge` in hybrid `j`, as in `fixedSigning`. -/
def signingImpl (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (WorldM hs C A.net.State) :=
  fixedForgeImpl prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D A

/-- The parameter of the honest operators of the state `s`. -/
def stateParameter {σ : Type} (D : C.Coalition) (s : RealState C σ) : PublicParam :=
  gameParam D fun i => (s.operators i).keys

/-- The rounds of the head of the run of the pause `p`. -/
def headRounds {σ : Type} (D : C.Coalition) (p : BottomPause hs C σ) : ℕ :=
  CheckTiming.firstRounds circuits settings (stateParameter D p.state) (.bottom p.b)

/-- Each honest operator has keys and a top tree. -/
def AliveAtStart {σ : Type} (D : C.Coalition) (s : RealState C σ) : Prop :=
  ∀ i, i ∉ D.1 → (s.operators i).keys.isSome ∧ (s.operators i).top.isSome

/-- The place at the request of the run of slot `j`. For the second setup it runs the first setup
and the head of the run, with the fresh keys of hybrid `j`. -/
def pauseAt (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) :
    OracleComp (WorldSpec (RoSpec hs C)) (BottomPlace hs C A.net.State) :=
  if ¬ AliveAtStart D p.state then pure (.dead p)
  else if slotParity runLimit j = 0 then pure (.live p p.state.adversary fun _ => none)
  else do
    let fresh ← worldRoles.honest (liftComp ((List.range (treeSetups (.bottom p.b))).mapM fun c =>
      sampleSlot (C := C) j (fixedSlot runLimit p.state.runs (.bottom p.b) + c)) _)
    let (adversary, heads) ← executePhase worldRoles D A.net (headRounds circuits settings D p)
      p.state.adversary fun i =>
        headWith prims K circuits settings D (fresh.getD 0 none) i (p.state.operators i) p.b
    if ∀ i, i ∉ D.1 → (heads i).isSome then pure (.live p adversary heads)
    else pure (.skip p adversary heads)

/-- `forge` with the oracles of hybrid `j`, query by query, up to the request of the run of slot
`j`. At the end of `forge` it runs the win test, as `fixedSigning`. -/
def forgeWalk (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput) :
    OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        Tsig.Forgery →
      WorldM hs C A.net.State (BottomPlace hs C A.net.State)
  | .pure forgery => do
      let s ← get
      let _ ← StateT.lift (worldRoles.honest
        (checkHeld prims.hash.toHash D s out.publicKey forgery))
      pure .finished
  | .liftBind (Sum.inr (Sum.inl (.tree b))) next => do
      let s ← get
      if mayRun runLimit D s (.bottom b) ∧
          fixedSlot runLimit s.runs (.bottom b) + slotParity runLimit j = j then
        StateT.lift (pauseAt prims K circuits settings runLimit j D A ⟨s, out, b, next⟩)
      else do
        let answer ← signingImpl prims K circuits settings runLimit j D A
          (Sum.inr (Sum.inl (.tree b)))
        forgeWalk j D A out (next answer)
  | .liftBind t next => do
      let answer ← signingImpl prims K circuits settings runLimit j D A t
      forgeWalk j D A out (next answer)

/-- The prefix of hybrid `j` up to bottom slot `j`. -/
def bottomPrefix (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (BottomPlace hs C A.net.State) := do
  let state ← worldRoles.adversary A.net.start
  let (state, keys) ← executePhase worldRoles D A.net setupRounds state fun i =>
    (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound worldRoles D A.net state fun i =>
    (keys i).map fun k => prims.hash.voteSeed k.publicParam
  let (place, _) ← (do
      fixedTreeRuns prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D A.net
        .top runLimit
      match topHolder D (← get) with
      | none => pure BottomPlace.finished
      | some out => forgeWalk prims K circuits settings runLimit j D A out (A.forge out) :
        WorldM hs C A.net.State (BottomPlace hs C A.net.State)).run (seedState D state keys ok)
  pure place

/-- The state after the run of the pause `p` with the result `r` of its phase and the vote, as
`fixedTreeRun`. -/
def finishRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (p : BottomPause hs C net.State) (r : net.State × (C.Party → Option TreeOutput)) :
    OracleComp (WorldSpec (RoSpec hs C)) (RealState C net.State) := do
  let s := p.state
  let bad ← worldRoles.honest
    (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys) (.bottom p.b) r.2)
  let (state, ok) ← voteRound worldRoles D net r.1 fun i =>
    (r.2 i).bind (treeVote prims.hash (.bottom p.b))
  pure (afterRun D s state r.2 bad ok (.bottom p.b))

/-- The game after the run of the pause `p` ended in the state `s`, in hybrid `j + 1`: the answer
of the request, the rest of `forge` and the win test. -/
def resumeAfter (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) (s : RealState C A.net.State) :
    OracleComp (WorldSpec (RoSpec hs C)) Unit := do
  let (answer, s) ← (do
      let s ← get
      match heldBottom D s.operators p.b with
      | some tree => do
          let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
            (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey p.b))))
          pure (some (tree, opened))
      | none => pure none : WorldM hs C A.net.State (Option (Tsig.BottomTree × Digest))).run s
  let (forgery, s) ← (simulateQ (signingImpl prims K circuits settings runLimit (j + 1) D A)
    (p.next answer)).run s
  let _ ← worldRoles.honest (checkHeld prims.hash.toHash D s p.out.publicKey forgery)
  pure ()

/-- The game after bottom slot `j`, from the place and the outputs `out` of the setup of the
slot. -/
def bottomRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    BottomPlace hs C A.net.State → (C.Party → Option (Tsig.Keys C)) →
      OracleComp (WorldSpec (RoSpec hs C)) Unit
  | .finished, _ => pure ()
  | .dead p, _ => do
      let ((), s) ← (fixedTreeRun prims K circuits settings runLimit (j + 1)
        (wrongOutput prims.hash.toHash D) D A.net (.bottom p.b)).run p.state
      resumeAfter prims K circuits settings runLimit j D A p s
  | .live p adversary heads, out => do
      let r ← if slotParity runLimit j = 0 then
          executePhase worldRoles D A.net (treeFuel circuits settings - setupRounds) adversary
            fun i => afterFirstSetup prims K circuits settings i (p.state.operators i) p.b (out i)
        else
          executePhase worldRoles D A.net
            (treeFuel circuits settings - headRounds circuits settings D p - setupRounds) adversary
            fun i => afterSecondSetup prims K circuits settings i (p.state.operators i) p.b
              (heads i) (out i)
      resumeAfter prims K circuits settings runLimit j D A p (← finishRun prims D A.net p r)
  | .skip p adversary heads, _ => do
      let r ← executePhase worldRoles D A.net
        (treeFuel circuits settings - headRounds circuits settings D p) adversary
        fun i => (heads i).elim failure
          (CheckTiming.bottomTail prims K circuits settings i (p.state.operators i) p.b)
      resumeAfter prims K circuits settings runLimit j D A p (← finishRun prims D A.net p r)

/-- The adversary of the reduction of bottom slot `j`. -/
def bottomReduction (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    NetAdversary (RoSpec hs C) C E where
  State := KeyJointState hs C × BottomPlace hs C A.net.State
  start := (fun r => (r.2, r.1)) <$>
    (simulateQ (slotHandler prims D) (bottomPrefix prims K circuits settings runLimit j D A)).run
      keyJointInitial
  round st sent := match st.2 with
    | .live p adversary heads => (fun r => ((r.2, .live p r.1.1 heads), r.1.2)) <$>
        (simulateQ (slotHandler prims D) (worldRoles.adversary (A.net.round adversary sent))).run
          st.1
    | _ => pure (st, fun _ _ => none)

/-- The pause belongs to slot `j`, each tree has at most `runLimit` runs, the run of the pause is
allowed, and the continuation of `forge` has at most `forge` calls of the class `prssSetup` for
each answer. -/
def PauseInRange {σ : Type} (forge j : ℕ) (p : BottomPause hs C σ) : Prop :=
  fixedSlot runLimit p.state.runs (.bottom p.b) + slotParity runLimit j = j ∧
    (∀ t, p.state.runs t ≤ runLimit) ∧ p.state.runs (.bottom p.b) < runLimit ∧
    ∀ a, IsQueryBoundP (p.next a) (LocalForgeInClass prims .prssSetup) forge

/-- The test of the distinguisher on the data of the place. A dead place must be dead at its
start. -/
def PlaceGuard {σ : Type} (forge j : ℕ) (D : C.Coalition) : BottomPlace hs C σ → Prop
  | .finished => True
  | .dead p => PauseInRange prims runLimit forge j p ∧ ¬ AliveAtStart D p.state
  | .live p _ _ => PauseInRange prims runLimit forge j p
  | .skip p _ _ => PauseInRange prims runLimit forge j p

/-- The distinguisher of the reduction of bottom slot `j`. Under the guard it runs the rest of the
game on the private state and reads `UsedHit`. -/
def bottomDistinguisher (forge j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Distinguisher hs C (bottomReduction prims K circuits settings runLimit j D A).State
      (Tsig.Keys C) := fun r =>
  if PlaceGuard prims runLimit forge j D r.1.2 then
    (fun x => decide (UsedHit prims D x.2)) <$>
      (simulateQ (slotHandler prims D)
        (bottomRest prims K circuits settings runLimit j D A r.1.2 r.2)).run r.1.1
  else pure false

/-! ## The cost certificate -/

/-- The cost of each part of the reduction of bottom slot `j` in the class `prssSetup`. The start
holds the seed generation, the top runs, `k = (j - runLimit) / 2` bottom runs, the head of run `k`
when `slotParity runLimit j = 1`, and `forge` up to the request. The distinguisher holds the rest
of run `k` with its vote, the other bottom runs and the rest of `forge`. -/
def BottomSlotPartCosts : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (start step forge : ℕ),
    IsQueryBoundP A.net.start (NetInClass prims .prssSetup) start →
    (∀ st sent, IsQueryBoundP (A.net.round st sent) (NetInClass prims .prssSetup) step) →
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
      IsQueryBoundP (bottomReduction prims K circuits settings runLimit j D A.liftStreams).start
        prims.Counted
        (start + (setupRounds + 1 + (runLimit + (j - runLimit) / 2 + slotParity runLimit j) *
          (treeFuel circuits settings + 1)) * step + forge + j * setupClassCalls C) ∧
      (∀ st sent, IsQueryBoundP
        ((bottomReduction prims K circuits settings runLimit j D A.liftStreams).round st sent)
        prims.Counted step) ∧
      (∀ r, IsQueryBoundP
        (bottomDistinguisher prims K circuits settings runLimit forge j D A.liftStreams r)
        prims.Counted
        (forge + (treeFuel circuits settings + 1) * step + setupClassCalls C +
          (runLimit * 2 ^ LAYER_HEIGHT - (j - runLimit) / 2 - 1) *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)))

/-- The cost certificate of bottom slot `j`, for the class budget of the adversary. -/
def BottomSlotCost : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q start step forge : ℕ),
    start + gameRounds circuits settings runLimit * step + forge ≤ q →
    IsQueryBoundP A.net.start (NetInClass prims .prssSetup) start →
    (∀ st sent, IsQueryBoundP (A.net.round st sent) (NetInClass prims .prssSetup) step) →
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
      IsQueryBounded prims (bottomReduction prims K circuits settings runLimit j D A.liftStreams)
        (bottomDistinguisher prims K circuits settings runLimit forge j D A.liftStreams)
        setupRounds (2 * q + honestSetupCalls runLimit C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The sum of the part costs of a bottom slot. It holds `gameRounds + 3 + (treeFuel + 1)`
rounds, two copies of `forge` and `gameSetups` setups. A game round count of at least
`3 + (treeFuel + 1)` pays the extra rounds and the second `forge` from the second `q`. -/
theorem bottomSlotCost_arith (q j start step forge : ℕ) (hlo : runLimit ≤ j)
    (hhi : j < gameSetups runLimit)
    (hq : start + gameRounds circuits settings runLimit * step + forge ≤ q) :
    (start + (setupRounds + 1 + (runLimit + (j - runLimit) / 2 + slotParity runLimit j) *
        (treeFuel circuits settings + 1)) * step + forge + j * setupClassCalls C) +
        setupRounds * step +
      (forge + (treeFuel circuits settings + 1) * step + setupClassCalls C +
        (runLimit * 2 ^ LAYER_HEIGHT - (j - runLimit) / 2 - 1) *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)) ≤
      2 * q + honestSetupCalls runLimit C := by
  rw [honestSetupCalls_eq]
  simp only [gameSetups, slotParity, gameRounds, setupRounds] at hhi hq ⊢
  set t := treeFuel circuits settings
  set h := setupClassCalls C
  set B := 2 ^ LAYER_HEIGHT
  obtain ⟨m, rfl⟩ : ∃ m, j = runLimit + m := ⟨j - runLimit, by omega⟩
  have hm : runLimit + m - runLimit = m := by omega
  rw [hm]
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 2 ∧ m = 2 * k + c :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by omega), by omega⟩
  have hdiv : (2 * k + c) / 2 = k := by omega
  have hmod : (2 * k + c) % 2 = c := by omega
  rw [hdiv, hmod]
  have hk : k + 1 ≤ runLimit * B := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, runLimit * B = k + 1 + r := ⟨runLimit * B - (k + 1), by omega⟩
  have hsub : runLimit * B - k - 1 = r := by omega
  rw [hsub]
  have hL : 1 ≤ runLimit := by
    rcases Nat.eq_zero_or_pos runLimit with h0 | h0
    · subst h0; simp at hhi
    · exact h0
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hround : (3 + (t + 1)) * step ≤ (3 + (1 + runLimit * (1 + B) * (t + 1))) * step := by
    apply Nat.mul_le_mul_right
    have : t + 1 ≤ runLimit * (1 + B) * (t + 1) := Nat.le_mul_of_pos_left (t + 1) (by positivity)
    omega
  have hc1 : c * (t + 1) * step ≤ (t + 1) * step := by
    have : c ≤ 1 := by omega
    calc c * (t + 1) * step ≤ 1 * (t + 1) * step := by gcongr
      _ = (t + 1) * step := by ring
  have hch : c * h ≤ h := by
    have : c ≤ 1 := by omega
    calc c * h ≤ 1 * h := by gcongr
      _ = h := by ring
  nlinarith

omit [Fintype E] [DecidableEq E] in
/-- The parts give the cost certificate of a bottom slot. -/
theorem bottomSlotCost_of_parts (parts : BottomSlotPartCosts prims K circuits settings runLimit) :
    BottomSlotCost prims K circuits settings runLimit := by
  intro D A q start step forge hsum hs hr hf j hlo hhi
  obtain ⟨hstart, hround, hfinal⟩ := parts D A start step forge hs hr hf j hlo hhi
  exact ⟨_, _, _,
    bottomSlotCost_arith circuits settings runLimit q j start step forge hlo hhi hsum, hstart,
    hround, hfinal⟩

/-! ## The acceptance laws -/

/-- The real law of bottom slot `j`, for an adversary whose `forge` has at most `forge` calls of
the class `prssSetup`. -/
def BottomLawReal : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (forge : ℕ),
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
      fixedProb prims K circuits settings runLimit D A j =
        prims.accepts (distinguish
          (setupExec prims D (bottomReduction prims K circuits settings runLimit j D A.liftStreams))
          (bottomDistinguisher prims K circuits settings runLimit forge j D A.liftStreams))

/-- The fresh law of bottom slot `j`. -/
def BottomLawFresh : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (forge : ℕ),
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
      fixedProb prims K circuits settings runLimit D A (j + 1) =
        prims.accepts (distinguish
          (setupExec prims D (bottomReduction prims K circuits settings runLimit j D A.liftStreams))
          (seedGenHiddenZ D
            (bottomDistinguisher prims K circuits settings runLimit forge j D A.liftStreams)))

/-- The end points of the fixed and of the old numbering have one probability.
Each slot of an allowed run is below `gameSetups` in both numberings, so both draw fresh keys for
each slot that a run reaches. -/
def EndPointsAgree : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    fixedProb prims K circuits settings runLimit D A (gameSetups runLimit) =
      hybridProb prims K circuits settings runLimit D A (gameSetups runLimit)

omit [Fintype E] [DecidableEq E] in
/-- The old end point gives `FixedEnd`. -/
theorem fixedEnd_of_hybridEnd (agree : EndPointsAgree prims K circuits settings runLimit)
    (finish : HybridEnd prims K circuits settings runLimit) :
    FixedEnd prims K circuits settings runLimit := by
  intro D A q bounded
  rw [agree D A]
  exact finish D A q bounded

/-! ## The glue -/

omit [Fintype E] [DecidableEq E] in
/-- The reduction of the bottom slots with its cost and its laws gives `BottomSlotContract`. -/
theorem bottomSlotContract_of_reduction (cost : BottomSlotCost prims K circuits settings runLimit)
    (real : BottomLawReal prims K circuits settings runLimit)
    (fresh : BottomLawFresh prims K circuits settings runLimit) :
    BottomSlotContract prims K circuits settings runLimit := by
  intro D A q bounded j hlo hhi
  obtain ⟨start, step, forge, hsum, hs, hr, hf⟩ :=
    dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded .prssSetup
  exact ⟨bottomReduction prims K circuits settings runLimit j D A.liftStreams,
    bottomDistinguisher prims K circuits settings runLimit forge j D A.liftStreams,
    cost D A q start step forge hsum hs hr hf j hlo hhi, real D A forge hf j hlo hhi,
    fresh D A forge hf j hlo hhi⟩

omit [Fintype E] [DecidableEq E] in
/-- `UsedHitHop` at the error `setupHybridError` from the reductions of both slot kinds. No premise
is an existential contract. -/
theorem usedHitHop_of_reductions (topCost : TopSlotPartCosts prims K circuits settings runLimit)
    (topReal : TopLawReal prims K circuits settings runLimit)
    (topFresh : TopLawFresh prims K circuits settings runLimit)
    (bottomCost : BottomSlotPartCosts prims K circuits settings runLimit)
    (bottomReal : BottomLawReal prims K circuits settings runLimit)
    (bottomFresh : BottomLawFresh prims K circuits settings runLimit)
    (agree : EndPointsAgree prims K circuits settings runLimit)
    (finish : HybridEnd prims K circuits settings runLimit) :
    UsedHitHop prims K circuits settings runLimit (setupHybridError runLimit C) :=
  usedHitHop_of_fixedHybrids prims K circuits settings runLimit
    (topSlotContract_of_reduction prims K circuits settings runLimit
      (topSlotCost_of_parts prims K circuits settings runLimit topCost) topReal topFresh)
    (bottomSlotContract_of_reduction prims K circuits settings runLimit
      (bottomSlotCost_of_parts prims K circuits settings runLimit bottomCost) bottomReal
        bottomFresh)
    (fixedEnd_of_hybridEnd prims K circuits settings runLimit agree finish)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
