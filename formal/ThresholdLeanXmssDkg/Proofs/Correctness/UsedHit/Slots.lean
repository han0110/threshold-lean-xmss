module

public import ThresholdLeanXmssDkg.Proofs.Base.Functionalities
public import ThresholdLeanXmssDkg.Proofs.Correctness.SlotHybrid
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenFinish

/-!
# The hybrid of the hop on the used keys, the top slots

`fixedSlot` numbers the setups of a game with the top slots first, and `fixedGame j` is hybrid `j`,
which draws fresh hidden keys for the slots below `j`. `topReduction` is the reduction of top slot
`j` as code. `UsedHitHop` follows from the contracts of both slot kinds and `FixedEnd`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

/-- The telescope of `n` adjacent steps of size at most `ε`. -/
theorem le_add_of_steps (p : ℕ → ℝ) (ε : ℝ) :
    ∀ n, (∀ j < n, |p j - p (j + 1)| ≤ ε) → p 0 ≤ p n + n * ε
  | 0, _ => by simp
  | n + 1, h => by
    have ih := le_add_of_steps p ε n fun j hj => h j (by omega)
    have hn := (abs_le.1 (h n (by omega))).2
    push_cast
    linarith

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

/-! ## The slots with the top slots first -/

section Slots

variable (runLimit : ℕ)

/-- The first slot of a run of `tree` after the runs `runs`. Top run `r` takes slot `r`. The runs of
the bottom trees take the slots from `runLimit` on, two for each run. -/
def fixedSlot (runs : Tree → ℕ) : Tree → ℕ
  | .top => runs .top
  | .bottom _ => runLimit + ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) * treeSetups (.bottom b)

end Slots

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## The hybrid games with the top slots first -/

/-- One run of `tree` in hybrid `j`, as `hybridTreeRun` with `fixedSlot`. -/
def fixedTreeRun (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : WorldM hs C net.State Unit := do
  let s ← get
  let fresh ← StateT.lift (worldRoles.honest (liftComp ((List.range (treeSetups tree)).mapM
    fun c => sampleSlot (C := C) j (fixedSlot runLimit s.runs tree + c)) _))
  let (state, outputs) ← StateT.lift (executePhase worldRoles D net (treeFuel circuits settings)
    s.adversary fun i =>
      slotProgram prims K circuits settings D (fun c => fresh.getD c none) i (s.operators i) tree)
  let bad ← StateT.lift (worldRoles.honest (monitor (fun i => (s.operators i).keys) tree outputs))
  let (state, ok) ← StateT.lift (voteRound worldRoles D net state fun i =>
    (outputs i).bind (treeVote prims.hash tree))
  set (afterRun D s state outputs bad ok tree)

/-- At most `count` runs of `tree` in hybrid `j`. -/
def fixedTreeRuns (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ℕ → WorldM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      fixedTreeRun prims K circuits settings runLimit j monitor D net tree
      fixedTreeRuns j monitor D net tree count

/-- A request of bottom tree `b` in hybrid `j`. -/
def fixedTreeRequest (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    WorldM hs C net.State (Option (Tsig.BottomTree × Digest)) := do
  fixedTreeRuns prims K circuits settings runLimit j monitor D net (.bottom b) 1
  let s ← get
  match heldBottom D s.operators b with
  | some tree => do
      let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
        (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))))
      pure (some (tree, opened))
  | none => pure none

/-- The operators in hybrid `j`. -/
def fixedOracles (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    QueryImpl (Tsig.OperatorSpec C) (WorldM hs C net.State) := fun request =>
  match request with
  | .corrupt _ => pure none
  | .tree b => fixedTreeRequest prims K circuits settings runLimit j monitor D net b
  | .round1 i J leafIndex message =>
      signRequest worldRoles prims.hash D i leafIndex (.round1 i J leafIndex message)
  | .round2 i J leafIndex message parts =>
      signRequest worldRoles prims.hash D i leafIndex (.round2 i J leafIndex message parts)

/-- The oracles of the forger in hybrid `j`. -/
def fixedForgeImpl (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      (WorldM hs C A.net.State) := fun t =>
  match t with
  | .inl t => StateT.lift (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))
  | .inr (.inl request) =>
      fixedOracles prims K circuits settings runLimit j monitor D A.net request
  | .inr (.inr .read) => (·.adversary) <$> get
  | .inr (.inr (.write state)) => modify fun s => { s with adversary := state }

/-- The signing phase in hybrid `j`. -/
def fixedSigning (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) : WorldM hs C A.net.State Bool := do
  match topHolder D (← get) with
  | none => pure false
  | some out => do
      let forgery ← simulateQ (fixedForgeImpl prims K circuits settings runLimit j monitor D A)
        (A.forge out)
      let s ← get
      StateT.lift (worldRoles.honest (checkHeld prims.hash.toHash D s out.publicKey forgery))

/-- The run of the game in hybrid `j`. -/
def fixedRun (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (Bool × Bool × RealState C A.net.State) := do
  let state ← worldRoles.adversary A.net.start
  let (state, keys) ← executePhase worldRoles D A.net setupRounds state fun i =>
    (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound worldRoles D A.net state fun i =>
    (keys i).map fun k => prims.hash.voteSeed k.publicParam
  let (win, s) ← (do
      fixedTreeRuns prims K circuits settings runLimit j monitor D A.net .top runLimit
      fixedSigning prims K circuits settings runLimit j monitor D A).run
        (seedState D state keys ok)
  pure (win, ok, s)

/-- Hybrid `j` with the top slots first. The slots below `j` have fresh hidden keys. -/
def fixedGame (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  (·.2.2.flag) <$> fixedRun prims K circuits settings runLimit j
    (wrongOutput prims.hash.toHash D) D A

/-- `p j`, the probability of `UsedHit` at the end of hybrid `j` in `jointKeyWorld`. -/
def fixedProb (D : C.Coalition) (A : Adversary hs C E) (j : ℕ) : ℝ :=
  usedHitProb prims D (fixedGame prims K circuits settings runLimit j D A.liftStreams)

/-! ## The start point -/

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRun_zero (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    fixedTreeRun prims K circuits settings runLimit 0 monitor D net tree =
      treeRun worldRoles prims.hash circuits settings D
        (treeProgram prims.hash K circuits settings) net monitor tree := by
  unfold fixedTreeRun treeRun
  have hnone : (fun c => (List.map (fun _ => (none : Option (FreshKeys C)))
      (List.range (treeSetups tree))).getD c none) = fun _ => none := by
    funext c
    simp [List.getD_eq_getElem?_getD]
  have hlift : ∀ {α : Type} (a : α),
      (StateT.lift (pure a : OracleComp (WorldSpec (RoSpec hs C)) α) :
        WorldM hs C net.State α) = pure a := fun a => rfl
  simp only [HybridStartProof.mapM_sampleSlot_zero, liftComp_pure, worldRoles, free,
    simulateQ_pure, hlift, pure_bind, hnone,
    HybridStartProof.slotProgram_eq prims K circuits settings D (fun _ => none) (fun _ => rfl)]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRuns_zero (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, fixedTreeRuns prims K circuits settings runLimit 0 monitor D net tree count =
      treeRuns worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net monitor tree count
  | 0 => rfl
  | count + 1 => by
    simp only [fixedTreeRuns, treeRuns, fixedTreeRun_zero,
      fixedTreeRuns_zero monitor D net tree count]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedOracles_zero (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    fixedOracles prims K circuits settings runLimit 0 monitor D net =
      realOracles worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net monitor := by
  funext request
  cases request with
  | tree b =>
    simp only [fixedOracles, realOracles, fixedTreeRequest, treeRequest, fixedTreeRuns_zero]
    rfl
  | _ => rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedSigning_zero (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) :
    fixedSigning prims K circuits settings runLimit 0 monitor D A =
      signingPhase worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A monitor := by
  have himpl : fixedForgeImpl prims K circuits settings runLimit 0 monitor D A =
      forgeImpl worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A monitor := by
    funext t
    rcases t with t | request | _ | _ <;>
      simp only [fixedForgeImpl, forgeImpl, fixedOracles_zero]
    rfl
  simp only [fixedSigning, signingPhase, himpl]
  rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedGame_zero (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    fixedGame prims K circuits settings runLimit 0 D A =
      World.dkgTreeGame prims.hash circuits settings D runLimit K A := by
  simp only [fixedGame, World.dkgTreeGame, fixedRun, dkgTsigRun, gameRun, fixedTreeRuns_zero,
    fixedSigning_zero]

omit [Fintype E] [DecidableEq E] in
/-- The start point. Hybrid `0` has the probability of the event of `UsedHitHop`. -/
theorem fixedStart (D : C.Coalition) (A : Adversary hs C E) :
    fixedProb prims K circuits settings runLimit D A 0 =
      usedHitProb prims D (World.dkgTreeGame prims.hash circuits settings D runLimit K
        A.liftStreams) := by
  unfold fixedProb
  rw [fixedGame_zero]

/-! ## The reduction of top slot `j` as code -/

/-- The handler of the reduction. A call of the class `prssSetup` on either copy goes to the oracle of
the challenger. Each other query runs `jointKeyWorld` on the private state with private coins. -/
def slotHandler (D : C.Coalition) :
    QueryImpl (WorldSpec (RoSpec hs C))
      (StateT (KeyJointState hs C) (OracleComp (LocalSpec hs C))) := fun t =>
  match t with
  | .inl (.inl (.inr (.inl q))) =>
      if CellInClass prims .prssSetup q then
        liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q))))
      else StateT.mk fun s =>
        liftComp ((jointKeyWorld prims D false (.inl (.inl (.inr (.inl q))))).run s) _
  | .inr (.inr (.inl q)) =>
      if CellInClass prims .prssSetup q then
        liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q))))
      else StateT.mk fun s =>
        liftComp ((jointKeyWorld prims D false (.inr (.inr (.inl q)))).run s) _
  | t => StateT.mk fun s => liftComp ((jointKeyWorld prims D false t).run s) _

/-- The place of top slot `j` after the prefix of the game. -/
inductive TopPlace (C : Committee) (σ : Type)
  /-- Top run `j` starts and each honest operator has keys. Its setup is the slot. -/
  | live (s : RealState C σ)
  /-- No live slot. With `runJ`, top run `j` starts and an honest operator has no keys, so the slot is
  dead. Without `runJ`, the loop of the top runs ended before run `j`, so the slot is absent. -/
  | skip (s : RealState C σ) (runJ : Bool)

/-- The first `count` top runs of hybrid `j`. The result is true when each of them ran. -/
def topLoop (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    ℕ → WorldM hs C net.State Bool
  | 0 => pure true
  | count + 1 => do
    if mayRun runLimit D (← get) .top then
      fixedTreeRun prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net
        .top
      topLoop j D net count
    else pure false

/-- The prefix of hybrid `j` up to top slot `j`. It runs the seed generation with its vote and top
runs `0` to `j - 1`, and it stops before the fresh keys and the setup of top run `j`. -/
def topPrefix (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (TopPlace C A.net.State) := do
  let state ← worldRoles.adversary A.net.start
  let (state, keys) ← executePhase worldRoles D A.net setupRounds state fun i =>
    (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound worldRoles D A.net state fun i =>
    (keys i).map fun k => prims.hash.voteSeed k.publicParam
  let (ran, s) ← (topLoop prims K circuits settings runLimit j D A.net j).run
    (seedState D state keys ok)
  if ran = true ∧ mayRun runLimit D s .top then
    if ∀ i, i ∉ D.1 → (s.operators i).keys.isSome then pure (.live s) else pure (.skip s true)
  else pure (.skip s false)

/-- The program of operator `i` in a top run after its PRSS setup, with the PRSS keys `prss`. It is
the rest of `newTree` at `.top`. -/
def topAfterSetup (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput := do
  let ctx : Context C := ⟨i, keys, prss⟩
  let some output ← (ceremonyOutput (ceremonyHash prims.hash) keys.publicParam
      (batched settings.batchSize (fun jobs => do
        let (label, k) ← get
        let inputs ← StateT.lift (jobs.mapM (inputShares prims.hash ctx))
        let (outputs, state) ← StateT.lift ((runJobs K
          (realRunBuildingBlocks prims.hash K ctx settings.mode)
          (jobs.map (circuits keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], label, k⟩)
        set (state.label, k + 1)
        pure (some outputs))) emptyHeld .top).run' (0, 0) | failure
  pure output

/-- The game after top run `j` from the state `s`, in hybrid `j + 1`, namely the later top runs and
the signing. It gives the flag. -/
def topRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) : OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  (fun r => r.2.flag) <$> (do
    fixedTreeRuns prims K circuits settings runLimit (j + 1) (wrongOutput prims.hash.toHash D) D
      A.net .top (runLimit - (j + 1))
    fixedSigning prims K circuits settings runLimit (j + 1) (wrongOutput prims.hash.toHash D) D
      A).run s

/-- The rest of a live top run `j` after its setup, with its vote, from the state `s` of the prefix,
the state of the adversary and the setup outputs `r`, and then `topRest`. -/
def topLiveRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) (r : A.net.State × (C.Party → Option (Tsig.Keys C))) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let (state, outputs) ← executePhase worldRoles D A.net
    (treeFuel circuits settings - setupRounds) r.1 fun i =>
      match (s.operators i).keys, r.2 i with
      | some keys, some k => topAfterSetup prims K circuits settings i keys ⟨k.seed, k.pairKey⟩
      | _, _ => failure
  let bad ← worldRoles.honest
    (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys) .top outputs)
  let (state, ok) ← voteRound worldRoles D A.net state fun i =>
    (outputs i).bind (treeVote prims.hash .top)
  topRest prims K circuits settings runLimit j D A (afterRun D s state outputs bad ok .top)

/-- The rest of the game when top slot `j` is dead (`runJ`) or absent. A dead run `j` runs as in
hybrid `j + 1`. -/
def topSkipRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) (runJ : Bool) : OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  if runJ then do
    let ((), s) ← (fixedTreeRun prims K circuits settings runLimit (j + 1)
      (wrongOutput prims.hash.toHash D) D A.net .top).run s
    topRest prims K circuits settings runLimit j D A s
  else (fun r => r.2.flag) <$> (fixedSigning prims K circuits settings runLimit (j + 1)
    (wrongOutput prims.hash.toHash D) D A).run s

/-- The adversary of the reduction of top slot `j`. Its state is the private part of `jointKeyWorld`
and the place of the slot. -/
def topReduction (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    NetAdversary (RoSpec hs C) C E where
  State := KeyJointState hs C × TopPlace C A.net.State
  start := (fun r => (r.2, r.1)) <$>
    (simulateQ (slotHandler prims D) (topPrefix prims K circuits settings runLimit j D A)).run
      keyJointInitial
  round st sent := match st.2 with
    | .live s => (fun r => ((r.2, .live { s with adversary := r.1.1 }), r.1.2)) <$>
        (simulateQ (slotHandler prims D) (worldRoles.adversary (A.net.round s.adversary sent))).run
          st.1
    | .skip _ _ => pure (st, fun _ _ => none)

/-- The distinguisher of the reduction of top slot `j`. It runs the rest of the game on the private
state and reads `UsedHit`. -/
def topDistinguisher (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Distinguisher hs C (topReduction prims K circuits settings runLimit j D A).State
      (Tsig.Keys C) := fun r =>
  let rest := match r.1.2 with
    | .live s => topLiveRest prims K circuits settings runLimit j D A s (s.adversary, r.2)
    | .skip s runJ => topSkipRest prims K circuits settings runLimit j D A s runJ
  (fun x => decide (UsedHit prims D x.2)) <$> (simulateQ (slotHandler prims D) rest).run r.1.1

/-! ## The cost certificate -/

/-- The calls of the class `prssSetup` of one PRSS setup, at most `n (4 n + termCount C)`. -/
def setupClassCalls (C : Committee) : ℕ := C.n * (4 * C.n + termCount C)

/-- The cost of each part of the reduction of top slot `j` in the class `prssSetup`. The start holds
the seed generation and `j` top runs with their votes and setups, and each of the three rounds one
round of the adversary. The distinguisher holds at most `runLimit - j` top runs, `runLimit` runs
of each bottom tree, with their votes and setups, and `forge`. -/
def TopSlotPartCosts : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (start step forge : ℕ),
    IsQueryBoundP A.net.start (NetInClass prims .prssSetup) start →
    (∀ st sent, IsQueryBoundP (A.net.round st sent) (NetInClass prims .prssSetup) step) →
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j < runLimit,
      IsQueryBoundP (topReduction prims K circuits settings runLimit j D A.liftStreams).start
        prims.Counted
        (start + (setupRounds + 1 + j * (treeFuel circuits settings + 1)) * step +
          j * setupClassCalls C) ∧
      (∀ st sent, IsQueryBoundP
        ((topReduction prims K circuits settings runLimit j D A.liftStreams).round st sent)
        prims.Counted step) ∧
      (∀ r, IsQueryBoundP
        (topDistinguisher prims K circuits settings runLimit j D A.liftStreams r) prims.Counted
        ((runLimit - j) * ((treeFuel circuits settings + 1) * step + setupClassCalls C) + forge +
          runLimit * 2 ^ LAYER_HEIGHT *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)))

/-- The cost certificate of top slot `j`. The reduction is `q`-query bounded at the budget of the
hybrid step. -/
def TopSlotCost : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ j < runLimit, IsQueryBounded prims
      (topReduction prims K circuits settings runLimit j D A.liftStreams)
      (topDistinguisher prims K circuits settings runLimit j D A.liftStreams) setupRounds
      (2 * q + honestSetupCalls runLimit C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The honest calls of the class `prssSetup` of a game are `gameSetups` setups. -/
theorem honestSetupCalls_eq :
    honestSetupCalls runLimit C = gameSetups runLimit * setupClassCalls C := by
  simp only [honestSetupCalls, setupClassCalls, Nat.mul_assoc]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The sum of the part costs. Start, three rounds and distinguisher stay within
`2 q + honestSetupCalls`, because the parts hold `gameRounds + 3` rounds and `gameSetups` setups. -/
theorem topSlotCost_arith (q j start step forge : ℕ) (hj : j < runLimit)
    (hq : start + gameRounds circuits settings runLimit * step + forge ≤ q) :
    (start + (setupRounds + 1 + j * (treeFuel circuits settings + 1)) * step +
        j * setupClassCalls C) +
      setupRounds * step +
      ((runLimit - j) * ((treeFuel circuits settings + 1) * step + setupClassCalls C) + forge +
        runLimit * 2 ^ LAYER_HEIGHT *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)) ≤
      2 * q + honestSetupCalls runLimit C := by
  obtain ⟨m, rfl⟩ : ∃ m, runLimit = j + 1 + m := ⟨runLimit - (j + 1), by omega⟩
  have hsub : j + 1 + m - j = m + 1 := by omega
  rw [hsub, honestSetupCalls_eq]
  simp only [gameRounds, gameSetups, setupRounds] at hq ⊢
  set t := treeFuel circuits settings
  set h := setupClassCalls C
  set L := 2 ^ LAYER_HEIGHT
  have h3 : 3 * step ≤ q :=
    (Nat.mul_le_mul_right step
      (Nat.le_add_right 3 (1 + (j + 1 + m) * (1 + L) * (t + 1)))).trans (by omega)
  nlinarith

omit [Fintype E] [DecidableEq E] in
/-- The parts give the cost certificate. -/
theorem topSlotCost_of_parts (parts : TopSlotPartCosts prims K circuits settings runLimit) :
    TopSlotCost prims K circuits settings runLimit := by
  intro D A q bounded j hj
  obtain ⟨start, step, forge, hsum, hs, hr, hf⟩ :=
    dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded .prssSetup
  obtain ⟨hstart, hround, hfinal⟩ := parts D A start step forge hs hr hf j hj
  exact ⟨_, _, _, topSlotCost_arith circuits settings runLimit q j start step forge hj hsum,
    hstart, hround, hfinal⟩

/-! ## The acceptance laws -/

/-- The real law. The reduction with the real challenger accepts with the probability of hybrid
`j`. -/
def TopLawReal : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E), ∀ j < runLimit,
    fixedProb prims K circuits settings runLimit D A j =
      prims.accepts (distinguish
        (setupExec prims D (topReduction prims K circuits settings runLimit j D A.liftStreams))
        (topDistinguisher prims K circuits settings runLimit j D A.liftStreams))

/-- The fresh law. The reduction with the challenger of the fresh hidden keys accepts with the
probability of hybrid `j + 1`. -/
def TopLawFresh : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E), ∀ j < runLimit,
    fixedProb prims K circuits settings runLimit D A (j + 1) =
      prims.accepts (distinguish
        (setupExec prims D (topReduction prims K circuits settings runLimit j D A.liftStreams))
        (seedGenHiddenZ D (topDistinguisher prims K circuits settings runLimit j D A.liftStreams)))

/-! ## The two commutations that the laws need -/

/-- One step of the hybrid at slot `j`, at the budget `budget`. -/
def SlotStep (budget : ℕ) (D : C.Coalition) (A : Adversary hs C E) (j : ℕ) : Prop :=
  ∃ (Aj : NetAdversary (RoSpec hs C) C E) (Zj : Distinguisher hs C Aj.State (Tsig.Keys C)),
    IsQueryBounded prims Aj Zj setupRounds budget ∧
    fixedProb prims K circuits settings runLimit D A j =
      prims.accepts (distinguish (setupExec prims D Aj) Zj) ∧
    fixedProb prims K circuits settings runLimit D A (j + 1) =
      prims.accepts (distinguish (setupExec prims D Aj) (seedGenHiddenZ D Zj))

/-- The steps of the hybrid on the top slots. -/
def TopSlotContract : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ j < runLimit,
      SlotStep prims K circuits settings runLimit (2 * q + honestSetupCalls runLimit C) D A j

/-- The steps of the hybrid on the slots of the bottom trees. `bottomSlotContract_of_reduction`
gives it from the reduction of a bottom slot. -/
def BottomSlotContract : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
      SlotStep prims K circuits settings runLimit (2 * q + honestSetupCalls runLimit C) D A j

/-- `HybridEnd` for the hybrids with the top slots first. -/
def FixedEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    fixedProb prims K circuits settings runLimit D A (gameSetups runLimit) ≤
      freshKeyError runLimit C q

omit [Fintype E] [DecidableEq E] in
/-- The reduction as code with its cost and its two laws gives the contract on the top slots. -/
theorem topSlotContract_of_reduction (cost : TopSlotCost prims K circuits settings runLimit)
    (real : TopLawReal prims K circuits settings runLimit)
    (fresh : TopLawFresh prims K circuits settings runLimit) :
    TopSlotContract prims K circuits settings runLimit := by
  intro D A q bounded j hj
  exact ⟨topReduction prims K circuits settings runLimit j D A.liftStreams,
    topDistinguisher prims K circuits settings runLimit j D A.liftStreams,
    cost D A q bounded j hj, real D A j hj, fresh D A j hj⟩

omit [Fintype E] [DecidableEq E] in
/-- `UsedHitHop` from the hybrid with the top slots first. -/
theorem usedHitHop_of_fixedHybrids (top : TopSlotContract prims K circuits settings runLimit)
    (bottom : BottomSlotContract prims K circuits settings runLimit)
    (finish : FixedEnd prims K circuits settings runLimit) :
    UsedHitHop prims K circuits settings runLimit (setupHybridError runLimit C) := by
  intro D A q bounded
  rw [← fixedStart prims K circuits settings runLimit D A]
  have steps : ∀ j < gameSetups runLimit,
      |fixedProb prims K circuits settings runLimit D A j -
          fixedProb prims K circuits settings runLimit D A (j + 1)| ≤
        prssSetupHashError C (2 * q + honestSetupCalls runLimit C) / 2 := by
    intro j hj
    have step : SlotStep prims K circuits settings runLimit (2 * q + honestSetupCalls runLimit C)
        D A j := by
      by_cases hjt : j < runLimit
      · exact top D A q bounded j hjt
      · exact bottom D A q bounded j (by omega) hj
    obtain ⟨Aj, Zj, budget, real, fresh⟩ := step
    rw [real, fresh, ← setupHashError_prss]
    exact setupHiddenFresh prims .prss D Aj (fun _ => ()) Zj _ budget
  have telescope := le_add_of_steps _ _ _ steps
  have last := finish D A q bounded
  unfold setupHybridError
  linarith

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
