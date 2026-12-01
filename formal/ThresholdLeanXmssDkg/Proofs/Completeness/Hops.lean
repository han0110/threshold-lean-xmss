module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check
public import ThresholdLeanXmssDkg.Proofs.Dealer
public import ThresholdLeanXmssDkg.Proofs.World.Prg
public import VCVio.EvalDist.MeasureTVDist.Event

/-!
# The hops of the honest run of the setup

`dkgCompleteness_of_hops` adds four hops on the honest run: the runs of the top tree
(`TopRunsHop`), the runs of bottom tree `b` (`BottomRunsHop`), the seed generation against
`dealerKeyGen` (`SeedGenHop`), and the search failure of the dealer (`DealerAbort`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section Hops

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The start cache -/

/-- The invariant of a start cache of a tree run.
The cache has no cell of the table, and no coin key and no expanded value of a coin key. -/
def StartInvariant (prims : Primitives hs C) (s : hs.QueryCache) : Prop :=
  NoMpc prims s ∧ CacheOK prims ∅ 0 s

/-! ## The intermediate runs -/

/-- The top tree and its leaves of a top output. -/
def topPair : Option TreeOutput → Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))
  | some (.top tree leaves) => some (tree, leaves)
  | _ => none

/-- The bottom tree of a bottom output. -/
def bottomOf : Option TreeOutput → Option Tsig.BottomTree
  | some (.bottom tree) => some tree
  | _ => none

/-- The top tree of the clear ceremony on the seeds and the parameter of the game.
It is `none` when an operator has no keys, because then every run of a tree stops at all
operators. -/
def dealtTop (hash : Hash C (OracleComp (unifSpec + hs))) (keys : C.Party → Option (Tsig.Keys C)) :
    OracleComp (WorldSpec hs) (Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))) :=
  if ∀ i, (keys i).isSome then
    free (topPair <$> referenceTree hash.toHash (Tsig.F hash.toHash (gameSeeds noCoalition keys))
      (gameParam noCoalition keys) emptyHeld .top)
  else pure none

/-- Bottom tree `b` of the clear ceremony on the seeds and the parameter of the game and on the
held top tree. -/
def dealtBottom (hash : Hash C (OracleComp (unifSpec + hs))) (keys : C.Party → Option (Tsig.Keys C))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) →
      OracleComp (WorldSpec hs) (Option Tsig.BottomTree)
  | some (top, leaves) => free (bottomOf <$> referenceTree hash.toHash
      (Tsig.F hash.toHash (gameSeeds noCoalition keys)) (gameParam noCoalition keys)
      ⟨leaves, top.root⟩ (.bottom b))
  | none => pure none

/-- The outputs of the operators in a state, with bottom tree `b`. -/
def setupOutputsOf {σ : Type} (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C σ) : SetupOutputs C :=
  fun i => ((s.operators i).keys,
    (s.topOutput i).bind fun opened => (s.operators i).top.map fun held => (opened, held.leaves),
    (s.operators i).bottom b)

/-- The state after the seed generation with the outputs `keys`, where each operator holds the
top tree `top` with its leaves. -/
def withTop {σ : Type} (state : σ) (keys : C.Party → Option (Tsig.Keys C))
    (top : Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))) : RealState C σ :=
  let start : RealState C σ := seedState noCoalition state keys true
  { start with
    operators := fun i => { start.operators i with top := top.map fun p => ⟨p.2, p.1.root⟩ }
    topOutput := fun _ => top.map Prod.fst }

variable (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The honest run with the top tree of the clear ceremony in place of the runs of the top tree.
Each operator holds that top tree, and then bottom tree `b` runs `runLimit` times. -/
def topDealtDkg [Field E] [Algebra Bit E] (K : Constants C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OracleComp (WorldSpec hs) (SetupOutputs C) := do
  let (state, keys) ← executePhase worldRoles noCoalition (honestNet (E := E)) setupRounds ()
    fun i => (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let top ← dealtTop hash keys
  let (_, s) ← (treeRuns worldRoles hash circuits settings noCoalition runLimit
    (treeProgram hash K circuits settings) honestNet noMonitor (.bottom b) runLimit).run
      (withTop state keys top)
  pure (setupOutputsOf b s)

/-- The honest seed generation with the top tree and bottom tree `b` of the clear ceremony in
place of the runs of the trees. -/
def referenceDkg (b : Fin (2 ^ LAYER_HEIGHT)) : OracleComp (WorldSpec hs) (SetupOutputs C) := do
  let (_, keys) ← executePhase worldRoles noCoalition (honestNet (E := E)) setupRounds ()
    fun i => (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  let top ← dealtTop hash keys
  let bottom ← dealtBottom hash keys b top
  pure fun i => (keys i, top, bottom)

end Hops

/-! ## The hops -/

section HopStatements

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The runs of the top tree give the top tree of the clear ceremony, except when an honest
check of the first run aborts. -/
def TopRunsHop : Prop :=
  0 < settings.batchSize → 0 < runLimit → ∀ (Th : HashInput → HashOutput) (aes : Aes),
    CircuitsCompute C circuits Th → ∀ b : Fin (2 ^ LAYER_HEIGHT),
      letI prims := Primitives.typed (C := C) Th aes
      letI : MeasurableSpace (SetupOutputs C) := ⊤
      measureTVDist
          (Prod.fst <$> prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b))
          (Prod.fst <$> prims.runWorld (topDealtDkg prims.hash circuits settings runLimit K b)) ≤
        treeAbortError (E := E) circuits settings .top

/-- The runs of bottom tree `b` give bottom tree `b` of the clear ceremony, except when an
honest check of the first run aborts.
A failed search fails in each run and in the clear ceremony. -/
def BottomRunsHop : Prop :=
  0 < settings.batchSize → 0 < runLimit → ∀ (Th : HashInput → HashOutput) (aes : Aes),
    CircuitsCompute C circuits Th → ∀ b : Fin (2 ^ LAYER_HEIGHT),
      letI prims := Primitives.typed (C := C) Th aes
      letI : MeasurableSpace (SetupOutputs C) := ⊤
      measureTVDist
          (Prod.fst <$> prims.runWorld (topDealtDkg prims.hash circuits settings runLimit K b))
          (Prod.fst <$> prims.runWorld (referenceDkg (E := E) prims.hash b)) ≤
        treeAbortError (E := E) circuits settings (.bottom b)

/-- The honest seed generation and the clear ceremonies give the outputs of `dealerKeyGen` and
of the dealer trees, except when two derived keys collide. -/
def SeedGenHop : Prop :=
  ∀ (Th : HashInput → HashOutput) (aes : Aes) (b : Fin (2 ^ LAYER_HEIGHT)),
    letI prims := Primitives.typed (C := C) Th aes
    letI : MeasurableSpace (SetupOutputs C) := ⊤
    measureTVDist (Prod.fst <$> prims.runWorld (referenceDkg (E := E) prims.hash b))
        (Prod.fst <$> prims.runWorld (World.dealerDkg prims.hash b)) ≤
      derivedKeyCollision C

/-- The dealer gives keys, a top tree and bottom tree `b` to each operator, except when the
randomizer search of bottom tree `b` fails. -/
def DealerAbort : Prop :=
  ∀ (Th : HashInput → HashOutput) (aes : Aes) (b : Fin (2 ^ LAYER_HEIGHT)),
    letI prims := Primitives.typed (C := C) Th aes
    (Pr{let r ← prims.runWorld (World.dealerDkg prims.hash b)}[∃ i,
        (r.1 i).1 = none ∨ (r.1 i).2.1 = none ∨ (r.1 i).2.2 = none]).toReal ≤ searchFailure

end HopStatements

/-! ## Dealt keys -/

section Dealt

variable {C : Committee}

/-- On the keys of the dealer, the seeds of the game are the dealt seeds. -/
theorem gameSeeds_dealer (dealer : Tsig.Dealer C) :
    gameSeeds noCoalition (fun i => some (dealer.keys i)) = dealer.seeds := by
  funext T
  unfold gameSeeds
  split
  · rename_i i hi
    have h := List.find?_some hi
    simp only [decide_eq_true_eq] at h
    simp [Tsig.Dealer.keys, h.1]
  · rename_i hnone
    obtain ⟨j, hj⟩ := exists_holder T
    rw [List.find?_eq_none] at hnone
    exact absurd (hnone j (by simp [Committee.parties])) (by simp [hj, noCoalition])

/-- On the keys of the dealer, the parameter of the game is the dealt parameter. -/
theorem gameParam_dealer (dealer : Tsig.Dealer C) :
    gameParam noCoalition (fun i => some (dealer.keys i)) = dealer.publicParam := by
  unfold gameParam
  split
  · simp [Tsig.Dealer.keys]
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    have j : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
    exact absurd (hnone j (by simp [Committee.parties])) (by simp [noCoalition])

end Dealt

/-! ## The assembly -/

section Assembly

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq E] in
/-- The completeness bounds from the four hops, in the typed world.
The distance adds the three hops, and the abort is the distance and the abort of the dealer. -/
theorem dkgCompleteness_of_hops (topRuns : TopRunsHop K circuits settings runLimit)
    (bottomRuns : BottomRunsHop K circuits settings runLimit)
    (seedGenHop : SeedGenHop (C := C) (E := E)) (dealer : DealerAbort (C := C))
    (batch : 0 < settings.batchSize) (runs : 0 < runLimit) (Th : HashInput → HashOutput)
    (aes : Aes) (compute : CircuitsCompute C circuits Th) (b : Fin (2 ^ LAYER_HEIGHT)) :
    letI prims := Primitives.typed (C := C) Th aes
    (Pr{let r ← prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b)}[∃ i,
        (r.1 i).1 = none ∨ (r.1 i).2.1 = none ∨ (r.1 i).2.2 = none]).toReal ≤
        dkgAbortError (E := E) circuits settings C b ∧
      letI : MeasurableSpace (SetupOutputs C) := ⊤
      measureTVDist
          (Prod.fst <$> prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b))
          (Prod.fst <$> prims.runWorld (World.dealerDkg prims.hash b)) ≤
        dkgCompletenessError (E := E) circuits settings C b := by
  let prims := Primitives.typed (C := C) Th aes
  let : MeasurableSpace (SetupOutputs C) := ⊤
  set honest :=
    Prod.fst <$> prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b)
  set topDealt :=
    Prod.fst <$> prims.runWorld (topDealtDkg prims.hash circuits settings runLimit K b)
  set reference := Prod.fst <$> prims.runWorld (referenceDkg (E := E) prims.hash b)
  set dealt := Prod.fst <$> prims.runWorld (World.dealerDkg prims.hash b)
  have distance :
      measureTVDist honest dealt ≤ dkgCompletenessError (E := E) circuits settings C b := by
    have h₁ := topRuns batch runs Th aes compute b
    have h₂ := bottomRuns batch runs Th aes compute b
    have h₃ := seedGenHop Th aes b
    have t₁ := measureTVDist_triangle honest topDealt dealt
    have t₂ := measureTVDist_triangle topDealt reference dealt
    unfold dkgCompletenessError
    linarith
  refine ⟨?_, distance⟩
  set event : SetupOutputs C → Prop := fun r =>
    ∃ i, (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none
  have transfer := abs_prEvent_toReal_sub_le_measureTVDist honest dealt event measurable_from_top
  set honestRun := prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b)
  have honestEvent : Pr{let r ← honestRun}[event r.1] = Pr{let r ← honest}[event r] := by
    simp only [honest, honestRun, prEvent_map]
  have dealtEvent : Pr{let r ← prims.runWorld (World.dealerDkg prims.hash b)}[event r.1] =
      Pr{let r ← dealt}[event r] := by
    simp only [dealt, prEvent_map]
  have abort := dealer Th aes b
  change (Pr{let r ← honestRun}[event r.1]).toReal ≤ _
  change (Pr{let r ← prims.runWorld (World.dealerDkg prims.hash b)}[event r.1]).toReal ≤ _ at abort
  rw [honestEvent]
  rw [dealtEvent] at abort
  have := (abs_le.mp transfer).2
  unfold dkgAbortError
  unfold dkgCompletenessError at distance
  linarith

end Assembly

end ThresholdLeanXmssSecurity.DkgCompletenessProof
