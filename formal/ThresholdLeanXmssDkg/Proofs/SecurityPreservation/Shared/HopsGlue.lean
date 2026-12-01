module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Hops

/-!
# The hops with the shared bad event and the win bound of `dkgSecurityPreservation`

Each hop is a named `Prop`, at the hash budget or at the budget of the claim for `SharedStepLifted`.
`dkgSecurityPreservation_of_shared` gives the win bound in the world of `prims` from the hops and
from the gap between `sharedError` and `dkgError`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Fintype E]
  [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The distinguisher of the seed generation claim with the shared event. It runs the rest with real
runs and the answers of the dealer on the private table, and gives "win and no flag". -/
def tableRestShared (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Distinguisher hs C (tableNet prims A.net).State (Tsig.Keys C) := fun r =>
  (fun x => x.1 && !x.2) <$>
    (sharedRestOf prims K circuits settings runLimit (tableWorld prims D) id false D A r.1.1
      r.2).run' (r.1.2, ∅)

/-! ## The hops at the ends of the chain -/

/-- The stream-key event of `dkgTsigGame` is at most as likely as the one of `dkgTreeGame`. The two
games differ in the monitor and in the component of the result. -/
def MonitorErase : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    usedHitProb prims D (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
      usedHitProb prims D
        (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)

/-- The error of the flag of `dkgTreeGame` in `streamWorld`. It is `dkgCorrectnessError` with no
`setupHybridError`. -/
def flagError (C : Committee) (q : ℕ) : ℝ :=
  seedGenHashError C q + echoError runLimit C q + reuseError runLimit C q +
    copyError settings runLimit C q + splitError settings runLimit C q +
    runLimit * (runError (E := E) circuits settings runLimit C q .top +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), runError (E := E) circuits settings runLimit C q (.bottom b))

/-- The forger. `dealtGame` with each run emulated wins at most as often as the forger of world `w`
wins the signing game with the dealer. -/
def TableHop (w : ForgerWorld hs C) (Th : HashInput → HashOutput) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    streamAccepts prims D (dealtGame prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D
        A.liftStreams) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
        (reductionIn w D K circuits settings runLimit A)).toReal

/-- With no run the adversary never wins. -/
def ZeroRuns : Prop :=
  runLimit = 0 → ∀ (D : C.Coalition) (A : Adversary hs C E),
    prims.accepts (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) = 0

/-! ## The trees -/

section Runs

variable {prims K circuits settings runLimit}

/-- The trees. -/
def allTrees : List Tree := .top :: (List.finRange (2 ^ LAYER_HEIGHT)).map .bottom

/-- Each run of the trees of `trees` is emulated. -/
def raised (runLimit : ℕ) (trees : List Tree) : Tree → ℕ := fun t =>
  if t ∈ trees then runLimit else 0

theorem allTrees_nodup : (allTrees).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp [List.mem_map], ?_⟩
  exact (List.nodup_finRange _).map fun a b h => by cases h; rfl

theorem raised_allTrees (runLimit : ℕ) : raised runLimit allTrees = fun _ => runLimit := by
  funext t
  cases t with
  | top => simp [raised, allTrees]
  | bottom b => simp [raised, allTrees]

private theorem sum_cons_finRange {n : ℕ} (head : Tree) (g : Fin n → Tree) (f : Tree → ℝ) :
    ((head :: (List.finRange n).map g).map f).sum = f head + ∑ i, f (g i) := by
  simp [List.map_map, Fin.sum_univ_def, Function.comp_def]

theorem allTrees_sum (f : Tree → ℝ) :
    (allTrees.map f).sum = f .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), f (.bottom b) := by
  unfold allTrees
  exact sum_cons_finRange .top .bottom f

end Runs

omit [Field E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem flagError_add_setupHybridError (q : ℕ) :
    flagError (E := E) circuits settings runLimit C q + setupHybridError runLimit C q =
      dkgCorrectnessError (E := E) circuits settings runLimit C q := by
  unfold flagError setupHybridError dkgCorrectnessError
  ring

/-! ## The run limit 0 -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- No operator holds a top tree after the vote of the seed generation. -/
theorem topHolder_seedState {σ : Type} (D : C.Coalition) (state : σ)
    (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    topHolder D (seedState D state keys ok) = none := by
  unfold topHolder
  rw [List.find?_eq_none.mpr (by simp [seedState])]

/-- A game that ends with `false` never accepts. -/
theorem accepts_bind_false {α : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α) :
    prims.accepts (X >>= fun _ => (pure false : OracleComp (WorldSpec (RoSpec hs C)) Bool)) =
      0 := by
  rw [show (X >>= fun _ => (pure false : OracleComp (WorldSpec (RoSpec hs C)) Bool)) =
      (fun _ => false) <$> X by rw [map_eq_bind_pure_comp]; rfl, accepts_map]
  simp

omit [Fintype E] [DecidableEq E] in
/-- With no run the adversary never wins. -/
theorem zeroRuns : ZeroRuns prims K circuits settings runLimit := by
  intro h0 D A
  subst h0
  have hgame : dkgTsigGame prims.hash circuits settings D 0 K A.liftStreams =
      ((worldRoles (hs := RoSpec hs C)).adversary A.liftStreams.net.start >>= fun state =>
        executePhase worldRoles D A.liftStreams.net setupRounds state (fun i =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) >>= fun r =>
        voteRound worldRoles D A.liftStreams.net r.1 fun i =>
          (r.2 i).map fun k => prims.hash.voteSeed k.publicParam) >>= fun _ =>
        (pure false : OracleComp (WorldSpec (RoSpec hs C)) Bool) := by
    simp [dkgTsigGame, dkgTsigRun, gameRun, treeRuns, signingPhase, topHolder_seedState, map_bind]
  rw [hgame]
  exact accepts_bind_false prims _

/-! ## The hops -/

/-- The records and the log change no result. `dkgTsigGame` in `streamWorld` wins as often as the
real game with the shared event. -/
def SharedStart : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    streamAccepts prims D (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) =
      realProb prims K circuits settings runLimit true D A.liftStreams fun r => r.1 = true

/-- The bound of the shared event in the real game. The flag is the seeds, a bad check of a run in
its records, a reused hidden key, or a global event. Each of them has its term in `flagError`, and a
bad check has one term for each batch of each run. -/
def SharedBadBound (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → 0 < runLimit → CircuitsCompute C circuits Th →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
      DkgTsigHashBounded circuits settings runLimit A q →
      realProb prims K circuits settings runLimit true D A.liftStreams (fun r => r.2 = true) ≤
        flagError (E := E) circuits settings runLimit C q

/-- With `H` fixed to each good `h`, each lanes call on an input of the MPC gives the value of `Th`.
It is the second part of `CircuitsAgree`. -/
def LanesAgree (Th : HashInput → HashOutput) : Prop :=
  ∀ h, Good prims h → ∀ x, MpcInput (EthLib.Cryptography.Hash.Keccak.lanesBytes x) →
    (tsigAt prims h).lanes x = (fixedHash C Th).lanes x

/-- The answers of the dealer with the shared event. With no flag each kept output is the output of
the dealer, because a wrong output of a run needs a bad check in its records. So the hop needs a
positive batch size and circuits that compute `Th`. -/
def SharedRefDealer (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (D : C.Coalition) (A : Adversary hs C E),
      realProb prims K circuits settings runLimit true D A.liftStreams Clean ≤
        realProb prims K circuits settings runLimit false D A.liftStreams Clean

/-- The budget of the table adversary with the distinguisher `tableRestShared`. -/
def SharedSeedBound : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    IsQueryBounded prims (tableNet prims A.liftStreams.net)
      (tableRestShared prims K circuits settings runLimit D A.liftStreams) setupRounds q

/-- The real end of the seed generation claim, with the shared event. -/
def SharedSeedReal : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    prims.accepts (distinguish (realExecution D (tableNet prims A.liftStreams.net) setupRounds
        (fun i (_ : Unit) =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
        (fun _ => ()))
        (tableRestShared prims K circuits settings runLimit D A.liftStreams)) =
      realProb prims K circuits settings runLimit false D A.liftStreams Clean

/-- The ideal end of the seed generation claim, with the shared event. -/
def SharedSeedIdeal : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    prims.accepts (distinguish (idealExecution (fun oa => oa) D FseedGen
        (seedGenSimulator prims D (tableNet prims A.liftStreams.net)) (fun _ => ()))
        (tableRestShared prims K circuits settings runLimit D A.liftStreams)) =
      dealtProb prims K circuits settings runLimit Mode.real D A.liftStreams fun r => Clean r.1.1

/-- No run after a failed search of the dealer, with the shared event. -/
def SharedSearch : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    dealtProb prims K circuits settings runLimit Mode.real D A.liftStreams (fun r => Clean r.1.1) ≤
      dealtProb prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
          (fun r => Clean r.1.1) +
        2 ^ LAYER_HEIGHT * searchFailure

/-- The bound of a first hit, one time, in the game with no emulated run. -/
def SharedHit (hit : ℕ → ℝ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    dealtProb prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
        (HitOf prims D) ≤
      hit q

/-- The records and the log change no result in the last game. -/
def SharedEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E),
    dealtProb prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams
        (fun r => r.1.1.1 = true) =
      streamAccepts prims D
        (dealtGame prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams)

/-! ## The sum over the runs, for each function of the level -/

section Levels

variable {runLimit}

theorem level_tree (f : (Tree → ℕ) → ℝ) (ε : Tree → ℝ)
    (step : ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
      f level ≤ f (Function.update level tree (level tree + 1)) + ε tree)
    (level : Tree → ℕ) (tree : Tree) : ∀ n : ℕ, level tree + n ≤ runLimit →
      f level ≤ f (Function.update level tree (level tree + n)) + n * ε tree
  | 0, _ => by simp
  | n + 1, h => by
    have ih := level_tree f ε step level tree n (by omega)
    have hs := step (Function.update level tree (level tree + n)) tree
      (by rw [Function.update_self]; omega)
    rw [Function.update_idem, Function.update_self] at hs
    have e : level tree + n + 1 = level tree + (n + 1) := by omega
    rw [e] at hs
    push_cast
    linarith

theorem level_trees (f : (Tree → ℕ) → ℝ) (ε : Tree → ℝ)
    (step : ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
      f level ≤ f (Function.update level tree (level tree + 1)) + ε tree) :
    ∀ trees : List Tree, trees.Nodup →
      f (fun _ => 0) ≤ f (raised runLimit trees) + (trees.map fun t => runLimit * ε t).sum
  | [], _ => by
    have e : raised runLimit ([] : List Tree) = fun _ => 0 := by funext t; simp [raised]
    rw [e]
    simp
  | t :: trees, h => by
    have ih := level_trees f ε step trees (List.nodup_cons.mp h).2
    have hnot : t ∉ trees := (List.nodup_cons.mp h).1
    have ht : raised runLimit trees t = 0 := by simp [raised, hnot]
    have hs := level_tree f ε step (raised runLimit trees) t runLimit (by omega)
    have e : Function.update (raised runLimit trees) t (raised runLimit trees t + runLimit) =
        raised runLimit (t :: trees) := by
      funext x
      by_cases hx : x = t
      · subst hx; simp [raised, hnot]
      · simp [raised, hx]
    rw [e] at hs
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The last level from the first, with the error of each run of each tree. -/
theorem level_all (f : (Tree → ℕ) → ℝ) (ε : Tree → ℝ)
    (step : ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
      f level ≤ f (Function.update level tree (level tree + 1)) + ε tree) :
    f (fun _ => 0) ≤
      f (fun _ => runLimit) +
        runLimit * (ε .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), ε (.bottom b)) := by
  have h := level_trees f ε step allTrees allTrees_nodup
  rw [raised_allTrees, allTrees_sum (fun t => (runLimit : ℝ) * ε t)] at h
  rw [mul_add, Finset.mul_sum]
  exact h

end Levels

/-! ## Covers of events -/

/-- An event that two events cover is at most as likely as their sum. -/
theorem prReal_cover {α : Type} (mx : ProbComp α) (p q r : α → Prop) (h : ∀ a, p a → q a ∨ r a) :
    (Pr{let a ← mx}[p a]).toReal ≤ (Pr{let a ← mx}[q a]).toReal + (Pr{let a ← mx}[r a]).toReal :=
  (prReal_mono mx p (fun a => q a ∨ r a) fun a _ => h a).trans (prReal_or_le mx q r)

omit [Fintype E] [DecidableEq E] in
theorem realProb_cover (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p q r : Bool × Bool → Prop) (h : ∀ a, p a → q a ∨ r a) :
    realProb prims K circuits settings runLimit own D A p ≤
      realProb prims K circuits settings runLimit own D A q +
        realProb prims K circuits settings runLimit own D A r :=
  prReal_cover ((sharedReal prims K circuits settings runLimit own D A).run ((∅, ∅), []))
    (fun x : (Bool × Bool) × LogState hs C => p x.1) (fun x => q x.1) (fun x => r x.1)
    fun a => h a.1

omit [Fintype E] [DecidableEq E] in
theorem dealtProb_cover (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p q r : DealtOut C × LogState hs C → Prop) (h : ∀ a, p a → q a ∨ r a) :
    dealtProb prims K circuits settings runLimit m D A p ≤
      dealtProb prims K circuits settings runLimit m D A q +
        dealtProb prims K circuits settings runLimit m D A r :=
  prReal_cover _ p q r h

omit [Fintype E] [DecidableEq E] in
theorem dealtProb_mono (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p q : DealtOut C × LogState hs C → Prop) (h : ∀ a, p a → q a) :
    dealtProb prims K circuits settings runLimit m D A p ≤
      dealtProb prims K circuits settings runLimit m D A q :=
  prReal_mono _ p q fun a _ => h a

/-! ## The glue -/

/-- The error of the hops with the shared event. It has `dkgCorrectnessError` one time, so one check
term for each run, the bound `hit q` of a first hit one time, and the slack of each step. -/
def sharedError (hit : ℕ → ℝ) (slack : Tree → ℕ → ℝ) (C : Committee)
    (q : ℕ) : ℝ :=
  dkgCorrectnessError (E := E) circuits settings runLimit C q + seedGenHashError C q +
    2 ^ LAYER_HEIGHT * searchFailure + hit q +
    runLimit * (slack .top q + ∑ b : Fin (2 ^ LAYER_HEIGHT), slack (.bottom b) q)

/-- The win bound of `SecurityPreservation` in the world of `prims` with the error `error`, for the
forger of world `w`, the budget `Bounded` and the circuits that compute `Th`. -/
def WinBoundWith (Bounded : Adversary hs C E → ℕ → Prop) (w : ForgerWorld hs C)
    (Th : HashInput → HashOutput) (error : ℕ → ℝ) : Prop :=
  CircuitsCompute C circuits Th → 0 < settings.batchSize →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), Bounded A q →
      prims.accepts (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
            (reductionIn w D K circuits settings runLimit A)).toReal +
          error q +
          worldStreamAdvantage prims D
            (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The world adversary of an adversary with hash budget `q` has hash budget `q`. -/
theorem dkgTsigHashBounded_liftStreams {A : Adversary hs C E} {q : ℕ}
    (bounded : DkgTsigHashBounded circuits settings runLimit A q) :
    DkgTsigHashBounded circuits settings runLimit A.liftStreams q :=
  (dkgTsigHashBounded_liftStreams_iff circuits settings runLimit A q).2
    ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).1 bounded)

/-- The hop `SharedStepFor` at the world adversary `A.liftStreams` of each adversary `A` of budget
`Bounded`. The telescope of the win bound uses the hop only in this form. -/
def SharedStepLifted (Bounded : Adversary hs C E → ℕ → Prop) (Th : HashInput → HashOutput)
    (slack : Tree → ℕ → ℝ) : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), Bounded A q →
      ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
        dealtProb prims K circuits settings runLimit ⟨true, level⟩ D A.liftStreams
            (CleanNoHit prims D) ≤
          dealtProb prims K circuits settings runLimit
            ⟨true, Function.update level tree (level tree + 1)⟩ D A.liftStreams
              (CleanNoHit prims D) + slack tree q

omit [Fintype E] [DecidableEq E] in
/-- The hop at the hash budget gives the lifted hop at the hash budget. -/
theorem SharedStepHash.sharedStepLifted {Th : HashInput → HashOutput} {slack : Tree → ℕ → ℝ}
    (step : SharedStepHash prims K circuits settings runLimit Th slack) :
    SharedStepLifted prims K circuits settings runLimit
      (DkgTsigHashBounded circuits settings runLimit) Th slack :=
  fun batch compute D A q bounded => step batch compute D A.liftStreams q
    (dkgTsigHashBounded_liftStreams circuits settings runLimit bounded)

omit [Fintype E] [DecidableEq E] in
/-- The hop at the joint budget gives the lifted hop at the joint budget. -/
theorem SharedStep.sharedStepLifted {Th : HashInput → HashOutput} {slack : Tree → ℕ → ℝ}
    (step : SharedStep prims K circuits settings runLimit Th slack) :
    SharedStepLifted prims K circuits settings runLimit (JointBounded circuits settings runLimit)
      Th slack :=
  fun batch compute D A q bounded => step batch compute D A.liftStreams q
    ((jointBounded_liftStreams_iff circuits settings runLimit A q).2 bounded)

/-- The bound of `WinBoundWith` with the error `sharedError`, for a positive run limit. -/
theorem secondConjunct_of_shared (w : ForgerWorld hs C)
    (Th : HashInput → HashOutput) (hit : ℕ → ℝ) (slack : Tree → ℕ → ℝ)
    (monitor : MonitorErase prims K circuits settings runLimit)
    (usedHit : UsedHitHop prims K circuits settings runLimit (setupHybridError runLimit C))
    (start : SharedStart prims K circuits settings runLimit)
    (bad : SharedBadBound prims K circuits settings runLimit Th)
    (ref : SharedRefDealer prims K circuits settings runLimit Th)
    (seedBound : SharedSeedBound prims K circuits settings runLimit)
    (seedReal : SharedSeedReal prims K circuits settings runLimit)
    (seedIdeal : SharedSeedIdeal prims K circuits settings runLimit)
    (search : SharedSearch prims K circuits settings runLimit)
    (hits : SharedHit prims K circuits settings runLimit hit)
    (finish : SharedEnd prims K circuits settings runLimit)
    (table : TableHop prims K circuits settings runLimit w Th)
    (batch : 0 < settings.batchSize) (runs : 0 < runLimit) (compute : CircuitsCompute C circuits Th)
    (lanes : LanesAgree prims Th) (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q)
    (step : ∀ (level : Tree → ℕ) (tree : Tree), level tree < runLimit →
      dealtProb prims K circuits settings runLimit ⟨true, level⟩ D A.liftStreams
          (CleanNoHit prims D) ≤
        dealtProb prims K circuits settings runLimit
          ⟨true, Function.update level tree (level tree + 1)⟩ D A.liftStreams
            (CleanNoHit prims D) + slack tree q) :
    prims.accepts (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn w D K circuits settings runLimit A)).toReal +
        sharedError (E := E) circuits settings runLimit hit slack C q +
        worldStreamAdvantage prims D
          (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) := by
  have h₀ : prims.accepts (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
      streamAccepts prims D (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) +
        probBad_streamKey prims D
          (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) +
        worldStreamAdvantage prims D
          (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) :=
    streamHop prims D (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams)
  have h₁ : probBad_streamKey prims D
        (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) ≤
      setupHybridError runLimit C q :=
    ((probBad_streamKey_le_usedHit prims D
      (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams)).trans
      (monitor D A)).trans (usedHit D A q bounded)
  have h₂ := start D A
  have h₃ := realProb_cover prims K circuits settings runLimit true D A.liftStreams
    (fun r => r.1 = true) Clean (fun r => r.2 = true) fun r hr => by
      by_cases hb : r.2 = true
      · exact Or.inr hb
      · exact Or.inl ⟨hr, by simpa using hb⟩
  have h₄ := bad batch runs compute D A q bounded
  have h₅ := ref batch compute lanes D A
  have hseed := (seedGenSecurity (C := C) (E := E) prims) D (tableNet prims A.liftStreams.net)
    (fun _ => ()) (tableRestShared prims K circuits settings runLimit D A.liftStreams) q trivial
    (seedBound D A q bounded)
  have h₆ : realProb prims K circuits settings runLimit false D A.liftStreams Clean -
      dealtProb prims K circuits settings runLimit Mode.real D A.liftStreams
        (fun r => Clean r.1.1) ≤ seedGenHashError C q := by
    rw [← seedReal D A, ← seedIdeal D A]
    exact (abs_le.mp hseed.2).2
  have h₇ := search D A
  have h₈ := dealtProb_cover prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams
    (fun r => Clean r.1.1) (CleanNoHit prims D) (HitOf prims D) fun r hr => by
      by_cases hh : HitOf prims D r
      · exact Or.inr hh
      · exact Or.inl ⟨hr, hh⟩
  have h₉ := hits D A q bounded
  have h₁₀ := level_all (runLimit := runLimit)
    (fun level => dealtProb prims K circuits settings runLimit ⟨true, level⟩ D A.liftStreams
      (CleanNoHit prims D))
    (fun tree => slack tree q) step
  have h₁₁ := dealtProb_mono prims K circuits settings runLimit ⟨true, fun _ => runLimit⟩ D
    A.liftStreams (CleanNoHit prims D) (fun r => r.1.1.1 = true) fun r hr => hr.1.1
  have h₁₂ := finish D A
  have h₁₃ := table D A
  have hsum := flagError_add_setupHybridError (E := E) circuits settings runLimit (C := C) q
  unfold sharedError
  linarith

omit [Field E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The error of `SecurityPreservation` is not negative. -/
theorem dkgError_nonneg (C : Committee)
    (q : ℕ) : 0 ≤ dkgError (E := E) circuits settings runLimit C q := by
  have hsearch : 0 ≤ searchFailure := by
    unfold searchFailure
    positivity
  have hrun : ∀ tree, 0 ≤ runError (E := E) circuits settings runLimit C q tree := fun tree =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (checkErrorMax_nonneg circuits settings runLimit q))
      (by unfold freshError; positivity)
  have hsum : 0 ≤ ∑ b : Fin (2 ^ LAYER_HEIGHT), runError (E := E) circuits settings runLimit C q
      (.bottom b) :=
    Finset.sum_nonneg fun b _ => hrun _
  have htop := hrun .top
  have hsplit : 0 ≤ splitError settings runLimit C q := splitRisk_nonneg _ _
  have hcorrect : 0 ≤ dkgCorrectnessError (E := E) circuits settings runLimit C q := by
    unfold dkgCorrectnessError seedGenHashError prssSetupHashError freshKeyError prssRandHashError
      echoError reuseError copyError
    positivity
  unfold dkgError privacyHitError privacyStepError seedGenHashError copyError
  positivity

/-- The win bound in the world of `prims` for the budget `Bounded` from the hops with the shared
event and from the inequality between the error of these hops and the approved error `dkgError`. -/
theorem dkgSecurityPreservation_of_shared (Bounded : Adversary hs C E → ℕ → Prop)
    (hashBounded : ∀ A q, Bounded A q → DkgTsigHashBounded circuits settings runLimit A q)
    (w : ForgerWorld hs C) (Th : HashInput → HashOutput) (hit : ℕ → ℝ) (slack : Tree → ℕ → ℝ)
    (monitor : MonitorErase prims K circuits settings runLimit)
    (usedHit : UsedHitHop prims K circuits settings runLimit (setupHybridError runLimit C))
    (start : SharedStart prims K circuits settings runLimit)
    (bad : SharedBadBound prims K circuits settings runLimit Th)
    (ref : SharedRefDealer prims K circuits settings runLimit Th)
    (seedBound : SharedSeedBound prims K circuits settings runLimit)
    (seedReal : SharedSeedReal prims K circuits settings runLimit)
    (seedIdeal : SharedSeedIdeal prims K circuits settings runLimit)
    (search : SharedSearch prims K circuits settings runLimit)
    (hits : SharedHit prims K circuits settings runLimit hit)
    (step : SharedStepLifted prims K circuits settings runLimit Bounded Th slack)
    (finish : SharedEnd prims K circuits settings runLimit)
    (table : TableHop prims K circuits settings runLimit w Th)
    (gap : 0 < runLimit → ∀ q : ℕ, sharedError (E := E) circuits settings runLimit hit slack C q ≤
      dkgError (E := E) circuits settings runLimit C q) (lanes : LanesAgree prims Th) :
    WinBoundWith prims K circuits settings runLimit Bounded w Th
      (dkgError (E := E) circuits settings runLimit C) := by
  intro compute batch D A q bounded
  rcases Nat.eq_zero_or_pos runLimit with h0 | runs
  · rw [zeroRuns prims K circuits settings runLimit h0 D A]
    have herr := dkgError_nonneg (E := E) circuits settings runLimit C q
    have hacc : 0 ≤ (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
        (reductionIn w D K circuits settings runLimit A)).toReal := ENNReal.toReal_nonneg
    have hadv : 0 ≤ worldStreamAdvantage prims D
        (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) :=
      ENNReal.toReal_nonneg
    linarith
  · have h := secondConjunct_of_shared prims K circuits settings runLimit w Th hit slack monitor
      usedHit start bad ref seedBound seedReal seedIdeal search hits finish table batch runs
      compute lanes D A q (hashBounded A q bounded) (step batch compute D A q bounded)
    have hg := gap runs q
    linarith

end ThresholdLeanXmssSecurity.DkgSecurityProof
