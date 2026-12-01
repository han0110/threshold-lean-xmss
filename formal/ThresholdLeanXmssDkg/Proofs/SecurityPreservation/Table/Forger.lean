module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Steps
public import ThresholdLeanXmssDkg.Proofs.World.HiddenStreams

/-!
# The forger on its tables and in the typed world

`couple_body` couples the body of `reductionIn (typedWorld aes)` with `bodyW` part by part.
The honest programs with `hiddenHash` are the programs with `prgHash` after `hiddenRoute`, and the
adversary makes no stream query, so both roles couple on each query after the route
(`couple_routedAdversary`, `couple_routedHonest`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## The route of the hidden streams -/

section Route

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  (real : Hash C (OracleComp (unifSpec + hs))) (D : C.Coalition)

/-- A stream under a hidden key goes to the stream oracle, and each other stream is the stream of
`real`. -/
def hiddenRoute :
    QueryImpl (unifSpec + StreamWorld hs C) (OracleComp (unifSpec + StreamWorld hs C)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + StreamWorld hs C) (.inl n)
  | .inr (.inl x) => query (spec := unifSpec + StreamWorld hs C) (.inr (.inl x))
  | .inr (.inr x) => if Hidden D x.1.1 then
        query (spec := unifSpec + StreamWorld hs C) (.inr (.inr x))
      else liftStreams (real.stream x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)

/-- Each call with no stream query, and `0` for a stream query. -/
def quietStreams :
    QueryImpl (unifSpec + StreamWorld hs C) (OracleComp (unifSpec + StreamWorld hs C)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + StreamWorld hs C) (.inl n)
  | .inr (.inl x) => query (spec := unifSpec + StreamWorld hs C) (.inr (.inl x))
  | .inr (.inr _) => pure (0 : Bit)

theorem simulateQ_hiddenRoute_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (hiddenRoute real D) (liftStreams oa) = liftStreams oa := by
  unfold liftStreams
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | x <;> simp [hiddenRoute]

omit real D in
theorem simulateQ_quietStreams_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (quietStreams (hs := hs) (C := C)) (liftStreams oa) = liftStreams oa := by
  unfold liftStreams
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | x <;> simp [quietStreams]

theorem simulateQ_hiddenRoute_liftComp {β : Type} (oa : ProbComp β) :
    simulateQ (hiddenRoute real D) (liftComp oa (unifSpec + StreamWorld hs C)) =
      liftComp oa (unifSpec + StreamWorld hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

theorem map_prgHash_hiddenRoute :
    (prgHash real).map (simulateQ (hiddenRoute real D)) = hiddenHash real D := by
  simp only [Hash.map, prgHash, hiddenHash, ThresholdLeanXmss.Reduction.MapMonad.mapHash,
    simulateQ_hiddenRoute_liftStreams]
  congr
  funext name key ρ idx position
  simp [prgQuery, hiddenRoute]

variable {m : Type → Type}

/-- The roles after the route, with no stream query of the adversary. -/
def routedRoles (Ro : Roles (StreamWorld hs C) m) : Roles (StreamWorld hs C) m :=
  ⟨fun oa => Ro.adversary (simulateQ quietStreams (simulateQ (hiddenRoute real D) oa)),
    fun oa => Ro.honest (simulateQ (hiddenRoute real D) oa)⟩

theorem routedRoles_adversary_liftStreams (Ro : Roles (StreamWorld hs C) m) {β : Type}
    (oa : OracleComp (unifSpec + hs) β) :
    (routedRoles real D Ro).adversary (liftStreams oa) = Ro.adversary (liftStreams oa) := by
  simp only [routedRoles, simulateQ_hiddenRoute_liftStreams, simulateQ_quietStreams_liftStreams]

theorem routedRoles_honest_liftComp (Ro : Roles (StreamWorld hs C) m) {β : Type} (oa : ProbComp β) :
    (routedRoles real D Ro).honest (liftComp oa _) = Ro.honest (liftComp oa _) := by
  simp only [routedRoles, simulateQ_hiddenRoute_liftComp]

section RoutedExecutor

variable {κ : Type} {G : OracleSpec κ} {α : Type} (Ro : Roles (StreamWorld hs C) m)
  (A : Adversary hs C E)

/-- The adversary that makes no stream query. -/
def quietRoles : Roles (StreamWorld hs C) m :=
  ⟨fun oa => Ro.adversary (simulateQ quietStreams oa), Ro.honest⟩

theorem quietRoles_adversary {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (quietRoles Ro).adversary (liftStreams oa) = Ro.adversary (liftStreams oa) := by
  simp only [quietRoles, simulateQ_quietStreams_liftStreams]

variable [Monad m]

theorem stepRound_mapImpl_hiddenRoute (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    stepRound Ro D (A.liftStreams.net.mapImpl (hiddenRoute real D)) state steps =
      stepRound Ro D A.liftStreams.net state steps := by
  unfold stepRound
  simp only [NetAdversary.mapImpl, Adversary.liftStreams, simulateQ_hiddenRoute_liftStreams]

theorem voteRound_mapImpl_hiddenRoute (state : A.liftStreams.net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed)) :
    voteRound Ro D (A.liftStreams.net.mapImpl (hiddenRoute real D)) state vote =
      voteRound Ro D A.liftStreams.net state vote := by
  unfold voteRound
  simp only [NetAdversary.mapImpl, Adversary.liftStreams, simulateQ_hiddenRoute_liftStreams]

theorem executeRounds_mapImpl_hiddenRoute (fuel : ℕ) (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    executeRounds Ro D (A.liftStreams.net.mapImpl (hiddenRoute real D)) fuel state steps =
      executeRounds Ro D A.liftStreams.net fuel state steps := by
  induction fuel generalizing state steps with
  | zero => rfl
  | succ fuel ih =>
    simp only [executeRounds, stepRound_mapImpl_hiddenRoute real D Ro A]
    split_ifs
    · rfl
    · exact bind_congr fun r => ih _ _

variable [LawfulMonad m]
  (hmap : ∀ {β γ : Type} (g : β → γ) (oa : OracleComp (unifSpec + StreamWorld hs C) β),
    Ro.honest (g <$> oa) = g <$> Ro.honest oa)

include hmap

omit [LawfulMonad m] in
theorem quietRoles_hmap {β γ : Type} (g : β → γ) (oa : OracleComp (unifSpec + StreamWorld hs C) β) :
    (quietRoles Ro).honest (g <$> oa) = g <$> (quietRoles Ro).honest oa := hmap g oa

theorem startSteps_routed (program : C.Party → PartyM (StreamWorld hs C) C E G α) :
    startSteps Ro D (fun i => mapParty (hiddenRoute real D) (program i)) =
      (fun v => Step.mapImpl (hiddenRoute real D) ∘ v) <$>
        startSteps (routedRoles real D Ro) D program :=
  startSteps_mapImpl_roles (hiddenRoute real D) (fun _ => rfl) hmap D program

theorem stepRound_routed (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    stepRound Ro D A.liftStreams.net state (Step.mapImpl (hiddenRoute real D) ∘ steps) =
      (fun r => (r.1, Step.mapImpl (hiddenRoute real D) ∘ r.2.1, r.2.2)) <$>
        stepRound (routedRoles real D Ro) D A.liftStreams.net state steps := by
  rw [← stepRound_liftStreams_roles Ro _ (quietRoles_adversary Ro) D A]
  change stepRound (quietRoles Ro) D A.liftStreams.net state _ = _
  rw [← stepRound_mapImpl_hiddenRoute real D (quietRoles Ro) A]
  exact stepRound_mapImpl_roles (hiddenRoute real D) (Ro₁ := quietRoles Ro)
    (Ro₂ := routedRoles real D Ro) (fun _ => rfl) (fun _ => rfl) (quietRoles_hmap Ro hmap) D
    A.liftStreams.net state steps

theorem executeRounds_routed (fuel : ℕ) (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    executeRounds Ro D A.liftStreams.net fuel state (Step.mapImpl (hiddenRoute real D) ∘ steps) =
      executeRounds (routedRoles real D Ro) D A.liftStreams.net fuel state steps := by
  rw [← executeRounds_liftStreams_roles Ro _ (quietRoles_adversary Ro) D A]
  change executeRounds (quietRoles Ro) D A.liftStreams.net fuel state _ = _
  rw [← executeRounds_mapImpl_hiddenRoute real D (quietRoles Ro) A]
  exact executeRounds_mapImpl_roles (hiddenRoute real D) (Ro₁ := quietRoles Ro)
    (Ro₂ := routedRoles real D Ro) (fun _ => rfl) (fun _ => rfl) (quietRoles_hmap Ro hmap) D
    A.liftStreams.net fuel state steps

theorem executePhase_routed (fuel : ℕ) (state : A.liftStreams.net.State)
    (program : C.Party → PartyM (StreamWorld hs C) C E G α) :
    executePhase Ro D A.liftStreams.net fuel state
        (fun i => mapParty (hiddenRoute real D) (program i)) =
      executePhase (routedRoles real D Ro) D A.liftStreams.net fuel state program := by
  unfold executePhase
  rw [startSteps_routed real D Ro hmap, bind_map_left]
  exact bind_congr fun steps => executeRounds_routed real D Ro A hmap fuel state steps

omit hmap [LawfulMonad m] in
theorem voteRound_routed (state : A.liftStreams.net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed)) :
    voteRound Ro D A.liftStreams.net state (fun j => (vote j).map (simulateQ (hiddenRoute real D))) =
      voteRound (routedRoles real D Ro) D A.liftStreams.net state vote := by
  rw [← voteRound_liftStreams_roles Ro _ (quietRoles_adversary Ro) D A]
  change voteRound (quietRoles Ro) D A.liftStreams.net state _ = _
  rw [← voteRound_mapImpl_hiddenRoute real D (quietRoles Ro) A]
  exact voteRound_mapImpl_roles (hiddenRoute real D) (Ro₁ := quietRoles Ro)
    (Ro₂ := routedRoles real D Ro) (fun _ => rfl) (fun _ => rfl) D A.liftStreams.net state vote

end RoutedExecutor

theorem seedGenWith_hidden {κ : Type} {G : OracleSpec κ} (i : C.Party) (own : Parts C) :
    seedGenWith (G := G) (E := E) (hiddenHash real D) i own =
      mapParty (hiddenRoute real D) (seedGenWith (prgHash real) i own) := by
  rw [mapParty_seedGenWith, map_prgHash_hiddenRoute]

theorem voteSeed_hidden (publicParam : PublicParam) (keys : Option (Tsig.Keys C)) :
    keys.map (fun _ => (hiddenHash real D).voteSeed publicParam) =
      (keys.map fun _ => (prgHash real).voteSeed publicParam).map
        (simulateQ (hiddenRoute real D)) := by
  rw [Option.map_map]
  congr 1
  funext _
  exact (simulateQ_hiddenRoute_liftStreams real D _).symm

theorem treeVote_hidden (tree : Tree) (output : Option TreeOutput) :
    output.bind (treeVote (hiddenHash real D) tree) =
      (output.bind (treeVote (prgHash real) tree)).map (simulateQ (hiddenRoute real D)) := by
  rw [map_bind_treeVote, map_prgHash_hiddenRoute]

section Runs

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

theorem emulatedProgram_hidden (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) (randomizer : Randomizer) (i : C.Party)
    (operator : OperatorState C) (tree : Tree) :
    emulatedProgram (hiddenHash real D) K circuits settings
        (shiftedBuildingBlocks (hiddenHash real D) K circuits settings D publicParam seeds openings)
        randomizer i operator tree =
      mapParty (hiddenRoute real D) (emulatedProgram (prgHash real) K circuits settings
        (shiftedBuildingBlocks (prgHash real) K circuits settings D publicParam seeds openings)
        randomizer i operator tree) := by
  rw [mapParty_emulatedProgram _ _ K circuits settings (simulateQ_hiddenRoute_liftComp real D)]
  simp only [shiftedBuildingBlocks_mapImpl, map_prgHash_hiddenRoute]

variable {m : Type → Type} [Monad m] [LawfulMonad m] (Ro : Roles (StreamWorld hs C) m)
  (hmap : ∀ {β γ : Type} (g : β → γ) (oa : OracleComp (unifSpec + StreamWorld hs C) β),
    Ro.honest (g <$> oa) = g <$> Ro.honest oa)
  (A : Adversary hs C E)

include hmap in
theorem emulatedRuns_hidden (openings : List (List (List Bit))) (randomizer : Randomizer)
    (tree : Tree) (count : ℕ) :
    emulatedRuns (hiddenHash real D) K circuits settings D Ro runLimit A.liftStreams.net openings
        randomizer tree count =
      emulatedRuns (prgHash real) K circuits settings D (routedRoles real D Ro) runLimit
        A.liftStreams.net openings randomizer tree count := by
  have hrun : emulatedRun (hiddenHash real D) K circuits settings D Ro A.liftStreams.net openings
      randomizer tree = emulatedRun (prgHash real) K circuits settings D (routedRoles real D Ro)
        A.liftStreams.net openings randomizer tree := by
    unfold emulatedRun
    simp only [emulatedProgram_hidden real D K circuits settings,
      executePhase_routed real D Ro A hmap, treeVote_hidden real D, voteRound_routed real D Ro A]
  induction count with
  | zero => rfl
  | succ count ih => simp only [emulatedRuns, hrun, ih]

end Runs

end Route

/-! ## The executor under a relation closed under `pure` and `bind` -/

section Relation

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (R : ∀ {α : Type}, m α → n α → Prop)
  (hpure : ∀ {α : Type} (a : α), R (pure a : m α) (pure a))
  (hbind : ∀ {α β : Type} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    R x y → (∀ a, R (f a) (g a)) → R (x >>= f) (y >>= g))

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
theorem relate_sequenceFin {α : Type} : ∀ {k : ℕ} {c : Fin k → m α} {d : Fin k → n α},
    (∀ i, R (c i) (d i)) → R (OverPermutation.sequenceFin c) (OverPermutation.sequenceFin d)
  | 0, _, _, _ => hpure _
  | k + 1, c, d, h => by
    simp only [OverPermutation.sequenceFin]
    exact hbind (h 0) fun a => hbind (relate_sequenceFin (c := fun i : Fin k => c i.succ)
      (d := fun i : Fin k => d i.succ) fun i => h i.succ) fun v => hpure _

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}
  {α : Type} {RoM : Roles hs m} {RoN : Roles hs n}
  (hadversary : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
    R (RoM.adversary oa) (RoN.adversary oa))
  (hhonest : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β), R (RoM.honest oa) (RoN.honest oa))
  (D : C.Coalition) (A : NetAdversary hs C E)

include hadversary hhonest

omit [LawfulMonad m] [LawfulMonad n] in
theorem relate_stepRound (state : A.State) (steps : C.Party → Step hs C E G α) :
    R (stepRound RoM D A state steps) (stepRound RoN D A state steps) := by
  unfold ThresholdLeanXmss.Dkg.stepRound
  refine hbind (hadversary _) fun x => ?_
  obtain ⟨state', sent⟩ := x
  refine hbind (relate_sequenceFin R hpure hbind fun j => ?_) fun _ => hpure _
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact hpure _
  · dsimp only
    split_ifs
    · exact hpure _
    · exact hhonest _
  · exact hpure _

omit [LawfulMonad m] [LawfulMonad n] in
theorem relate_executeRounds (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α) :
    R (executeRounds RoM D A fuel state steps) (executeRounds RoN D A fuel state steps) := by
  induction fuel generalizing state steps with
  | zero => exact hpure _
  | succ fuel ih =>
    simp only [ThresholdLeanXmss.Dkg.executeRounds]
    split_ifs
    · exact hpure _
    · exact hbind (relate_stepRound R hpure hbind hadversary hhonest D A state steps) fun r => ih _ _

omit hadversary [LawfulMonad m] [LawfulMonad n] in
theorem relate_startSteps (program : C.Party → PartyM hs C E G α) :
    R (startSteps RoM D program) (startSteps RoN D program) := by
  unfold ThresholdLeanXmss.Dkg.startSteps
  refine relate_sequenceFin R hpure hbind fun i => ?_
  split_ifs
  · exact hpure _
  · exact hhonest _

omit [LawfulMonad m] [LawfulMonad n] in
theorem relate_executePhase (fuel : ℕ) (state : A.State) (program : C.Party → PartyM hs C E G α) :
    R (executePhase RoM D A fuel state program) (executePhase RoN D A fuel state program) :=
  hbind (relate_startSteps R hpure hbind hhonest D program) fun steps =>
    relate_executeRounds R hpure hbind hadversary hhonest D A fuel state steps

omit [LawfulMonad m] [LawfulMonad n] in
theorem relate_voteRound (state : A.State) (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    R (voteRound RoM D A state vote) (voteRound RoN D A state vote) := by
  unfold ThresholdLeanXmss.Dkg.voteRound
  refine hbind (relate_sequenceFin R hpure hbind fun j => ?_) fun honest =>
    hbind (hadversary _) fun x => hpure _
  cases vote j with
  | none => exact hpure _
  | some hashed =>
    dsimp only
    split_ifs
    · exact hpure _
    · exact hhonest _

/-- The runs of a tree, for each start state. -/
theorem relate_emulatedRuns [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
    (settings : Settings) (runLimit : ℕ) (hash : Hash C (OracleComp (unifSpec + hs)))
    (openings : List (List (List Bit))) (randomizer : Randomizer) (tree : Tree) (count : ℕ)
    (r : RealState C A.State) :
    R ((emulatedRuns hash K circuits settings D RoM runLimit A openings randomizer tree count).run r)
      ((emulatedRuns hash K circuits settings D RoN runLimit A openings randomizer tree count).run
        r) := by
  induction count generalizing r with
  | zero =>
    simp only [ThresholdLeanXmss.Dkg.emulatedRuns, StateT.run_pure]
    exact hpure _
  | succ count ih =>
    simp only [ThresholdLeanXmss.Dkg.emulatedRuns, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_bind]
      refine hbind ?_ fun p => ih p.2
      simp only [emulatedRun, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        bind_assoc]
      refine hbind (relate_executePhase R hpure hbind hadversary hhonest D A _ _ _) fun x => ?_
      obtain ⟨state, outputs⟩ := x
      dsimp only
      refine hbind (relate_voteRound R hpure hbind hadversary hhonest D A _ _) fun y => ?_
      obtain ⟨state', ok⟩ := y
      dsimp only
      simp only [StateT.run_set]
      exact hpure _
    · simp only [StateT.run_pure]
      exact hpure _

end Relation

/-! ## The forger against the typed world -/

section Typed

variable {C : Committee} {E : Type} {Th : HashInput → HashOutput} {aes : Aes} {D : C.Coalition}
  {dealt : Dealt C (OracleComp SetupSpec)}

variable (Th aes D dealt) in
/-- `TypedCouple` for a computation of the emulated setup. -/
abbrev SetupCouple {α : Type} (x : SetupM C α) (y : WorldM (DkgSpec C) C α) : Prop :=
  TypedCouple Th aes D dealt (liftSetup x) y

theorem setupCouple_pure {α : Type} (a : α) :
    SetupCouple Th aes D dealt (pure a) (pure a) := by
  unfold SetupCouple
  rw [liftSetup_pure]
  exact Couple.pure a

theorem setupCouple_bind {α β : Type} {x : SetupM C α} {y : WorldM (DkgSpec C) C α}
    {f : α → SetupM C β} {g : α → WorldM (DkgSpec C) C β}
    (hxy : SetupCouple Th aes D dealt x y) (hfg : ∀ a, SetupCouple Th aes D dealt (f a) (g a)) :
    SetupCouple Th aes D dealt (x >>= f) (y >>= g) := by
  unfold SetupCouple
  rw [liftSetup_bind]
  exact hxy.bind hfg

theorem setupCouple_map {α β : Type} {x : SetupM C α} {y : WorldM (DkgSpec C) C α}
    (h : SetupCouple Th aes D dealt x y) (f : α → β) :
    SetupCouple Th aes D dealt (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact setupCouple_bind h fun a => setupCouple_pure _

theorem setupCouple_get_bind {β : Type} {f : TableState C → SetupM C β}
    {g : CallLog (DkgSpec C) → WorldM (DkgSpec C) C β}
    (h : ∀ ts, SetupCouple Th aes D dealt (f ts) (g (ts.typedLog.map fun e => ⟨.inr e.1, e.2⟩))) :
    SetupCouple Th aes D dealt (get >>= f) (get >>= g) := by
  unfold SetupCouple
  rw [liftSetup_bind, liftSetup_get]
  exact couple_get_bind h

/-- A computation with no stream query in a role of the forger and of the world. -/
theorem couple_liftStreams (logged : Bool)
    {RW : QueryImpl (LocalSpec (DkgSpec C) C) (WorldM (DkgSpec C) C)}
    (h : ∀ t, (∀ x, t ≠ .inr (.inr x)) →
      TypedCouple Th aes D dealt (liftSetup ((typedWorld aes).streamCall logged t)) (RW t))
    {β : Type} (oa : OracleComp (unifSpec + DkgSpec C) β) :
    TypedCouple Th aes D dealt
      (simulateQ (fun t => liftSetup ((typedWorld aes).streamCall logged t)) (liftStreams oa))
      (simulateQ RW (liftStreams oa)) := by
  unfold liftStreams
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine Couple.simulateQ (fun t => ?_) oa
  rcases t with n | x
  · simpa using h (.inl n) (by simp)
  · simpa using h (.inr (.inl x)) (by simp)

/-- The routed roles of the adversary couple on each computation. -/
theorem setupCouple_routedAdversary {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) β) :
    SetupCouple Th aes D dealt ((routedRoles (typedHash C aes) D (typedWorld aes).roles).adversary oa)
      ((routedRoles (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes))).adversary
        oa) := by
  simp only [SetupCouple, routedRoles, ForgerWorld.roles, forgerWorldRoles]
  rw [liftSetup_simulateQ, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine Couple.simulateQ (fun t => ?_) oa
  rcases t with n | x | x
  · simpa [hiddenRoute, quietStreams] using couple_adversaryCall (Th := Th) (aes := aes) (D := D)
      (dealt := dealt) (.inl n) (by simp)
  · simpa [hiddenRoute, quietStreams] using couple_adversaryCall (Th := Th) (aes := aes) (D := D)
      (dealt := dealt) (.inr (.inl x)) (by simp)
  · by_cases hx : Hidden D x.1.1
    · simp only [QueryImpl.apply_compose, hiddenRoute, hx, ite_true, QueryImpl.simulateQ_compose]
      simpa [quietStreams] using Couple.pure _
    · simp only [QueryImpl.apply_compose, hiddenRoute, hx, ite_false, QueryImpl.simulateQ_compose,
        simulateQ_quietStreams_liftStreams]
      exact couple_liftStreams true (fun t ht => couple_adversaryCall t ht) _

/-- The routed roles of the emulated operators couple on each computation. -/
theorem setupCouple_routedHonest {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) β) :
    SetupCouple Th aes D dealt ((routedRoles (typedHash C aes) D (typedWorld aes).roles).honest oa)
      ((routedRoles (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes))).honest
        oa) := by
  simp only [SetupCouple, routedRoles, ForgerWorld.roles, forgerWorldRoles]
  rw [liftSetup_simulateQ, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine Couple.simulateQ (fun t => ?_) oa
  rcases t with n | x | x
  · simpa [hiddenRoute] using couple_honestCall (Th := Th) (aes := aes) (D := D)
      (dealt := dealt) (.inl n) (by simp)
  · simpa [hiddenRoute] using couple_honestCall (Th := Th) (aes := aes) (D := D)
      (dealt := dealt) (.inr (.inl x)) (by simp)
  · by_cases hx : Hidden D x.1.1
    · simpa [hiddenRoute, hx] using couple_honestCall (Th := Th) (aes := aes) (D := D)
        (dealt := dealt) (.inr (.inr x)) (by simpa using hx)
    · simp only [QueryImpl.apply_compose, hiddenRoute, hx, ite_false]
      exact couple_liftStreams false (fun t ht => couple_honestCall t fun x e => absurd e (ht x)) _

theorem forgerWorldRoles_honest_map (prims : Primitives (DkgSpec C) C) {β γ : Type} (g : β → γ)
    (oa : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) β) :
    (forgerWorldRoles prims).honest (g <$> oa) = g <$> (forgerWorldRoles prims).honest oa := by
  simp only [forgerWorldRoles, simulateQ_map]

theorem setupCouple_honest_liftComp {β : Type} (p : ProbComp β) :
    SetupCouple Th aes D dealt ((typedWorld aes).roles.honest (liftComp p _))
      ((forgerWorldRoles (Primitives.typed Th aes)).honest (liftComp p _)) := by
  rw [← routedRoles_honest_liftComp (typedHash C aes) D (typedWorld aes).roles,
    ← routedRoles_honest_liftComp (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes))]
  exact setupCouple_routedHonest _

theorem setupCouple_adversary_liftStreams {β : Type} (oa : OracleComp (unifSpec + DkgSpec C) β) :
    SetupCouple Th aes D dealt ((typedWorld aes).roles.adversary (liftStreams oa))
      ((forgerWorldRoles (Primitives.typed Th aes)).adversary (liftStreams oa)) := by
  rw [← routedRoles_adversary_liftStreams (typedHash C aes) D (typedWorld aes).roles,
    ← routedRoles_adversary_liftStreams (typedHash C aes) D
      (forgerWorldRoles (Primitives.typed Th aes))]
  exact setupCouple_routedAdversary _

/-! ## The parts of the forger -/

theorem setupCouple_seedGen (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (A : Adversary (DkgSpec C) C E) (state : A.liftStreams.net.State) :
    SetupCouple Th aes D dealt
      (seedGenEmulation (typedWorld aes) D publicParam corrupt A.liftStreams.net state)
      (seedGenWorld (Primitives.typed Th aes) D publicParam corrupt A.liftStreams.net state) := by
  unfold seedGenEmulation seedGenWorld ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (Primitives.typed (C := C) Th aes).real = typedHash C aes from rfl]
  simp only [seedGenWith_hidden (typedHash C aes) D,
    startSteps_routed (typedHash C aes) D (typedWorld aes).roles (typedWorld_honest_map aes),
    startSteps_routed (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes))
      (forgerWorldRoles_honest_map _), bind_map_left,
    stepRound_routed (typedHash C aes) D (typedWorld aes).roles A (typedWorld_honest_map aes),
    stepRound_routed (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes)) A
      (forgerWorldRoles_honest_map _),
    executeRounds_routed (typedHash C aes) D (typedWorld aes).roles A (typedWorld_honest_map aes),
    executeRounds_routed (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes)) A
      (forgerWorldRoles_honest_map _)]
  refine setupCouple_bind (setupCouple_honest_liftComp _) fun parts => ?_
  refine setupCouple_bind (relate_startSteps (SetupCouple Th aes D dealt) setupCouple_pure
    setupCouple_bind setupCouple_routedHonest D _) fun steps => ?_
  refine setupCouple_bind (relate_stepRound (SetupCouple Th aes D dealt) setupCouple_pure
    setupCouple_bind setupCouple_routedAdversary setupCouple_routedHonest D _ _ _) fun r => ?_
  refine setupCouple_get_bind fun ts => ?_
  have hx : (typedWorld (C := C) aes).extract = extractTypedReveal := rfl
  simp only [extractReveal_typed, hx]
  rw [← liftComp_eq_liftM]
  refine setupCouple_bind (setupCouple_honest_liftComp _) fun high => ?_
  refine setupCouple_bind (show SetupCouple Th aes D dealt (modify _) _ by
    unfold SetupCouple
    rw [liftSetup_modify]
    exact couple_programKeys _ _ _ _) fun _ => ?_
  exact relate_executeRounds (SetupCouple Th aes D dealt) setupCouple_pure setupCouple_bind
    setupCouple_routedAdversary setupCouple_routedHonest D _ _ _ _

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

theorem setupCouple_emulatedRuns (A : Adversary (DkgSpec C) C E)
    (openings : List (List (List Bit))) (randomizer : Randomizer) (tree : Tree) (count : ℕ)
    (r : RealState C A.liftStreams.net.State) :
    SetupCouple Th aes D dealt
      ((emulatedRuns (hiddenHash (typedHash C aes) D) K circuits settings D (typedWorld aes).roles
        runLimit A.liftStreams.net openings randomizer tree count).run r)
      ((emulatedRuns (hiddenHash (typedHash C aes) D) K circuits settings D
        (forgerWorldRoles (Primitives.typed Th aes)) runLimit A.liftStreams.net openings randomizer
          tree count).run r) := by
  rw [emulatedRuns_hidden (typedHash C aes) D K circuits settings runLimit (typedWorld aes).roles
      (typedWorld_honest_map aes) A,
    emulatedRuns_hidden (typedHash C aes) D K circuits settings runLimit
      (forgerWorldRoles (Primitives.typed Th aes)) (forgerWorldRoles_honest_map _) A]
  exact relate_emulatedRuns (SetupCouple Th aes D dealt) setupCouple_pure setupCouple_bind
    setupCouple_routedAdversary setupCouple_routedHonest D _ K circuits settings runLimit _ _ _ _ _ r

theorem setupCouple_setupPhase (A : Adversary (DkgSpec C) C E) (out : Tsig.PublicOutput)
    (corrupt : C.Party → Option (Tsig.Keys C)) :
    SetupCouple Th aes D dealt
      (setupPhase (typedWorld aes) D K circuits settings runLimit A.liftStreams.net out corrupt)
      (setupWorld (Primitives.typed Th aes) K circuits settings runLimit D A.liftStreams.net out
        corrupt) := by
  unfold setupPhase setupWorld ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (Primitives.typed (C := C) Th aes).real = typedHash C aes from rfl]
  simp only [voteSeed_hidden (typedHash C aes) D,
    voteRound_routed (typedHash C aes) D (typedWorld aes).roles A,
    voteRound_routed (typedHash C aes) D (forgerWorldRoles (Primitives.typed Th aes)) A]
  refine setupCouple_bind (setupCouple_adversary_liftStreams _) fun state => ?_
  refine setupCouple_bind (setupCouple_seedGen _ _ A state) fun x => ?_
  refine setupCouple_bind (relate_voteRound (SetupCouple Th aes D dealt) setupCouple_pure
    setupCouple_bind setupCouple_routedAdversary setupCouple_routedHonest D _ _ _) fun y => ?_
  exact setupCouple_map (setupCouple_emulatedRuns K circuits settings runLimit A _ _ _ _ _) _

variable (dealer : Tsig.Dealer C)

theorem coupleS_emulatedTreeRequest (A : Adversary (DkgSpec C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    CoupleS (prims := Primitives.typed Th aes) (D := D) (fixed := thCache Th)
      (H := Tsig.romHash C) (dealt := dealtOf (Tsig.romHash C) dealer) (img := typedImage)
      (emulatedTreeRequest (typedWorld aes) D K circuits settings runLimit A.liftStreams.net b)
      (emulatedTreeRequestW (Primitives.typed Th aes) K circuits settings runLimit D
        (dealtOf (worldHash (Primitives.typed Th aes)) dealer) A.liftStreams.net b) := by
  unfold emulatedTreeRequest emulatedTreeRequestW ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (Primitives.typed (C := C) Th aes).real = typedHash C aes from rfl]
  refine (CoupleS.lift (couple_operatorCall dealer _)).bind fun answer => ?_
  rcases answer with _ | ⟨tree, ρ⟩
  · refine CoupleS.get.bind fun s => ?_
    generalize heldBottom D s.operators b = held
    cases held <;> exact CoupleS.pure _
  · refine CoupleS.bind (fun r => setupCouple_emulatedRuns K circuits settings runLimit A _ _ _ _ r)
      fun _ => CoupleS.get.bind fun s => ?_
    generalize heldBottom D s.operators b = held
    cases held <;> exact CoupleS.pure _

theorem coupleS_emulatedSignRequest {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    CoupleS (prims := Primitives.typed Th aes) (D := D) (fixed := thCache Th)
      (H := Tsig.romHash C) (dealt := dealtOf (Tsig.romHash C) dealer) (img := typedImage)
      (emulatedSignRequest (σ := σ) i leafIndex request)
      (emulatedSignRequestW (Primitives.typed Th aes)
        (dealtOf (worldHash (Primitives.typed Th aes)) dealer) i leafIndex request) := by
  unfold emulatedSignRequest emulatedSignRequestW
  refine (CoupleS.modify _).bind fun _ => CoupleS.get.bind fun s => ?_
  generalize (s.operators i).keys = k
  generalize (s.operators i).top = tp
  generalize (s.operators i).bottom (Tsig.treeOf leafIndex) = bt
  rcases k with _ | _ <;> rcases tp with _ | _ <;> rcases bt with _ | _ <;>
    first | exact CoupleS.pure _ | exact CoupleS.lift (couple_operatorCall dealer request)

theorem coupleS_forgeOracles (A : Adversary (DkgSpec C) C E)
    (t : ((unifSpec + DkgSpec C) + (Tsig.OperatorSpec C + StateSpec A.liftStreams.net.State)).Domain) :
    CoupleS (prims := Primitives.typed Th aes) (D := D) (fixed := thCache Th)
      (H := Tsig.romHash C) (dealt := dealtOf (Tsig.romHash C) dealer) (img := typedImage)
      (forgeOracles (typedWorld aes) D K circuits settings runLimit A.liftStreams.net t)
      (forgeOraclesW (Primitives.typed Th aes) K circuits settings runLimit D
        (dealtOf (worldHash (Primitives.typed Th aes)) dealer) A.liftStreams.net t) := by
  rcases t with (n | x) | q | q
  · exact CoupleS.lift (couple_adversaryCall (.inl n) (by simp))
  · exact CoupleS.lift (couple_adversaryCall (.inr (.inl x)) (by simp))
  · cases q with
    | corrupt i => exact CoupleS.pure _
    | tree b => exact coupleS_emulatedTreeRequest K circuits settings runLimit dealer A b
    | round1 i J e message => exact coupleS_emulatedSignRequest dealer i e _
    | round2 i J e message parts => exact coupleS_emulatedSignRequest dealer i e _
  · cases q with
    | read => exact CoupleS.get.map _
    | write state => exact CoupleS.modify _

/-- The body of the forger on its tables and `bodyW` give the same run, on the dealt keys of one
dealer. -/
theorem couple_body (A : Adversary (DkgSpec C) C E) (out : Tsig.PublicOutput) :
    TypedCouple Th aes D (dealtOf (Tsig.romHash C) dealer)
      (bodyR K circuits settings runLimit D (typedWorld aes) A out)
      (bodyW (Primitives.typed Th aes) K circuits settings runLimit D
        (dealtOf (worldHash (Primitives.typed Th aes)) dealer) A out) := by
  unfold bodyR bodyW corruptPhase
  simp only [bind_assoc, pure_bind]
  refine (Couple.mapM (fun i => ?_) _).bind fun keys => ?_
  · by_cases h : i ∈ D.1
    · simp only [h, ↓reduceIte]
      exact couple_operatorCall dealer _
    · simp only [h, ↓reduceIte]
      exact Couple.pure _
  refine (setupCouple_setupPhase K circuits settings runLimit A out _).bind fun s => ?_
  generalize topHolder D s = holder
  cases holder
  · exact Couple.pure _
  · exact CoupleS.run' (CoupleS.simulateQ (coupleS_forgeOracles K circuits settings runLimit dealer
      A) _) _

end Typed

end ThresholdLeanXmssSecurity.DkgSecurityProof
