module

public import ThresholdLeanXmssDkg.Proofs.SeedGen.StreamWorld
public import ThresholdLeanXmssDkg.Proofs.World.Streams

/-!
# Proofs: the reduction to the hidden streams on the world game

The reduction `hiddenPrgReduction` on the game of the trees in the world is the reduction of the
claims on the game with the hidden streams, since the adversary makes no stream query.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec
open ThresholdLeanXmssSecurity (hiddenPrgReduction)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

attribute [local instance] Classical.propDecidable

theorem simulateQ_simulateQ_eq_of_impl {κ₀ κ₁ : Type} {spec₀ : OracleSpec κ₀}
    {spec₁ : OracleSpec κ₁}
    {n : Type → Type} [Monad n] [LawfulMonad n] {α : Type}
    (lmap : QueryImpl spec₀ (OracleComp spec₁)) (f g : QueryImpl spec₁ n)
    (h : ∀ t, simulateQ f (lmap t) = simulateQ g (lmap t)) (oa : OracleComp spec₀ α) :
    simulateQ f (simulateQ lmap oa) = simulateQ g (simulateQ lmap oa) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  exact h t

/-! ## The game with another adversary role on the computations of the hash oracles -/

section Roles

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}
  {m : Type → Type} [Monad m]
  (Ro : Roles (StreamWorld hs C) m)
  (adversary : ∀ {β : Type}, OracleComp (unifSpec + StreamWorld hs C) β → m β)
  (hadversary : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
    adversary (liftStreams oa) = Ro.adversary (liftStreams oa))
  (D : C.Coalition) (A : Adversary hs C E)

include hadversary

theorem stepRound_liftStreams_roles {α : Type} (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    stepRound ⟨adversary, Ro.honest⟩ D A.liftStreams.net state steps =
      stepRound Ro D A.liftStreams.net state steps := by
  have hround : ∀ state sent, adversary (A.liftStreams.net.round state sent) =
      Ro.adversary (A.liftStreams.net.round state sent) := fun state sent =>
    hadversary (A.net.round state sent)
  unfold stepRound
  dsimp only
  exact congrArg (fun z => z >>= _) (hround _ _)

theorem executeRounds_liftStreams_roles {α : Type} (fuel : ℕ) (state : A.liftStreams.net.State)
    (steps : C.Party → Step (StreamWorld hs C) C E G α) :
    executeRounds ⟨adversary, Ro.honest⟩ D A.liftStreams.net fuel state steps =
      executeRounds Ro D A.liftStreams.net fuel state steps := by
  induction fuel generalizing state steps with
  | zero => rfl
  | succ fuel ih =>
    simp only [executeRounds, stepRound_liftStreams_roles Ro adversary hadversary D A]
    split_ifs
    · rfl
    · exact bind_congr fun r => ih _ _

theorem executePhase_liftStreams_roles {α : Type} (fuel : ℕ) (state : A.liftStreams.net.State)
    (program : C.Party → PartyM (StreamWorld hs C) C E G α) :
    executePhase ⟨adversary, Ro.honest⟩ D A.liftStreams.net fuel state program =
      executePhase Ro D A.liftStreams.net fuel state program := by
  unfold executePhase
  exact bind_congr fun steps =>
    executeRounds_liftStreams_roles Ro adversary hadversary D A fuel state steps

theorem voteRound_liftStreams_roles (state : A.liftStreams.net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed)) :
    voteRound ⟨adversary, Ro.honest⟩ D A.liftStreams.net state vote =
      voteRound Ro D A.liftStreams.net state vote := by
  have hround : ∀ state sent, adversary (A.liftStreams.net.round state sent) =
      Ro.adversary (A.liftStreams.net.round state sent) := fun state sent =>
    hadversary (A.net.round state sent)
  unfold voteRound
  dsimp only
  exact bind_congr fun honest => congrArg (fun z => z >>= _) (hround _ _)

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM (StreamWorld hs C) C E RealSpec TreeOutput)
  (monitor : TreeMonitor (StreamWorld hs C) C)

theorem treeRun_liftStreams_roles (tree : Tree) :
    treeRun ⟨adversary, Ro.honest⟩ hash circuits settings D program A.liftStreams.net monitor tree =
      treeRun Ro hash circuits settings D program A.liftStreams.net monitor tree := by
  simp only [treeRun, executePhase_liftStreams_roles Ro adversary hadversary D A,
    voteRound_liftStreams_roles Ro adversary hadversary D A]

theorem treeRuns_liftStreams_roles (tree : Tree) (count : ℕ) :
    treeRuns ⟨adversary, Ro.honest⟩ hash circuits settings D runLimit program A.liftStreams.net
        monitor tree count =
      treeRuns Ro hash circuits settings D runLimit program A.liftStreams.net monitor tree
        count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [treeRuns, treeRun_liftStreams_roles Ro adversary hadversary D A, ih]

theorem realOracles_liftStreams_roles :
    realOracles ⟨adversary, Ro.honest⟩ hash circuits settings D runLimit program
        A.liftStreams.net monitor =
      realOracles Ro hash circuits settings D runLimit program A.liftStreams.net monitor := by
  funext request
  rcases request with _ | b | _ | _
  · rfl
  · simp only [realOracles, treeRequest,
      treeRuns_liftStreams_roles Ro adversary hadversary D A]
    rfl
  · rfl
  · rfl

theorem simulateQ_forgeImpl_liftStreams_roles [LawfulMonad m] (out : Tsig.PublicOutput) :
    simulateQ (forgeImpl ⟨adversary, Ro.honest⟩ hash circuits settings D runLimit program
        A.liftStreams monitor) (A.liftStreams.forge out) =
      simulateQ (forgeImpl Ro hash circuits settings D runLimit program A.liftStreams monitor)
        (A.liftStreams.forge out) := by
  refine simulateQ_simulateQ_eq_of_impl _ _ _ (fun t => ?_) (A.forge out)
  rcases t with (n | x) | t
  · have h := hadversary (liftM ((unifSpec + hs).query (.inl n)))
    simp only [liftStreams, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map] at h
    erw [simulateQ_lift_query, simulateQ_lift_query]
    exact congrArg StateT.lift h
  · have h := hadversary (liftM ((unifSpec + hs).query (.inr x)))
    simp only [liftStreams, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map] at h
    erw [simulateQ_lift_query, simulateQ_lift_query]
    exact congrArg StateT.lift h
  · erw [simulateQ_lift_query, simulateQ_lift_query]
    rcases t with request | t
    · exact congrFun (realOracles_liftStreams_roles Ro adversary hadversary D A hash circuits
        settings runLimit program monitor) request
    · rcases t with _ | state <;> rfl

theorem gameRun_liftStreams_roles [LawfulMonad m] :
    gameRun ⟨adversary, Ro.honest⟩ hash circuits settings D runLimit program A.liftStreams
        monitor =
      gameRun Ro hash circuits settings D runLimit program A.liftStreams monitor := by
  have hstart : adversary A.liftStreams.net.start = Ro.adversary A.liftStreams.net.start :=
    hadversary A.net.start
  simp only [gameRun, signingPhase, executePhase_liftStreams_roles Ro adversary hadversary D A,
    voteRound_liftStreams_roles Ro adversary hadversary D A,
    treeRuns_liftStreams_roles Ro adversary hadversary D A,
    simulateQ_forgeImpl_liftStreams_roles Ro adversary hadversary D A, hstart]

end Roles

/-! ## The hidden streams as a change of the local oracles -/

section Hide

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  (real : Hash C (OracleComp (unifSpec + hs))) (D : C.Coalition)

/-- Each stream query under a hidden key stays a query, and each other stream query is the
stream of `real`. -/
def hideStreams :
    QueryImpl (unifSpec + StreamWorld hs C) (OracleComp (unifSpec + StreamWorld hs C)) :=
  fun t => match t with
    | .inl n => query (spec := unifSpec + StreamWorld hs C) (.inl n)
    | .inr (.inl x) => query (spec := unifSpec + StreamWorld hs C) (.inr (.inl x))
    | .inr (.inr x) => (hiddenHash real D).stream x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2

theorem simulateQ_hideStreams_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (hideStreams real D) (liftStreams (C := C) oa) = liftStreams oa := by
  unfold liftStreams
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | q
  · simp [hideStreams]
  · simp [hideStreams]

theorem simulateQ_hideStreams_liftComp {β : Type} (oa : ProbComp β) :
    simulateQ (hideStreams real D) (liftComp oa (unifSpec + StreamWorld hs C)) =
      liftComp oa (unifSpec + StreamWorld hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

theorem map_prgHash_hideStreams : (prgHash real).map (simulateQ (hideStreams real D)) =
    hiddenHash real D := by
  rcases real with ⟨⟨lanes, prf, mask⟩, commit, derive, sharedKeys, copy, history, digest, coinKey,
    expand, voteSeed, voteTop, voteBottom, stream⟩
  simp only [Hash.map, prgHash, prgQuery, hiddenHash, mapHash, simulateQ_hideStreams_liftStreams,
    simulateQ_HasQuery_query, hideStreams]

theorem simulateQ_forgeMap_hideStreams (σ : Type)
    (ψ : QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ))
      (OracleComp ((unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ))))
    (h : ∀ t, simulateQ (forgeMap (hideStreams real D) σ) (ψ t) = ψ t)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)) α) :
    simulateQ (forgeMap (hideStreams real D) σ) (simulateQ ψ oa) = simulateQ ψ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [h, ih]

theorem mapImpl_hideStreams_liftStreams (A : Adversary hs C E) :
    A.liftStreams.mapImpl (hideStreams real D) = A.liftStreams := by
  obtain ⟨net, forge⟩ := A
  simp only [Adversary.mapImpl, Adversary.liftStreams, NetAdversary.mapImpl]
  congr 1
  · obtain ⟨State, start, round⟩ := net
    rw [simulateQ_hideStreams_liftStreams]
    congr 1
    funext state sent
    exact simulateQ_hideStreams_liftStreams real D _
  · funext out
    refine simulateQ_forgeMap_hideStreams real D net.State _ (fun t => ?_) (forge out)
    rcases t with (n | x) | t <;> simp [forgeMap, hideStreams] <;> rfl

end Hide

/-! ## The reduction to the hidden streams on the game of the trees -/

section Reduction

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- The local oracles of `hiddenPrgReduction` on the counted copy. -/
def hiddenReal : QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun t => liftStream (prims.localAnswer t)

/-- The local oracles of `hiddenPrgReduction` on the free copy. -/
def hiddenHonest : QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun t => match t with
    | .inr (.inr x) => if Hidden D x.1.1 then
        StateT.lift (query (spec := StreamSpec C) (.inr x))
      else hiddenReal prims (.inr (.inr x))
    | t => hiddenReal prims t

/-- The programming of `hiddenPrgReduction`. -/
def hiddenProgram : QueryImpl (ProgramSpec (RoSpec hs C))
    (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun x => liftStream (prims.programAnswer x)

theorem hiddenPrgReduction_eq (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    hiddenPrgReduction prims D game =
      (simulateQ ((hiddenReal prims + hiddenProgram prims) + hiddenHonest prims D) game).run' ∅ :=
  rfl

theorem simulateQ_hiddenHonest_liftStreams {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    simulateQ (hiddenHonest prims D) (liftStreams (C := C) oa) =
      simulateQ (hiddenReal prims) (liftStreams (C := C) oa) := by
  unfold liftStreams
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | x <;> rfl

theorem streamAnswer_hideStreams (t : (LocalSpec hs C).Domain) :
    simulateQ (World.streamAnswer prims.fixed) (hideStreams prims.real D t) =
      hiddenHonest prims D t := by
  rcases t with n | x | ⟨⟨name, key⟩, ρ, idx, position⟩
  · apply StateT.ext
    intro s
    simp [hideStreams, World.streamAnswer, hiddenHonest, hiddenReal, liftStream,
      Primitives.localAnswer, unifFwdImpl, StateT.run_lift]
    rfl
  · simp [hideStreams, World.streamAnswer, hiddenHonest, hiddenReal, Primitives.localAnswer]
  · by_cases hD : Hidden D name
    · simp [hideStreams, hiddenHash, hD, World.streamAnswer, hiddenHonest]
    · simp only [hideStreams, hiddenHash, hD, ↓reduceIte, hiddenHonest, hiddenReal]
      rw [prims.stream_eq]
      apply StateT.ext
      intro s
      simp [liftStreams, World.streamAnswer, liftStream, Primitives.localAnswer,
        Primitives.prgAnswer, map_eq_bind_pure_comp]
      rfl

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ) [Field E] [Algebra Bit E]
  (K : Constants C E)

/-- `hiddenPrgReduction` on the game of the trees in the world is the reduction of the claims on
the game with the hidden streams. -/
theorem hiddenPrgReduction_dkgTreeGame (A : Adversary hs C E) :
    hiddenPrgReduction prims D
        (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) =
      World.prgReduction prims.fixed
        (World.dkgTreeGame (hiddenHash prims.real D) circuits settings D runLimit K
          A.liftStreams) := by
  have hroles : (worldRoles (hs := RoSpec hs C)).through
      ((hiddenReal prims + hiddenProgram prims) + hiddenHonest prims D) =
        ⟨fun oa => simulateQ (hiddenReal prims) oa,
          (publicRoles.through (hiddenHonest prims D)).honest⟩ := by
    rw [through_worldRoles_apply]
    rfl
  have left : simulateQ ((hiddenReal prims + hiddenProgram prims) + hiddenHonest prims D)
      (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) =
        simulateQ (World.streamAnswer prims.fixed)
          (dkgTreeGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) := by
    rw [World.dkgTreeGame, dkgTsigRun, simulateQ_map, simulateQ_gameRun, hroles,
      gameRun_liftStreams_roles (publicRoles.through (hiddenHonest prims D)) _
        (fun oa => (simulateQ_hiddenHonest_liftStreams prims D oa).symm) D A,
      ← simulateQ_gameRun, ← simulateQ_map]
    change simulateQ (hiddenHonest prims D)
        (dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) = _
    rw [← QueryImpl.simulateQ_simulateQ_eq_of_apply (streamAnswer_hideStreams prims D),
      simulateQ_dkgTreeGame_mapImpl _ (simulateQ_hideStreams_liftComp prims.real D),
      map_prgHash_hideStreams, mapImpl_hideStreams_liftStreams]
  have right : simulateQ (World.streamWorld (C := C) prims.fixed)
      (World.dkgTreeGame (hiddenHash prims.real D) circuits settings D runLimit K
        A.liftStreams) =
        simulateQ (World.streamAnswer prims.fixed)
          (dkgTreeGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) := by
    rw [World.dkgTreeGame, dkgTsigRun, simulateQ_map, simulateQ_gameRun, World.streamWorld,
      through_worldRoles, ← simulateQ_gameRun, ← simulateQ_map]
    rfl
  rw [hiddenPrgReduction_eq, World.prgReduction, left, right]

/-- The PRF advantage of `hiddenPrgReduction` on the game of the trees in the world is the stream
advantage of the claims. -/
theorem prfAdvantage_hiddenPrgReduction_dkgTreeGame (A : Adversary hs C E) :
    (PRFScheme.prfAdvantage (hiddenStreams prims.aes) (hiddenPrgReduction prims D
        (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams))).toReal =
      streamAdvantage prims.aes prims.real prims.fixed D
        fun h => dkgTreeGame h circuits settings D runLimit K A.liftStreams := by
  rw [streamAdvantage_dkgTreeGame, World.streamAdvantage, hiddenPrgReduction_dkgTreeGame]

/-- `hiddenPrgReduction` on the signing game in the world is the reduction of the claims on the
game with the hidden streams. -/
theorem hiddenPrgReduction_dkgTsigGame (A : Adversary hs C E) :
    hiddenPrgReduction prims D (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) =
      World.prgReduction prims.fixed
        (dkgTsigGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) := by
  have hroles : (worldRoles (hs := RoSpec hs C)).through
      ((hiddenReal prims + hiddenProgram prims) + hiddenHonest prims D) =
        ⟨fun oa => simulateQ (hiddenReal prims) oa,
          (publicRoles.through (hiddenHonest prims D)).honest⟩ := by
    rw [through_worldRoles_apply]
    rfl
  have left : simulateQ ((hiddenReal prims + hiddenProgram prims) + hiddenHonest prims D)
      (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) =
        simulateQ (World.streamAnswer prims.fixed)
          (dkgGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) := by
    rw [dkgTsigGame, dkgTsigRun, simulateQ_map, simulateQ_gameRun, hroles,
      gameRun_liftStreams_roles (publicRoles.through (hiddenHonest prims D)) _
        (fun oa => (simulateQ_hiddenHonest_liftStreams prims D oa).symm) D A,
      ← simulateQ_gameRun, ← simulateQ_map]
    change simulateQ (hiddenHonest prims D)
        (dkgGame prims.hash circuits settings D runLimit K A.liftStreams) = _
    rw [← QueryImpl.simulateQ_simulateQ_eq_of_apply (streamAnswer_hideStreams prims D),
      simulateQ_dkgGame_mapImpl _ (simulateQ_hideStreams_liftComp prims.real D),
      map_prgHash_hideStreams, mapImpl_hideStreams_liftStreams]
  have right : simulateQ (World.streamWorld (C := C) prims.fixed)
      (dkgTsigGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) =
        simulateQ (World.streamAnswer prims.fixed)
          (dkgGame (hiddenHash prims.real D) circuits settings D runLimit K A.liftStreams) := by
    rw [dkgTsigGame, dkgTsigRun, simulateQ_map, simulateQ_gameRun, World.streamWorld,
      through_worldRoles, ← simulateQ_gameRun, ← simulateQ_map]
    rfl
  rw [hiddenPrgReduction_eq, World.prgReduction, left, right]

/-- The PRF advantage of `hiddenPrgReduction` on the signing game in the world is the stream
advantage of the claims. -/
theorem prfAdvantage_hiddenPrgReduction_dkgTsigGame (A : Adversary hs C E) :
    (PRFScheme.prfAdvantage (hiddenStreams prims.aes) (hiddenPrgReduction prims D
        (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams))).toReal =
      streamAdvantage prims.aes prims.real prims.fixed D
        fun h => dkgGame h circuits settings D runLimit K A.liftStreams := by
  rw [streamAdvantage_dkgGame, World.streamAdvantage, hiddenPrgReduction_dkgTsigGame]

end Reduction

end ThresholdLeanXmss.Dkg
