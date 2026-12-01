module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.ShapeEnd
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Fresh

/-!
# `SeedGenShape`

`LogRel y x` states that a computation `y` of the forger in the world has, in `streamWorld`, the
run of the observed computation `x` with the setup calls of its log appended to the log of the
forger, and with no change of the state of the signing phase. The roles of the forger after the
route of the streams are the observed roles in this sense, so the network of the seed generation is
too. `seedGenShape` proves `SeedGenShape` from it.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- `y` has the run of `x` in `streamWorld`, with the setup calls of the log of `x` appended to the
log of the forger. -/
def LogRel {α : Type} (y : WorldM hs C α)
    (x : WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) α) : Prop :=
  ∀ log st w, (simulateQ (streamWorld prims D) ((y.run log).run st)).run w =
    (fun r => (((r.1.1, log ++ r.1.2.filter fun e => isSetupCell prims e.1), st), r.2)) <$>
      (simulateQ (streamWorld prims D) x.run).run w

/-- `y` has the run of `x` in `streamWorld`, with no change of the log and of the state of the
signing phase. -/
def LiftRel {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) (y : WorldM hs C α) : Prop :=
  ∀ log st w, (simulateQ (streamWorld prims D) ((y.run log).run st)).run w =
    (fun p => (((p.1, log), st), p.2)) <$> (simulateQ (streamWorld prims D) x).run w

variable {prims D}

theorem LogRel.pure {α : Type} (a : α) :
    LogRel prims D (Pure.pure a : WorldM hs C α) (Pure.pure a) := by
  intro log st w
  change _ = _ <$> (simulateQ (streamWorld prims D)
    (Pure.pure (a, []) : OracleComp (WorldSpec (RoSpec hs C)) _)).run w
  simp

theorem LogRel.bind {α β : Type} {y : WorldM hs C α}
    {x : WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) α} {g : α → WorldM hs C β}
    {f : α → WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) β}
    (h : LogRel prims D y x) (hk : ∀ a, LogRel prims D (g a) (f a)) :
    LogRel prims D (y >>= g) (x >>= f) := by
  intro log st w
  rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, h log st w, bind_map_left]
  simp only [WriterT.run_bind, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    map_bind, Functor.map_map]
  refine bind_congr fun r => ?_
  rw [hk r.1.1]
  simp [List.filter_append, List.append_assoc]

theorem LiftRel.pure {α : Type} (a : α) :
    LiftRel prims D (Pure.pure a) (Pure.pure a : WorldM hs C α) := by
  intro log st w
  simp

theorem LiftRel.bind {α β : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α} {y : WorldM hs C α}
    {f : α → OracleComp (WorldSpec (RoSpec hs C)) β} {g : α → WorldM hs C β}
    (h : LiftRel prims D x y) (hk : ∀ a, LiftRel prims D (f a) (g a)) :
    LiftRel prims D (x >>= f) (y >>= g) := by
  intro log st w
  rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, h log st w, bind_map_left,
    simulateQ_bind, StateT.run_bind, map_bind]
  exact bind_congr fun p => hk p.1 log st p.2

theorem LogRel.adversary {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    LogRel prims D ((forgerWorldRoles prims).adversary oa) (observedRoles.adversary oa) := by
  intro log st w
  change (simulateQ (streamWorld prims D) (((simulateQ (worldAdversaryCall prims) oa).run log).run
    st)).run w = _
  rw [worldAdversaryCall_run, simulateQ_map, StateT.run_map]
  rfl

theorem LogRel.honest {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    LogRel prims D ((forgerWorldRoles prims).honest (simulateQ (hiddenRoute prims.real D) oa))
      (observedRoles.honest oa) := by
  intro log st w
  change (simulateQ (streamWorld prims D) (((simulateQ worldHonestCall
    (simulateQ (hiddenRoute prims.real D) oa)).run log).run st)).run w = _
  rw [worldHonestCall_run, simulateQ_map, StateT.run_map, run_free_hiddenRoute]
  simp [observedRoles, Functor.map_map]

theorem LiftRel.honest {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    LiftRel prims D (worldRoles.honest oa)
      ((forgerWorldRoles prims).honest (simulateQ (hiddenRoute prims.real D) oa)) := by
  intro log st w
  change (simulateQ (streamWorld prims D) (((simulateQ worldHonestCall
    (simulateQ (hiddenRoute prims.real D) oa)).run log).run st)).run w =
    _ <$> (simulateQ (streamWorld prims D) (free oa)).run w
  rw [worldHonestCall_run, simulateQ_map, StateT.run_map, run_free_hiddenRoute]

section Network

variable {κ : Type} {G : OracleSpec κ} {E α : Type} (A : Adversary hs C E)

variable (D) in
/-- The observed roles with the adversary of the route. On the computations of `A` they are
`observedRoles`. -/
def observedRouted : Roles (RoSpec hs C) (WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C)))) :=
  ⟨(routedRoles prims.real D observedRoles).adversary, observedRoles.honest⟩

theorem logRel_stepRound (state : A.liftStreams.net.State)
    (steps : C.Party → Step (RoSpec hs C) C E G α) :
    LogRel prims D (stepRound (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net
        state steps) (stepRound observedRoles D A.liftStreams.net state steps) := by
  rw [← stepRound_liftStreams_roles observedRoles (observedRouted (prims := prims) D).adversary
    (fun oa => routedRoles_adversary_liftStreams prims.real D observedRoles oa) D A]
  exact relate_stepRound (RoM := observedRouted (prims := prims) D)
    (RoN := routedRoles prims.real D (forgerWorldRoles prims)) (fun x y => LogRel prims D y x)
    (fun a => LogRel.pure a) (fun h hf => LogRel.bind h hf) (fun oa => LogRel.adversary _)
    (fun oa => LogRel.honest oa) D A.liftStreams.net state steps

theorem logRel_executeRounds (fuel : ℕ) (state : A.liftStreams.net.State)
    (steps : C.Party → Step (RoSpec hs C) C E G α) :
    LogRel prims D (executeRounds (routedRoles prims.real D (forgerWorldRoles prims)) D
        A.liftStreams.net fuel state steps)
      (executeRounds observedRoles D A.liftStreams.net fuel state steps) := by
  rw [← executeRounds_liftStreams_roles observedRoles (observedRouted (prims := prims) D).adversary
    (fun oa => routedRoles_adversary_liftStreams prims.real D observedRoles oa) D A]
  exact relate_executeRounds (RoM := observedRouted (prims := prims) D)
    (RoN := routedRoles prims.real D (forgerWorldRoles prims)) (fun x y => LogRel prims D y x)
    (fun a => LogRel.pure a) (fun h hf => LogRel.bind h hf) (fun oa => LogRel.adversary _)
    (fun oa => LogRel.honest oa) D A.liftStreams.net fuel state steps

theorem liftRel_startSteps (program : C.Party → PartyM (RoSpec hs C) C E G α) :
    LiftRel prims D (startSteps worldRoles D program)
      (startSteps (routedRoles prims.real D (forgerWorldRoles prims)) D program) :=
  relate_startSteps (RoM := worldRoles) (RoN := routedRoles prims.real D (forgerWorldRoles prims))
    (fun x y => LiftRel prims D x y) (fun a => LiftRel.pure a) (fun h hf => LiftRel.bind h hf)
    (fun oa => LiftRel.honest oa) D program

end Network

/-! ## The writes of the forger -/

section Writes

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem worldWrite_run (q : SetupQuery C) (value : Seed) (log : CallLog hs) (st : TsigState C) :
    ((worldWrite prims q value).run log).run st =
      (fun _ => (((), log), st)) <$> programSeed prims q value := by
  simp [worldWrite, toWorld, StateT.run_lift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem forIn_run {γ β : Type} (l : List γ) (f : γ → PUnit → WorldM hs C (ForInStep PUnit))
    (c : γ → OracleComp (WorldSpec (RoSpec hs C)) β)
    (hc : ∀ a log st, ((f a PUnit.unit).run log).run st =
      (fun _ => ((ForInStep.yield PUnit.unit, log), st)) <$> c a)
    (log : CallLog hs) (st : TsigState C) :
    ((forIn l PUnit.unit f).run log).run st = (fun _ => ((PUnit.unit, log), st)) <$> l.mapM c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forIn_cons, StateT.run_bind, hc, bind_map_left, List.mapM_cons, map_bind]
    refine bind_congr fun _ => ?_
    simp [ih]

variable (prims D) in
/-- The writes of `seedGenTail` on the keys `k` of the coalition. -/
def gameWrites (publicParam : PublicParam) (k : C.Party → Tsig.Keys C) (high : Seed)
    (view : C.Party → C.Party → Parts C) : OracleComp (WorldSpec (RoSpec hs C)) Unit := do
  let _ ← programSeed prims (.derive .seedGen .parameter (C.parties.map fun j =>
    (view (seedGenFirstHonest D Finset.univ) j).parameter)) (seedGenFullParameter high publicParam)
  let _ ← C.terms.mapM fun T => match (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T) with
    | some j =>
      programSeed prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k' =>
        (view (seedGenFirstHonest D (C.holders T)) k').term T)) ((k j).seed T)
    | none => pure true
  let _ ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      programSeed prims (.derive .seedGen .pair
        [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((k j).pairKey i)
    else pure true
  pure ()

variable (prims D) in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem programKeysW_run (publicParam : PublicParam) (k : C.Party → Tsig.Keys C) (high : Seed)
    (view : C.Party → C.Party → Parts C) (log : CallLog hs) (st : TsigState C) :
    ((programKeysW prims D publicParam (fun i => if i ∈ D.1 then some (k i) else none) high
        view).run log).run st =
      (fun _ => (((), log), st)) <$> gameWrites prims D publicParam k high view := by
  unfold programKeysW gameWrites
  simp only [StateT.run_bind, worldWrite_run, bind_map_left, map_bind]
  refine bind_congr fun _ => ?_
  rw [forIn_run _ _ (fun T => match (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T) with
    | some j =>
      programSeed prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k' =>
        (view (seedGenFirstHonest D (C.holders T)) k').term T)) ((k j).seed T)
    | none => pure true) ?hT, bind_map_left]
  case hT =>
    intro T log st
    rcases h : C.parties.find? (fun j => j ∈ D.1 ∧ j ∈ C.holders T) with _ | j
    · simp
    · have hj : j ∈ D.1 := by
        have := List.find?_some h
        simp only [decide_eq_true_eq] at this
        exact this.1
      simp [StateT.run_bind, worldWrite_run, hj, map_eq_bind_pure_comp, seedGenFirstHonest,
        firstParty]
  refine bind_congr fun _ => ?_
  rw [forIn_run _ _ (fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      programSeed prims (.derive .seedGen .pair
        [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((k j).pairKey i)
    else pure true) ?hP]
  case hP =>
    intro j log st
    simp only [StateT.run_bind]
    rw [forIn_run _ _ (fun i =>
      if h : j ∈ D.1 ∧ i ∉ D.1 then
        let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
        programSeed prims (.derive .seedGen .pair
          [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((k j).pairKey i)
      else pure true) (fun i log st => ?_) log st]
    · simp
    · by_cases h : j ∈ D.1 ∧ i ∉ D.1
      · simp [StateT.run_bind, worldWrite_run, h, map_eq_bind_pure_comp]
      · simp [h]
  simp []

end Writes

/-! ## The seed generation -/

section SeedGen

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem run_streamWorld_inr_inl [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (t : unifSpec.Domain) (s : StreamState hs C) :
    (simulateQ (streamWorld prims D) (liftM ((WorldSpec (RoSpec hs C)).query (.inr
        (.inl t))) : OracleComp (WorldSpec (RoSpec hs C)) _)).run s =
      (fun a => (a, s)) <$> (liftM (unifSpec.query t) : ProbComp _) := by
  rw [simulateQ_query]
  simp [streamWorld, Primitives.localAnswer, unifFwdImpl, onHash]

theorem run_honest_liftComp {α : Type} (p : ProbComp α) (log : CallLog hs) (st : TsigState C)
    (s : StreamState hs C) :
    (simulateQ (streamWorld prims D) ((((forgerWorldRoles prims).honest
      (liftComp p (LocalSpec hs C))).run log).run st)).run s =
      (fun a => (((a, log), st), s)) <$> p := by
  change (simulateQ (streamWorld prims D) (((simulateQ worldHonestCall
    (liftComp p (LocalSpec hs C))).run log).run st)).run s = _
  rw [worldHonestCall_run, simulateQ_map, StateT.run_map, ThresholdLeanXmssSecurity.DkgCorrectnessProof.streamWorld_free_liftComp, Functor.map_map]

variable {E : Type} [Field E] [Algebra Bit E]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem seedGenW_eq (A : Adversary hs C E) (publicParam : PublicParam)
    (k : C.Party → Tsig.Keys C) :
    seedGenW prims D A publicParam k = (do
      let state ← (forgerWorldRoles prims).adversary A.liftStreams.net.start
      let parts ← (forgerWorldRoles prims).honest (liftComp (OverPermutation.sequenceFin
        fun (_ : C.Party) => (sampleParts : ProbComp (Parts C))) _)
      let v ← startSteps (routedRoles prims.real D (forgerWorldRoles prims)) D fun i =>
        (seedGenWith prims.hash i (parts i) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
      let r ← stepRound (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net
        state v
      let log ← get
      let high ← (forgerWorldRoles prims).honest (liftComp ($ᵗ BitVec 256 : ProbComp _) _)
      programKeysW prims D publicParam (fun i => if i ∈ D.1 then some (k i) else none)
        (Tsig.lanes4 high) (fun i j =>
          if j ∈ D.1 then readReveal .seedGen (extractReveal prims .seedGen log r.2.2 j i) i j
          else parts j)
      executeRounds (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net
        (setupRounds - 1) r.1 r.2.1) := by
  unfold seedGenW seedGenWorld
  simp only [seedGenWith_hidden prims.real D,
    startSteps_routed prims.real D (forgerWorldRoles prims) (forgerWorldRoles_hmap (prims := prims)),
    bind_map_left]
  refine bind_congr fun state => bind_congr fun parts => bind_congr fun v => ?_
  rw [stepRound_routed prims.real D (forgerWorldRoles prims) A forgerWorldRoles_hmap, bind_map_left]
  refine bind_congr fun r => bind_congr fun log => bind_congr fun high => bind_congr fun _ => ?_
  exact executeRounds_routed prims.real D (forgerWorldRoles prims) A forgerWorldRoles_hmap _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem lanes4_bind {β : Type} (G : BitVec 256 → ProbComp β) (F : Seed → ProbComp β)
    (h : ∀ a, G a = F (Tsig.lanes4 a)) : ($ᵗ BitVec 256 >>= G) =ᵈ ($ᵗ Seed >>= F) := by
  rw [funext h, ← bind_map_left]
  exact EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective
    lanes4_bijective) F

omit [Field E] [Algebra Bit E] in
theorem seedGenShape : SeedGenShape prims D (E := E) := by
  intro A publicParam k st w
  have hadv := LogRel.adversary (prims := prims) (D := D) A.liftStreams.net.start
  have hstep := fun state (steps : C.Party → Step (RoSpec hs C) C E RealSpec (Tsig.Keys C)) =>
    logRel_stepRound (prims := prims) (D := D) A state steps
  have hexec := fun fuel state (steps : C.Party → Step (RoSpec hs C) C E RealSpec (Tsig.Keys C)) =>
    logRel_executeRounds (prims := prims) (D := D) A fuel state steps
  have hstart := fun (program : C.Party → PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)) =>
    liftRel_startSteps (prims := prims) (D := D) program
  have hobs : (observedRoles.adversary A.liftStreams.net.start).run =
    observe (hs := hs) (C := C) A.liftStreams.net.start := rfl
  simp only [LogRel, LiftRel, hobs] at hadv hstep hexec hstart
  rw [seedGenW_eq]
  simp only [StateT.run_bind, simulateQ_bind, hadv, bind_map_left, run_honest_liftComp, hstart,
    hstep, StateT.run_get, pure_bind, programKeysW_run,
    hexec, map_bind, Functor.map_map, gameWrites, bind_assoc,
    List.nil_append, ← List.filter_append, extractReveal_filter]
  unfold seedGenTail
  simp only [StateT.run_bind, simulateQ_bind, bind_map_left, ThresholdLeanXmssSecurity.DkgCorrectnessProof.streamWorld_free_liftComp, map_bind,
    simulateQ_pure, StateT.run_pure,
    ]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun parts =>
    EvalDistEq.bind_right _ fun v => EvalDistEq.bind_right _ fun r => ?_
  simp only [map_pure, bind_pure_comp]
  exact lanes4_bind _ _ fun _ => rfl
end SeedGen

/-- `TableHop` of the typed primitives. -/
theorem tableHop {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
    (circuits : Circuits) (settings : Settings) (runLimit : ℕ) (Th : HashInput → HashOutput)
    (aes : Aes) :
    ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
      streamAccepts (Primitives.typed Th aes) D (dealtGame (Primitives.typed Th aes) K circuits
          settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal :=
  tableHop_of_structureStage K circuits settings runLimit Th aes
    (structureStage_of_shapeStage K circuits settings runLimit Th aes
      (shapeStage_of_seedGenShape K circuits settings runLimit Th aes fun D =>
        seedGenShape (prims := Primitives.typed Th aes) (D := D)))

end ThresholdLeanXmssSecurity.DkgSecurityProof
