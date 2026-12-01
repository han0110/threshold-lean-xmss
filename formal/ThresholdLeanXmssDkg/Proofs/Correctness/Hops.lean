module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Game
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenAlias
public import ThresholdLeanXmssDkg.Proofs.Correctness.VoteSupport

/-!
# The hops of the flag and of the seeds

`flagFirstHop` proves `FlagFirstHopW`.
When the flag of `dkgTreeGame` is set, `firstRunWith` has a first bad record, for each readiness
test.
`seedsHop` proves `SeedsHopW`.
The seeds differ after the seed generation with probability at most `seedGenHashError C q`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## The relation of the two games -/

/-- The record of the first bad event is set when the flag is set. -/
def FlagRecorded {σ : Type} (s : FirstState hs C σ) : Prop := s.real.flag = true → s.first ≠ none

/-- `y` is `x` with the record, from the state `s`.
The real state of `y` has the law of the state of `x` under `streamWorld`, and `y` keeps
`FlagRecorded`. -/
def TracksAt (D : C.Coalition) {σ α : Type} (x : WorldM hs C σ α) (y : FirstM hs C σ α)
    (s : FirstState hs C σ) : Prop :=
  simulateQ (streamWorld prims D) (x.run s.real) = (fun r => (r.1, r.2.real)) <$> y.run s ∧
    ∀ w, FlagRecorded s → ∀ z ∈ support ((y.run s).run w), FlagRecorded z.1.2

/-- `y` is `x` with the record, from each state. -/
def Tracks (D : C.Coalition) {σ α : Type} (x : WorldM hs C σ α) (y : FirstM hs C σ α) : Prop :=
  ∀ s, TracksAt prims D x y s

theorem tracks_pure (D : C.Coalition) {σ α : Type} (a : α) :
    Tracks prims D (pure a : WorldM hs C σ α) (pure a) := by
  intro s
  refine ⟨by simp, fun w hs z hz => ?_⟩
  simp at hz
  rw [hz]
  exact hs

theorem tracks_bind (D : C.Coalition) {σ α β : Type} {x : WorldM hs C σ α} {y : FirstM hs C σ α}
    {f : α → WorldM hs C σ β} {g : α → FirstM hs C σ β} (hxy : Tracks prims D x y)
    (hfg : ∀ a, Tracks prims D (f a) (g a)) : Tracks prims D (x >>= f) (y >>= g) := by
  intro s
  constructor
  · simp only [StateT.run_bind, simulateQ_bind, (hxy s).1, bind_map_left, map_bind]
    congr 1
    funext r
    exact (hfg r.1 r.2).1
  · intro w hs z hz
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, hu, hz⟩ := hz
    exact (hfg u.1.1 u.1.2).2 u.2 ((hxy s).2 w hs u hu) z hz

theorem tracks_lift (D : C.Coalition) {σ α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    Tracks prims D (StateT.lift oa : WorldM hs C σ α) (inStream prims D oa) := by
  intro s
  refine ⟨by simp [inStream], fun w hs z hz => ?_⟩
  simp only [inStream, StateT.run_lift, StateT.run_bind, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨u, -, rfl⟩ := hz
  exact hs

theorem tracks_get_bind (D : C.Coalition) {σ α : Type} {f : RealState C σ → WorldM hs C σ α}
    {g : FirstState hs C σ → FirstM hs C σ α} (h : ∀ s, TracksAt prims D (f s.real) (g s) s) :
    Tracks prims D (get >>= f) (get >>= g) := by
  intro s
  simpa [TracksAt] using h s

theorem tracks_map_get (D : C.Coalition) {σ α : Type} (f : RealState C σ → α) :
    Tracks prims D (f <$> (get : WorldM hs C σ _))
      ((fun s => f s.real) <$> (get : FirstM hs C σ _)) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact tracks_get_bind prims D fun s => tracks_pure prims D _ s

theorem tracks_modify (D : C.Coalition) {σ : Type} (f : RealState C σ → RealState C σ)
    (g : FirstState hs C σ → FirstState hs C σ) (real : ∀ s, (g s).real = f s.real)
    (recorded : ∀ s, FlagRecorded s → FlagRecorded (g s)) :
    Tracks prims D (modify f : WorldM hs C σ Unit) (modify g) := by
  intro s
  refine ⟨by simp [real], fun w hs z hz => ?_⟩
  simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact recorded s hs

/-! ## The runs of a tree -/

omit [Fintype E] [DecidableEq E] in
theorem tracks_treeRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    Tracks prims D (treeRun worldRoles prims.hash circuits settings D
        (treeProgram prims.hash K circuits settings) net (wrongOutput prims.hash.toHash D) tree)
      (firstTreeRunWith prims K circuits settings D net ready tree) := by
  intro s
  constructor
  · simp [treeRun, firstTreeRunWith, firstTreeRunOf, streamTreeRun, inStream]
  · intro w hs z hz
    simp only [firstTreeRunWith, firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_lift, bind_assoc, StateT.run_set, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨x, -, y, hy, rfl⟩ := hz
    have hsplit := Vote.voteRound_split_run worldRoles D net x.1.1.1 x.1.1.2
      (treeVote prims.hash tree) (streamWorld prims D) x.2 y hy
    intro hflag
    simp only [afterRun, hsplit, Bool.or_false, Bool.or_eq_true] at hflag
    rcases hflag with hflag | hbad
    · cases hfirst : s.first with
      | none => exact absurd hfirst (hs hflag)
      | some _ => simp
    · simp [hbad]

omit [Fintype E] [DecidableEq E] in
theorem tracks_treeRuns (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) (count : ℕ) :
    Tracks prims D (treeRuns worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net (wrongOutput prims.hash.toHash D) tree
        count)
      (firstTreeRunsWith prims K circuits settings runLimit D net ready tree count) := by
  induction count with
  | zero => exact tracks_pure prims D ()
  | succ count ih =>
    refine tracks_get_bind prims D fun s => ?_
    by_cases h : mayRun runLimit D s.real tree
    · simp only [h, ↓reduceIte]
      exact tracks_bind prims D (tracks_treeRun prims K circuits settings D net ready tree)
        (fun _ => ih) s
    · simp only [h, ↓reduceIte]
      exact tracks_pure prims D () s

/-! ## The signing phase -/

/-- A run of an oracle program keeps `Tracks` when each oracle keeps it. -/
theorem tracks_simulateQ (D : C.Coalition) {σ κ α : Type} {spec : OracleSpec κ}
    (implx : QueryImpl spec (WorldM hs C σ)) (imply : QueryImpl spec (FirstM hs C σ))
    (h : ∀ t, Tracks prims D (implx t) (imply t)) (oa : OracleComp spec α) :
    Tracks prims D (simulateQ implx oa) (simulateQ imply oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using tracks_pure prims D a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query]
    exact tracks_bind prims D (by simpa using h t) ih

omit [Fintype E] [DecidableEq E] in
theorem tracks_treeRequest (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tracks prims D (treeRequest worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net (wrongOutput prims.hash.toHash D) b)
      (firstTreeRequestWith prims K circuits settings runLimit D net ready b) := by
  refine tracks_bind prims D (tracks_treeRuns prims K circuits settings runLimit D net ready _ 1)
    fun _ => ?_
  refine tracks_get_bind prims D fun s => ?_
  rcases heldBottom D s.real.operators b with _ | tree
  · exact tracks_pure prims D _ s
  · exact tracks_bind prims D (tracks_lift prims D _) (fun _ => tracks_pure prims D _) s

theorem tracks_signRequest (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Tracks prims D (signRequest worldRoles prims.hash D (σ := σ) i leafIndex request)
      (firstSignRequest prims D i leafIndex request) := by
  refine tracks_bind prims D (tracks_modify prims D _ _ (fun _ => rfl) fun s hs => hs) fun _ => ?_
  refine tracks_get_bind prims D fun s => ⟨?_, fun w hs z hz => ?_⟩
  · simp [firstLift, inStream]
  · simp only [firstLift, inStream, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact hs

omit [Fintype E] [DecidableEq E] in
theorem tracks_oracles (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (ready : RealState C net.State → StreamState hs C → Prop) (request : Tsig.Request C) :
    Tracks prims D (realOracles worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net (wrongOutput prims.hash.toHash D) request)
      (firstOraclesOf prims runLimit D net (streamTreeRun prims K circuits settings D net) ready
        request) := by
  rcases request with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact tracks_pure prims D _
  · exact tracks_treeRequest prims K circuits settings runLimit D net ready b
  · exact tracks_signRequest prims D i e _
  · exact tracks_signRequest prims D i e _

omit [Fintype E] [DecidableEq E] in
/-- The run of `A.forge` in `signingPhase` and in `firstSigningWith`. -/
theorem tracks_forge (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (out : Tsig.PublicOutput) :
    Tracks prims D
      (simulateQ (forgeImpl worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A (wrongOutput prims.hash.toHash D))
        (A.forge out))
      (simulateQ (firstForgeImpl prims runLimit D A
        (streamTreeRun prims K circuits settings D A.net) ready) (A.forge out)) := by
  refine tracks_simulateQ prims D _ _ (fun t => ?_) _
  rcases t with t | request | q
  · exact tracks_lift prims D _
  · exact tracks_oracles prims K circuits settings runLimit D A.net ready request
  · rcases q with _ | state
    · exact tracks_map_get prims D (·.adversary)
    · exact tracks_modify prims D _ _ (fun _ => rfl) fun s hs => hs

/-- A computation that ends with a computation of the world on the real state has the law of the
flag of the computation without that end. -/
theorem drop_winTest (D : C.Coalition) {σ β : Type} (fs : FirstState hs C σ) (w : StreamState hs C)
    {X : WorldM hs C σ β} {Y : FirstM hs C σ β}
    (h : simulateQ (streamWorld prims D) (X.run fs.real) = (fun r => (r.1, r.2.real)) <$> Y.run fs)
    (W : β → RealState C σ → OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    (fun r => r.1.2.real.flag) <$> ((Y >>= fun _ => pure ()).run fs).run w =ᵈ
      (fun r => r.1.2.flag) <$> (simulateQ (streamWorld prims D)
        ((X >>= fun p => get >>= fun s => (StateT.lift (W p s) : WorldM hs C σ Bool)).run
          fs.real)).run w := by
  simp only [StateT.run_bind]
  rw [simulateQ_bind, h]
  simp only [bind_map_left, map_bind, StateT.run_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  simp
  rw [evalDistEq_iff_evalDist_eq]
  simp

omit [Fintype E] [DecidableEq E] in
/-- The signing phase without the win test keeps the law of the flag.
The win test only reads the real state. -/
theorem signing_flag (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (fs : FirstState hs C A.net.State)
    (w : StreamState hs C) :
    (fun r => r.1.2.real.flag) <$>
        ((firstSigningWith prims K circuits settings runLimit D A ready).run fs).run w =ᵈ
      (fun r => r.1.2.flag) <$> (simulateQ (streamWorld prims D)
        ((signingPhase worldRoles prims.hash circuits settings D runLimit
          (treeProgram prims.hash K circuits settings) A (wrongOutput prims.hash.toHash D)).run
            fs.real)).run w := by
  unfold firstSigningWith firstSigningOf signingPhase
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases topHolder D fs.real with _ | out
  · simp
  · exact drop_winTest prims D fs w
      (tracks_forge prims K circuits settings runLimit D A ready out fs).1 _

omit [Fintype E] [DecidableEq E] in
/-- The signing phase without the win test keeps `FlagRecorded`. -/
theorem signing_recorded (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (fs : FirstState hs C A.net.State)
    (w : StreamState hs C) (hs : FlagRecorded fs) :
    ∀ z ∈ support (((firstSigningWith prims K circuits settings runLimit D A ready).run fs).run w),
      FlagRecorded z.1.2 := by
  unfold firstSigningWith firstSigningOf
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases topHolder D fs.real with _ | out
  · intro z hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  · intro z hz
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, hu, hz⟩ := hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact (tracks_forge prims K circuits settings runLimit D A ready out fs).2 w hs u hu

omit [Fintype E] [DecidableEq E] in
/-- The runs of the top tree and the signing phase keep the law of the flag. -/
theorem afterSetup_flag (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (fs : FirstState hs C A.net.State)
    (w : StreamState hs C) :
    (do
      let x ← ((firstTreeRunsWith prims K circuits settings runLimit D A.net ready .top
        runLimit).run fs).run w
      let a ← ((firstSigningWith prims K circuits settings runLimit D A ready).run x.1.2).run x.2
      pure a.1.2.real.flag) =ᵈ
    (do
      let x ← (simulateQ (streamWorld prims D)
        ((treeRuns worldRoles prims.hash circuits settings D runLimit
          (treeProgram prims.hash K circuits settings) A.net (wrongOutput prims.hash.toHash D)
            .top runLimit).run fs.real)).run w
      let a ← (simulateQ (streamWorld prims D)
        ((signingPhase worldRoles prims.hash circuits settings D runLimit
          (treeProgram prims.hash K circuits settings) A (wrongOutput prims.hash.toHash D)).run
            x.1.2)).run x.2
      pure a.1.2.flag) := by
  rw [(tracks_treeRuns prims K circuits settings runLimit D A.net ready .top runLimit fs).1]
  simp only [StateT.run_map, bind_map_left, bind_pure_comp]
  exact EvalDistEq.bind_right _ fun a =>
    signing_flag prims K circuits settings runLimit D A ready a.1.2 a.2

/-! ## The hop -/

omit [Fintype E] [DecidableEq E] in
/-- The flag of `dkgTreeGame` in `streamWorld` comes with a first bad record of `firstRunWith`. -/
theorem flagFirstHop : FlagFirstHopW prims K circuits settings runLimit (C := C) (E := E) := by
  intro D A ready
  have law : Pr{let r ← (simulateQ (streamWorld prims D)
      (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)).run (∅, ∅)}[
      r.1 = true] = Pr{let r ← (firstRunWith prims K circuits settings runLimit D A.liftStreams
        ready)}[r.1.real.flag = true] := by
    have hd : (fun r => r.1.real.flag) <$>
          firstRunWith prims K circuits settings runLimit D A.liftStreams ready =ᵈ
        (fun r => r.1) <$> (simulateQ (streamWorld prims D)
          (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams)).run
            (∅, ∅) := by
      unfold firstRunWith firstRunOf World.dkgTreeGame dkgTsigRun gameRun realExecution
      simp only [simulateQ_map, simulateQ_bind, StateT.run_bind, StateT.run_map, map_bind,
        bind_assoc]
      refine EvalDistEq.bind_right _ fun u => ?_
      refine EvalDistEq.bind_right _ fun u' => ?_
      simp only [StateT.run_get, pure_bind, StateT.run_pure, map_pure, simulateQ_pure]
      exact EvalDistEq.bind_right _ fun t =>
        afterSetup_flag prims K circuits settings runLimit D A.liftStreams ready _ t.2
    have h := hd.prEvent_eq (· = true)
    rw [prEvent_map, prEvent_map] at h
    exact h.symm
  have mono : Pr{let r ← (firstRunWith prims K circuits settings runLimit D A.liftStreams
      ready)}[r.1.real.flag = true] ≤
      Pr{let r ← (firstRunWith prims K circuits settings runLimit D A.liftStreams ready)}[
        r.1.first ≠ none] := by
    refine prEvent_mono_of_support _ _ _ fun r hr hflag => ?_
    unfold firstRunWith firstRunOf at hr
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨u, -, v, hv, t, -, x, ⟨y, hy, hx⟩, hr⟩ := hr
    simp only [StateT.run_get, support_pure, Set.mem_singleton_iff] at hv
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hv hr
    refine signing_recorded prims K circuits settings runLimit D A.liftStreams ready y.1.2 y.2
      ((tracks_treeRuns prims K circuits settings runLimit D A.liftStreams.net ready .top
        runLimit _).2 _ ?_ y hy) x hx hflag
    intro hstart
    simp only at hstart
    simp [hstart]
  unfold firstProbWith
  rw [law]
  exact ENNReal.toReal_mono (prEvent_ne_top _) mono

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

/-! ## The seed generation in the stream world -/

section NoStream

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {κ : Type} {G : OracleSpec κ} (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup hash at an input other than a stream key reads no stream-key cell. -/
theorem setupCall_noStreamKey (q : SetupQuery C) (hq : ∀ k, q ≠ .streamKey k) :
    IsQueryBoundP (liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q))
      (fun t => FreeStreamKey prims (.inr t)) 0 := by
  have h : AllQueriesSatisfy (prims.setupEquiv q <$> prims.setupQuery q) fun t => match t with
      | .inl _ => True
      | .inr c => c = prims.setupCell q := by
    rw [map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl)
      fun _ => allQueriesSatisfy_pure _ _
  have hall : AllQueriesSatisfy (liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q))
      fun t => ¬ FreeStreamKey prims (.inr t) := by
    refine AllQueriesSatisfy.simulateQ h fun t ht => ?_
    rcases t with n | c
    · exact (allQueriesSatisfy_query_iff _ _).2 fun h => h
    · refine (allQueriesSatisfy_query_iff _ _).2 ?_
      rintro ⟨k, hk⟩
      exact hq k (prims.setupCell_injective (hk.trans ht)).symm
  exact (isQueryBoundP_congr_pred fun t => not_not).1
    ((isQueryBoundP_zero_iff _ (fun t => ¬ FreeStreamKey prims (.inr t))).2 hall)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem deriveKeys_noStreamKey (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys prims.hash phase i view)
      (fun t => FreeStreamKey prims (.inr t)) 0 := by
  have hD : ∀ kind parts, IsQueryBoundP (prims.hash.derive phase kind parts)
      (fun t => FreeStreamKey prims (.inr t)) 0 := fun kind parts => by
    change IsQueryBoundP (liftStreams (prims.real.derive phase kind parts)) _ 0
    rw [prims.derive_eq]
    exact setupCall_noStreamKey prims _ fun _ h => by cases h
  unfold deriveKeys
  dsimp only
  split_ifs <;>
    refine isQueryBoundP_bind_zero (p := fun t => FreeStreamKey prims (.inr t)) _ _ ?_ fun _ => ?_
  · exact hD _ _
  rotate_left
  · exact isQueryBoundP_pure _ _ _
  all_goals
    refine isQueryBoundP_bind_zero (p := fun t => FreeStreamKey prims (.inr t)) _ _ ?_ fun _ => ?_
    · refine isQueryBoundP_mapM_zero _ _ _ fun T _ => ?_
      split_ifs
      · exact hD _ _
      · exact isQueryBoundP_pure _ _ _
    refine isQueryBoundP_bind_zero (p := fun t => FreeStreamKey prims (.inr t)) _ _ ?_ fun _ => ?_
    · refine isQueryBoundP_mapM_zero _ _ _ fun j _ => ?_
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact hD _ _
    exact isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitRevealEcho_noStreamKey (phase : Phase) (i : C.Party) (own : Parts C) :
    IsQueryBoundP (commitRevealEcho prims.hash phase i own : PartyM (RoSpec hs C) C E G _).run
      (PartyFree (E := E) (G := G) (FreeStreamKey prims)) 0 := by
  have hx : ∀ outbox : Mail C E,
      ¬ PartyFree (E := E) (G := G) (FreeStreamKey prims) (.inl (.inr outbox)) := fun _ h => h
  have hC : ∀ i j reveal, IsQueryBoundP (prims.hash.commit phase i j reveal)
      (fun t => FreeStreamKey prims (.inr t)) 0 := fun i j reveal => by
    change IsQueryBoundP (liftStreams (prims.real.commit phase i j reveal)) _ 0
    rw [prims.commit_eq]
    exact setupCall_noStreamKey prims _ fun _ h => by cases h
  have hS : ∀ keys, IsQueryBoundP (prims.hash.sharedKeys phase keys)
      (fun t => FreeStreamKey prims (.inr t)) 0 := fun keys => by
    change IsQueryBoundP (liftStreams (prims.real.sharedKeys phase keys)) _ 0
    rw [prims.sharedKeys_eq]
    exact setupCall_noStreamKey prims _ fun _ h => by cases h
  unfold commitRevealEcho
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_localStep _ _
    (isQueryBoundP_mapM_zero _ _ _ fun j _ => hC _ _ _)) fun commitments => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_exchange _ hx _) fun committed => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_exchange _ hx _) fun revealed => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_localStep _ _
    (isQueryBoundP_mapM_zero _ _ _ fun j _ => hC _ _ _)) fun opens => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_require _ _) fun _ => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_localStep _ _
    (deriveKeys_noStreamKey prims phase i _)) fun keys => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_localStep _ _
    (isQueryBoundP_mapM_zero _ _ _ fun j _ => hS _)) fun shared => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_exchange _ hx _) fun received => ?_
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_require _ _) fun _ => ?_
  exact isQueryBoundP_partyPure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An operator of the seed generation makes no `PRG` call and hashes no stream key. -/
theorem seedGen_noStreamKey (i : C.Party) :
    IsQueryBoundP (setupKeys prims .seedGen i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C)).run
      (PartyFree (E := E) (G := RealSpec) (FreeStreamKey prims)) 0 := by
  unfold setupKeys setupWith
  refine isQueryBoundP_partyBind _ _ _ (isQueryBoundP_localStep _ _
    (isQueryBoundP_liftComp_prob_of_sample _ (fun _ h => h) _)) fun own => ?_
  exact isQueryBoundP_partyBind _ _ _ (commitRevealEcho_noStreamKey prims .seedGen i own) fun _ =>
    isQueryBoundP_partyPure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The real seed generation makes no free stream call under a hidden name. -/
theorem seedGen_noHidden (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) :
    IsQueryBoundP (realExecution D A setupRounds
      (fun i (_ : Unit) => (setupKeys prims .seedGen i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) x) (FreeHiddenStream D) 0 := by
  unfold realExecution
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_adversary_noStreamKey prims _ 0)
    fun st _ => ?_).of_imp (freeStreamKey_of_freeHiddenStream prims D)
  rw [← hybridExecutePhase_real worldRoles D
    (⟨A, fun _ l => l.elim⟩ : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) noFunctionality]
  exact executePhase_free _ (fun _ h => h) D
    (⟨A, fun _ l => l.elim⟩ : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) noFunctionality
    setupRounds st _ fun i _ =>
    seedGen_noStreamKey prims i

/-- The real seed generation in the stream world is its run in the ordinary world, and the hidden
table does not change. -/
theorem streamWorld_seedGen (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (cache : hs.QueryCache) (table : HiddenCache C) :
    (simulateQ (streamWorld prims D) (realExecution D A setupRounds
      (fun i (_ : Unit) => (setupKeys prims .seedGen i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) x)).run (cache, table) =
      (fun r => (r.1, (r.2, table))) <$> (simulateQ (prims.worldAnswer) (realExecution D A
        setupRounds (fun i (_ : Unit) => (setupKeys prims .seedGen i : PartyM (RoSpec hs C) C E
          RealSpec (Tsig.Keys C))) x)).run cache :=
  streamWorld_run_of_noHidden prims D _ (seedGen_noHidden prims D A x) cache table

end NoStream

/-! ## The seeds of the real seed generation -/

section Consistent

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Outputs that are dealt keys of one dealing never differ. -/
theorem seedsDiffer_of_dealt (D : C.Coalition) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (out : C.Party → Option (Tsig.Keys C))
    (hout : ∀ i, ∀ k ∈ out i, k = dealtKeys parameter seeds pairs i) :
    seedsDiffer D out = false := by
  obtain ⟨hseeds, hpairs⟩ := keysAgree_of_dealt D parameter seeds pairs out hout
  rw [seedsDiffer, decide_eq_false_iff_not]
  rintro ⟨i, j, ki, kj, hi, hj, hki, hkj, hdiff⟩
  rcases hdiff with hpar | ⟨T, hiT, hjT, hT⟩ | ⟨hij, hpair⟩
  · rw [hout i ki hki, hout j kj hkj] at hpar
    exact hpar rfl
  · exact hT (hseeds i j T hi hj hiT hjT ki hki kj hkj)
  · exact hpair (hpairs i j hi hj hij ki hki kj hkj)

/-- The seeds differ after the real seed generation with probability at most `seedGenHashError`.
The proof uses the distance claim of the setup at the distinguisher that reads only the outputs. -/
theorem seedGenConsistent [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
    (prims : Primitives hs C) (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (x : C.Party → Unit) (q : ℕ)
    (hq : IsQueryBounded prims A (fun _ => pure true : Distinguisher hs C A.State (Tsig.Keys C))
      setupRounds q) :
    (Pr{let r ← prims.runWorld (realExecution D A setupRounds
        (fun i (_ : Unit) => (setupKeys prims .seedGen i : PartyM (RoSpec hs C) C E RealSpec
          (Tsig.Keys C))) x)}[seedsDiffer D r.1.2 = true]).toReal ≤ seedGenHashError C q := by
  let f : A.State × (C.Party → Option (Tsig.Keys C)) → Bool := fun r => seedsDiffer D r.2
  have hq' : IsQueryBounded prims A (fun r => pure (f r) : Distinguisher hs C A.State
      (Tsig.Keys C)) setupRounds q := by
    obtain ⟨start, step, final, hsum, hs, hr, -⟩ := hq
    exact ⟨start, step, final, hsum, hs, hr, fun _ => isQueryBoundP_pure _ _ _⟩
  have hd := setupSecurityDistance (C := C) (E := E) prims .seedGen D A x (fun r => pure (f r)) q
    hq'
  have hideal : f <$> (seedGenIdealProjection D <$> setupCommonGame prims .seedGen D A x) =
      (fun _ => false) <$> setupCommonGame prims .seedGen D A x := by
    unfold setupCommonGame
    simp only [map_bind, map_pure]
    refine bind_congr fun st => bind_congr fun s => ?_
    rcases s with ⟨p, s, pr⟩
    refine bind_congr fun e => ?_
    rcases e with ⟨st', em⟩
    congr 1
    refine seedsDiffer_of_dealt D p s pr _ fun i k hk => ?_
    simp only [seedGenIdealProjection] at hk
    split_ifs at hk
    · simp only [Option.mem_def, Option.some.injEq] at hk
      rw [← hk]
    · simp only [Option.mem_def, reduceCtorEq] at hk
  rw [distinguish_pure, distinguish_pure, hideal, accepts_map, accepts_map,
    setupHashError_seedGen] at hd
  simp only [Bool.false_eq_true, prEvent_false, ENNReal.toReal_zero, sub_zero] at hd
  exact (le_abs_self _).trans hd

end Consistent

/-! ## The first bad event after the seed generation -/

section Keep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {σ : Type}

/-- The record of a first bad event is not the seeds. -/
def SeedsFree (first : Option (Stage × StreamState hs C)) : Prop :=
  ∀ world, first ≠ some (.seeds, world)

theorem seedsFree_none : SeedsFree (hs := hs) (C := C) none := fun _ h => by cases h

theorem seedsFree_orElse {a b : Option (Stage × StreamState hs C)} (ha : SeedsFree a)
    (hb : SeedsFree b) : SeedsFree (a <|> b) := by
  cases a with
  | none => exact hb
  | some _ => exact ha

/-- A computation of the game that keeps `SeedsFree` on the record of the first bad event. -/
def KeepsFree {α : Type} (m : FirstM hs C σ α) : Prop :=
  ∀ s world, SeedsFree s.first → ∀ z ∈ support ((m.run s).run world), SeedsFree z.1.2.first

theorem keepsFree_pure {α : Type} (a : α) : KeepsFree (hs := hs) (C := C) (σ := σ) (pure a) := by
  intro s world hs z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

theorem keepsFree_bind {α β : Type} {m : FirstM hs C σ α} {f : α → FirstM hs C σ β}
    (hm : KeepsFree m) (hf : ∀ a, KeepsFree (f a)) : KeepsFree (m >>= f) := by
  intro s world hs z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact hf y.1.1 y.1.2 y.2 (hm s world hs y hy) z hz

theorem keepsFree_get_bind {β : Type} {f : FirstState hs C σ → FirstM hs C σ β}
    (hf : ∀ s, SeedsFree s.first → KeepsFree (f s)) : KeepsFree (get >>= f) := by
  intro s world hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s hs s world hs z hz

theorem keepsFree_lift {α : Type} (x : StateT (StreamState hs C) ProbComp α) :
    KeepsFree (hs := hs) (C := C) (σ := σ) (StateT.lift x) := by
  intro s world hs z hz
  simp only [StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact hs

theorem keepsFree_get : KeepsFree (hs := hs) (C := C) (σ := σ) get := by
  intro s world hs z hz
  simp only [StateT.run_get] at hz
  subst hz
  exact hs

theorem keepsFree_set (s' : FirstState hs C σ) (h : SeedsFree s'.first) :
    KeepsFree (set s' : FirstM hs C σ Unit) := by
  intro s world hs z hz
  simp only [StateT.run_set] at hz
  subst hz
  exact h

theorem keepsFree_modify (f : FirstState hs C σ → FirstState hs C σ)
    (h : ∀ s, SeedsFree s.first → SeedsFree (f s).first) :
    KeepsFree (modify f : FirstM hs C σ Unit) := by
  intro s world hs z hz
  simp only [StateT.run_modify] at hz
  subst hz
  exact h s hs

theorem keepsFree_simulateQ {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (FirstM hs C σ)) (h : ∀ q, KeepsFree (impl q)) {α : Type}
    (oa : OracleComp spec α) : KeepsFree (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact keepsFree_pure _
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact keepsFree_bind (h q) fun y => ih y

end Keep

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [Field E] [Algebra Bit E] in
theorem firstTreeRunOf_keepsFree (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) : KeepsFree (firstTreeRunOf prims D net run ready tree) := by
  unfold firstTreeRunOf
  refine keepsFree_get_bind fun s hs => keepsFree_bind (keepsFree_lift _) fun before =>
    keepsFree_bind (keepsFree_lift _) fun r => ?_
  rcases r with ⟨⟨state, outputs⟩, bad⟩
  refine keepsFree_bind (keepsFree_lift _) fun after => keepsFree_bind (keepsFree_lift _)
    fun v => ?_
  rcases v with ⟨state, ok⟩
  refine keepsFree_set _ ?_
  refine seedsFree_orElse (seedsFree_orElse hs ?_) ?_
  · split_ifs
    · exact seedsFree_none
    · intro w h
      cases h
  · split_ifs
    · intro w h
      cases h
    · exact seedsFree_none

omit [Field E] [Algebra Bit E] in
theorem firstTreeRunsOf_keepsFree (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) : ∀ count, KeepsFree (firstTreeRunsOf prims runLimit D net run ready tree count)
  | 0 => keepsFree_pure _
  | count + 1 => by
    unfold firstTreeRunsOf
    refine keepsFree_get_bind fun s _ => ?_
    split_ifs
    · exact keepsFree_bind (firstTreeRunOf_keepsFree prims D net run ready tree) fun _ =>
        firstTreeRunsOf_keepsFree D net run ready tree count
    · exact keepsFree_pure _

omit [Field E] [Algebra Bit E] in
theorem firstTreeRequestOf_keepsFree (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    KeepsFree (firstTreeRequestOf prims runLimit D net run ready b) := by
  unfold firstTreeRequestOf
  refine keepsFree_bind (firstTreeRunsOf_keepsFree prims runLimit D net run ready _ 1) fun _ =>
    keepsFree_get_bind fun s _ => ?_
  split
  · exact keepsFree_bind (keepsFree_lift _) fun _ => keepsFree_pure _
  · exact keepsFree_pure _

omit [Field E] [Algebra Bit E] in
theorem firstSignRequest_keepsFree (D : C.Coalition) {σ : Type} (i : C.Party)
    (leafIndex : LeafIndex) (request : Tsig.Request C) :
    KeepsFree (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  unfold firstSignRequest
  refine keepsFree_bind (keepsFree_modify _ fun s hs => hs) fun _ =>
    keepsFree_get_bind fun s hs => keepsFree_bind (keepsFree_lift _) fun r =>
      keepsFree_bind (keepsFree_set _ hs) fun _ => keepsFree_pure _

omit [Field E] [Algebra Bit E] in
theorem firstOraclesOf_keepsFree (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
    (request : Tsig.Request C) :
    KeepsFree (firstOraclesOf prims runLimit D net run ready request) := by
  rcases request with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact keepsFree_pure _
  · exact firstTreeRequestOf_keepsFree prims runLimit D net run ready b
  · exact firstSignRequest_keepsFree prims D i e _
  · exact firstSignRequest_keepsFree prims D i e _

omit [Field E] [Algebra Bit E] in
theorem firstSigningOf_keepsFree (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    KeepsFree (firstSigningOf prims runLimit D A run ready) := by
  unfold firstSigningOf
  refine keepsFree_get_bind fun s _ => ?_
  split
  · exact keepsFree_pure _
  · refine keepsFree_bind (keepsFree_simulateQ _ (fun t => ?_) _) fun _ => keepsFree_pure _
    rcases t with t | request | q
    · exact keepsFree_lift _
    · exact firstOraclesOf_keepsFree prims runLimit D A.net run ready request
    · rcases q with _ | state
      · exact keepsFree_bind keepsFree_get fun _ => keepsFree_pure _
      · exact keepsFree_modify _ fun s hs => hs

end Game

/-! ## The hop -/

section Hop

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An event after a continuation that needs the event `q` of the first draw has probability at
most that of `q`. -/
theorem prEvent_bind_le_of_imp {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : β → Prop)
    (q : α → Prop) (h : ∀ a, ¬ q a → ∀ z ∈ support (f a), ¬ p z) :
    Pr{let z ← mx >>= f}[p z] ≤ Pr{let a ← mx}[q a] := by
  refine (prEvent_bind_mono_of_forall_le mx f pure p q fun a => ?_).trans
    (le_of_eq (by rw [bind_pure]))
  by_cases ha : q a
  · exact (prEvent_le_one _).trans (le_of_eq (by simp [ha]))
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ (h a ha)]
    exact bot_le

/-- The first record of `firstRunOf` is the seeds with probability at most `seedGenHashError`, for
each run and each readiness test.
The record of the seeds comes before each run, so no run is read. -/
theorem seedsHopOf (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (run : RunOf hs C A.net.State) (ready : RealState C A.net.State → StreamState hs C → Prop)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q) :
    (Pr{let r ← firstRunOf prims runLimit D A.liftStreams run ready}[
      ∃ world, r.1.first = some (.seeds, world)]).toReal ≤ seedGenHashError C q := by
  have bounded' := (dkgTsigHashBounded_liftStreams_iff circuits settings runLimit A q).2
    ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).1 bounded)
  obtain ⟨start, step, forge, hsum, hstart, hround, -⟩ := bounded'
  have hrounds : setupRounds * step ≤ gameRounds circuits settings runLimit * step :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hcost : ∀ t : (LocalSpec hs C).Domain, prims.Counted t →
      1 ≤ ownCost (hs := RoSpec hs C) t := fun t ht => by
    rcases t with _ | _
    · exact ht.elim
    · exact le_rfl
  have hq : IsQueryBounded prims A.liftStreams.net
      (fun _ => pure true : Distinguisher hs C A.liftStreams.net.State (Tsig.Keys C)) setupRounds
        q :=
    ⟨start, step, 0, by omega, isQueryBoundP_of_queryCostAtMost hstart hcost,
      fun st sent => isQueryBoundP_of_queryCostAtMost (hround st sent) hcost,
      fun _ => isQueryBoundP_pure _ _ _⟩
  have hc := seedGenConsistent (E := E) prims D A.liftStreams.net (fun _ => ()) q hq
  rw [probEvent_runWorld_fst prims _ (fun r : A.liftStreams.net.State × (C.Party → Option
    (Tsig.Keys C)) => seedsDiffer D r.2 = true), StateT.run'_eq, prEvent_map] at hc
  have hprog : (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
      (Tsig.Keys C))) = fun i (_ : Unit) => setupKeys prims .seedGen i := rfl
  unfold firstRunOf
  rw [StateT.run_bind]
  refine (ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_bind_le_of_imp _ _ _
    (fun a => seedsDiffer D a.1.2 = true) ?_)).trans ?_
  · rintro ⟨⟨state, keys⟩, world⟩ hdiffer z hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff] at hz
    obtain ⟨t, ht, hz⟩ := hz
    have hsplit := Vote.voteRound_split_run_map worldRoles D A.liftStreams.net state keys
      (fun k : Tsig.Keys C => prims.hash.voteSeed k.publicParam) (streamWorld prims D) world t ht
    have hflag : (seedState D t.1.1 keys t.1.2).flag = false := by
      simpa [seedState, hsplit] using hdiffer
    simp only [hflag, Bool.false_eq_true, ite_false] at hz
    obtain ⟨y, hy, hz⟩ := hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨x, hx, hy⟩ := hy
    have hruns := firstTreeRunsOf_keepsFree prims runLimit D A.liftStreams.net run ready .top
      runLimit _ _ seedsFree_none x hx
    exact fun ⟨w, hw⟩ =>
      firstSigningOf_keepsFree prims runLimit D A.liftStreams run ready _ _ hruns y hy w hw
  · rw [hprog, streamWorld_seedGen, prEvent_map]
    exact hc

/-- The first bad event of `firstRunWith` is the seeds with probability at most
`seedGenHashError`. -/
theorem seedsHop : SeedsHopW prims K circuits settings runLimit (C := C) (E := E) := by
  intro D A q ready bounded
  unfold firstProbWith firstRunWith
  exact seedsHopOf prims circuits settings runLimit D A q _ ready bounded

end Hop

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end
