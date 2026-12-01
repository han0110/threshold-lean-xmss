module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Bottom

/-!
# The runs of `givenAnswerGame` against the runs of `forgerWorldGame`

`Rel f x y` relates a computation `x` of the signing phase of `givenAnswerGame` to a computation
`y` of the forger in the world. From each state `rs` of the forger whose keys are `emu`, `x` from
the state `keysProj k fl rs` gives in `streamWorld` the image of the run of `y` under `f` and
`keysProj k fl`, and `y` keeps the keys. The log of the setup calls of the forger is dropped.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-! ## The route of the streams on the free copy -/

theorem run_free_hiddenRoute_query (t : (LocalSpec hs C).Domain) (w : StreamState hs C) :
    (simulateQ (streamWorld prims D) (free (hiddenRoute prims.real D t))).run w =
      (streamWorld prims D (.inr t)).run w := by
  rcases t with n | c | ⟨⟨name, key⟩, ρ, idx, position⟩
  · simp [hiddenRoute, free]
  · simp [hiddenRoute, free]
  · by_cases hD : Hidden D name
    · simp [hiddenRoute, free, hD]
    · simp only [hiddenRoute, hD, ↓reduceIte, prims.stream_eq]
      simp [liftStreams, free, streamWorld, hD, onHash, Primitives.localAnswer, Primitives.prgAnswer,
        map_eq_bind_pure_comp, StateT.run_bind]
      rfl

/-- A computation of an emulated operator with the route of the streams has the run of the
computation on the free copy. -/
theorem run_free_hiddenRoute {α : Type} (oa : OracleComp (LocalSpec hs C) α) (w : StreamState hs C) :
    (simulateQ (streamWorld prims D) (free (simulateQ (hiddenRoute prims.real D) oa))).run w =
      (simulateQ (streamWorld prims D) (free oa)).run w := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query, free_bind, free_bind, simulateQ_bind, simulateQ_bind,
      StateT.run_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    have hq : (simulateQ (streamWorld prims D)
        (free (liftM (OracleSpec.query t) : OracleComp (LocalSpec hs C) _))).run w =
        (streamWorld prims D (.inr t)).run w := by simp [free]
    rw [run_free_hiddenRoute_query, hq]
    exact bind_congr fun p => ih p.1 p.2

/-! ## The log of the setup calls is dropped -/

/-- `y` in the world of the forger gives the run of `x`, with the log dropped and the state of the
signing phase kept. -/
def DropRel {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) (y : WorldM hs C α) : Prop :=
  ∀ log st w, (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
      (simulateQ (streamWorld prims D) ((y.run log).run st)).run w =
    (fun p => ((p.1, st), p.2)) <$> (simulateQ (streamWorld prims D) x).run w

variable {prims D}

theorem DropRel.pure {α : Type} (a : α) :
    DropRel prims D (Pure.pure a) (Pure.pure a : WorldM hs C α) := fun log st w => by
  simp

theorem DropRel.bind {α β : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α} {y : WorldM hs C α}
    {f : α → OracleComp (WorldSpec (RoSpec hs C)) β} {g : α → WorldM hs C β}
    (h : DropRel prims D x y) (hfg : ∀ a, DropRel prims D (f a) (g a)) :
    DropRel prims D (x >>= f) (y >>= g) := fun log st w => by
  have e : ∀ z : ((α × CallLog hs) × TsigState C) × StreamState hs C,
      (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
        (simulateQ (streamWorld prims D) (((g z.1.1.1).run z.1.1.2).run z.1.2)).run z.2 =
      (fun p => ((p.1, z.1.2), p.2)) <$> (simulateQ (streamWorld prims D) (f z.1.1.1)).run z.2 :=
    fun z => hfg z.1.1.1 z.1.1.2 z.1.2 z.2
  simp only [StateT.run_bind, simulateQ_bind, map_bind, e]
  have h' := h log st w
  calc _ = ((fun z => ((z.1.1.1, z.1.2), z.2)) <$>
          (simulateQ (streamWorld prims D) ((y.run log).run st)).run w) >>= fun q =>
          (fun p => ((p.1, q.1.2), p.2)) <$> (simulateQ (streamWorld prims D) (f q.1.1)).run q.2 := by
        rw [bind_map_left]
    _ = _ := by rw [h', bind_map_left]

theorem dropRel_adversary {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    DropRel prims D (worldRoles.adversary oa) ((forgerWorldRoles prims).adversary oa) :=
  fun log st w => by
    change (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
      (simulateQ (streamWorld prims D) (((simulateQ (worldAdversaryCall prims) oa).run log).run
        st)).run w = _
    rw [worldAdversaryCall_run, ← fst_observe, simulateQ_map, simulateQ_map, StateT.run_map,
      StateT.run_map, Functor.map_map, Functor.map_map]

theorem dropRel_honest {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    DropRel prims D (worldRoles.honest oa)
      ((forgerWorldRoles prims).honest (simulateQ (hiddenRoute prims.real D) oa)) :=
  fun log st w => by
    change (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
      (simulateQ (streamWorld prims D) (((simulateQ worldHonestCall
        (simulateQ (hiddenRoute prims.real D) oa)).run log).run st)).run w =
      (fun p => ((p.1, st), p.2)) <$> (simulateQ (streamWorld prims D) (free oa)).run w
    rw [worldHonestCall_run, simulateQ_map, StateT.run_map, Functor.map_map,
      run_free_hiddenRoute]

section Network

variable {κ : Type} {G : OracleSpec κ} {E α : Type} (A : Adversary hs C E)

variable (prims D) in
/-- The roles of the game with the adversary of the route. On the computations of `A` they are
`worldRoles`. -/
def gameRoles : Roles (RoSpec hs C) (OracleComp (WorldSpec (RoSpec hs C))) :=
  ⟨(routedRoles prims.real D worldRoles).adversary, worldRoles.honest⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem gameRoles_adversary {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (gameRoles prims D).adversary (liftStreams oa) = worldRoles.adversary (liftStreams oa) :=
  routedRoles_adversary_liftStreams prims.real D worldRoles oa

theorem dropRel_executePhase (fuel : ℕ) (state : A.liftStreams.net.State)
    (program : C.Party → PartyM (RoSpec hs C) C E G α) :
    DropRel prims D (executePhase worldRoles D A.liftStreams.net fuel state program)
      (executePhase (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net fuel
        state program) := by
  rw [← executePhase_liftStreams_roles worldRoles (gameRoles prims D).adversary
    (fun oa => gameRoles_adversary oa) D A]
  exact relate_executePhase (RoM := gameRoles prims D)
    (RoN := routedRoles prims.real D (forgerWorldRoles prims)) (DropRel prims D)
    (fun a => DropRel.pure a) (fun h hf => DropRel.bind h hf) (fun oa => dropRel_adversary _)
    (fun oa => dropRel_honest oa) D A.liftStreams.net fuel state program

theorem dropRel_voteRound (state : A.liftStreams.net.State)
    (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)) :
    DropRel prims D (voteRound worldRoles D A.liftStreams.net state vote)
      (voteRound (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net state
        vote) := by
  rw [← voteRound_liftStreams_roles worldRoles (gameRoles prims D).adversary
    (fun oa => gameRoles_adversary oa) D A]
  exact relate_voteRound (RoM := gameRoles prims D)
    (RoN := routedRoles prims.real D (forgerWorldRoles prims)) (DropRel prims D)
    (fun a => DropRel.pure a) (fun h hf => DropRel.bind h hf) (fun oa => dropRel_adversary _)
    (fun oa => dropRel_honest oa) D A.liftStreams.net state vote

end Network

/-! ## The relation -/

section Rel

variable {σ : Type}

/-- The state of `givenAnswerGame` for the state `rs` of the forger. The keys of the dealer `k`
take the place of the keys of the emulated operators, and the flag is `fl` or the flag of `rs`. -/
def keysProj (k : C.Party → Tsig.Keys C) (fl : Bool) (rs : RealState C σ) : RealState C σ :=
  { rs with
    operators := fun i => ⟨(rs.operators i).keys.map fun _ => k i, (rs.operators i).top,
      (rs.operators i).bottom⟩
    flag := fl || rs.flag }

/-- The keys of the operators are `emu`. -/
def KeysInv (emu : C.Party → Option (Tsig.Keys C)) (rs : RealState C σ) : Prop :=
  ∀ i, (rs.operators i).keys = emu i

variable (prims D)

/-- The run of a computation of the signing phase of `givenAnswerGame`. -/
def semGL {α : Type} (x : StateT (TsigState C) (WorldRealM hs C σ) α) (st : TsigState C)
    (rs : RealState C σ) (w : StreamState hs C) :=
  (simulateQ (streamWorld prims D) ((x.run st).run rs)).run w

/-- The run of a computation of the forger in the world. -/
def semFW {α : Type} (y : RealM C σ (WorldM hs C) α) (rs : RealState C σ) (log : CallLog hs)
    (st : TsigState C) (w : StreamState hs C) :=
  (simulateQ (streamWorld prims D) (((y.run rs).run log).run st)).run w

variable (k : C.Party → Tsig.Keys C) (fl : Bool) (emu : C.Party → Option (Tsig.Keys C))

/-- `x` gives the image of the run of `y` under `f` and `keysProj k fl`, and `y` keeps the
keys. -/
def Rel {α β : Type} (f : β → α) (x : StateT (TsigState C) (WorldRealM hs C σ) α)
    (y : RealM C σ (WorldM hs C) β) : Prop :=
  ∀ rs log st w, KeysInv emu rs →
    semGL prims D x st (keysProj k fl rs) w =ᵈ
      (fun z => (((f z.1.1.1.1, z.1.2), keysProj k fl z.1.1.1.2), z.2)) <$>
        semFW prims D y rs log st w ∧
    ∀ z ∈ support (semFW prims D y rs log st w), KeysInv emu z.1.1.1.2

/-- `Rel` for a computation of the runs of the trees. -/
def Rel1 {α : Type} (x : WorldRealM hs C σ α) (y : RealM C σ (WorldM hs C) α) : Prop :=
  Rel prims D k fl emu id (StateT.lift x) y

variable {prims D k fl emu}

theorem semGL_bind {α β : Type} (x : StateT (TsigState C) (WorldRealM hs C σ) α)
    (g : α → StateT (TsigState C) (WorldRealM hs C σ) β) (st : TsigState C) (rs : RealState C σ)
    (w : StreamState hs C) :
    semGL prims D (x >>= g) st rs w =
      semGL prims D x st rs w >>= fun p => semGL prims D (g p.1.1.1) p.1.1.2 p.1.2 p.2 := by
  simp [semGL, StateT.run_bind, simulateQ_bind]

theorem semFW_bind {α β : Type} (y : RealM C σ (WorldM hs C) α) (g : α → RealM C σ (WorldM hs C) β)
    (rs : RealState C σ) (log : CallLog hs) (st : TsigState C) (w : StreamState hs C) :
    semFW prims D (y >>= g) rs log st w =
      semFW prims D y rs log st w >>= fun z =>
        semFW prims D (g z.1.1.1.1) z.1.1.1.2 z.1.1.2 z.1.2 z.2 := by
  simp [semFW, StateT.run_bind, simulateQ_bind]

theorem Rel.pure {α : Type} (a : α) :
    Rel prims D k fl emu id (Pure.pure a : StateT (TsigState C) (WorldRealM hs C σ) α)
      (Pure.pure a) := by
  intro rs log st w hrs
  refine ⟨?_, ?_⟩
  · simp [semGL, semFW]
  · intro z hz
    simp only [semFW, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hrs

theorem Rel.bind {α β γ δ : Type} {f : β → α} {g : δ → γ}
    {x : StateT (TsigState C) (WorldRealM hs C σ) α} {y : RealM C σ (WorldM hs C) β}
    {kx : α → StateT (TsigState C) (WorldRealM hs C σ) γ} {ky : β → RealM C σ (WorldM hs C) δ}
    (h : Rel prims D k fl emu f x y) (hk : ∀ b, Rel prims D k fl emu g (kx (f b)) (ky b)) :
    Rel prims D k fl emu g (x >>= kx) (y >>= ky) := by
  intro rs log st w hrs
  obtain ⟨h1, h2⟩ := h rs log st w hrs
  refine ⟨?_, ?_⟩
  · rw [semGL_bind, semFW_bind, map_bind]
    refine (h1.bind_left _).trans ?_
    rw [bind_map_left]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz =>
      (hk z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2 (h2 z hz)).1
  · intro z hz
    rw [semFW_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact (hk p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 (h2 p hp)).2 z hz

theorem Rel.get_bind {α β : Type} {g : β → α}
    {kx : RealState C σ → StateT (TsigState C) (WorldRealM hs C σ) α}
    {ky : RealState C σ → RealM C σ (WorldM hs C) β}
    (hk : ∀ s, KeysInv emu s → Rel prims D k fl emu g (kx (keysProj k fl s)) (ky s)) :
    Rel prims D k fl emu g (StateT.lift (get : WorldRealM hs C σ (RealState C σ)) >>= kx)
      (get >>= ky) := by
  intro rs log st w hrs
  have eL : semGL prims D (StateT.lift (get : WorldRealM hs C σ (RealState C σ)) >>= kx) st
      (keysProj k fl rs) w = semGL prims D (kx (keysProj k fl rs)) st (keysProj k fl rs) w := by
    simp [semGL, StateT.run_bind, StateT.run_lift]
  have eR : semFW prims D ((get : RealM C σ (WorldM hs C) (RealState C σ)) >>= ky) rs log st w =
      semFW prims D (ky rs) rs log st w := by
    simp [semFW, StateT.run_bind]
  rw [eL, eR]
  exact hk rs hrs rs log st w hrs

theorem Rel.set {a b : RealState C σ} (hab : keysProj k fl b = a) (hb : KeysInv emu b) :
    Rel prims D k fl emu id (StateT.lift (set a : WorldRealM hs C σ PUnit))
      (set b : RealM C σ (WorldM hs C) PUnit) := by
  intro rs log st w hrs
  refine ⟨?_, ?_⟩
  · subst hab
    simp [semGL, semFW, StateT.run_lift]
  · intro z hz
    simp only [semFW, StateT.run_set, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hb

theorem Rel.liftW {α : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α} {y : WorldM hs C α}
    (h : DropRel prims D x y) :
    Rel prims D k fl emu id
      (StateT.lift (StateT.lift x) : StateT (TsigState C) (WorldRealM hs C σ) α)
      (StateT.lift y : RealM C σ (WorldM hs C) α) := by
  intro rs log st w hrs
  refine ⟨?_, ?_⟩
  · have eL : semGL prims D (StateT.lift (StateT.lift x) :
        StateT (TsigState C) (WorldRealM hs C σ) α) st (keysProj k fl rs) w =
        (fun q => ((q.1, keysProj k fl rs), q.2)) <$> ((fun p => ((p.1, st), p.2)) <$>
          (simulateQ (streamWorld prims D) x).run w) := by
      simp [semGL, StateT.run_lift, Functor.map_map]
    have eR : semFW prims D (StateT.lift y : RealM C σ (WorldM hs C) α) rs log st w =
        (fun z => ((((z.1.1.1, rs), z.1.1.2), z.1.2), z.2)) <$>
          (simulateQ (streamWorld prims D) ((y.run log).run st)).run w := by
      simp [semFW, StateT.run_lift]
    rw [eL, eR, ← h log st w, Functor.map_map, Functor.map_map]
    exact EvalDistEq.refl _
  · intro z hz
    simp only [semFW, StateT.run_lift, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, -, hz⟩ := hz
    simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hrs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem stLift_bind {α β : Type} (x : WorldRealM hs C σ α) (g : α → WorldRealM hs C σ β) :
    (StateT.lift (x >>= g) : StateT (TsigState C) (WorldRealM hs C σ) β) =
      StateT.lift x >>= fun a => StateT.lift (g a) := by
  ext s
  simp [StateT.run_lift]

theorem Rel1.bind {α β : Type} {x : WorldRealM hs C σ α} {y : RealM C σ (WorldM hs C) α}
    {kx : α → WorldRealM hs C σ β} {ky : α → RealM C σ (WorldM hs C) β}
    (h : Rel1 prims D k fl emu x y) (hk : ∀ a, Rel1 prims D k fl emu (kx a) (ky a)) :
    Rel1 prims D k fl emu (x >>= kx) (y >>= ky) := by
  unfold Rel1
  rw [stLift_bind]
  exact Rel.bind h hk

theorem Rel1.pure {α : Type} (a : α) :
    Rel1 prims D k fl emu (Pure.pure a : WorldRealM hs C σ α) (Pure.pure a) := by
  unfold Rel1
  rw [show (StateT.lift (Pure.pure a : WorldRealM hs C σ α) :
      StateT (TsigState C) (WorldRealM hs C σ) α) = Pure.pure a by ext s; simp [StateT.run_lift]]
  exact Rel.pure a

theorem Rel1.get_bind {α : Type} {kx : RealState C σ → WorldRealM hs C σ α}
    {ky : RealState C σ → RealM C σ (WorldM hs C) α}
    (hk : ∀ s, KeysInv emu s → Rel1 prims D k fl emu (kx (keysProj k fl s)) (ky s)) :
    Rel1 prims D k fl emu (get >>= kx) (get >>= ky) := by
  unfold Rel1
  rw [stLift_bind]
  exact Rel.get_bind hk

theorem Rel1.set {a b : RealState C σ} (hab : keysProj k fl b = a) (hb : KeysInv emu b) :
    Rel1 prims D k fl emu (set a : WorldRealM hs C σ PUnit) (set b : RealM C σ (WorldM hs C) PUnit) :=
  Rel.set hab hb

theorem Rel1.ite {α : Type} {p q : Prop} (hpq : p ↔ q) {x₁ x₂ : WorldRealM hs C σ α}
    {y₁ y₂ : RealM C σ (WorldM hs C) α}
    (h₁ : Rel1 prims D k fl emu x₁ y₁) (h₂ : Rel1 prims D k fl emu x₂ y₂) :
    Rel1 prims D k fl emu (if p then x₁ else x₂) (if q then y₁ else y₂) := by
  by_cases hp : p
  · simpa only [hp, hpq.1 hp, ite_true] using h₁
  · have hq : ¬q := fun hq => hp (hpq.2 hq)
    simpa only [hp, hq, ite_false] using h₂

theorem Rel.liftT {α : Type} (z : StateT (TsigState C) (OracleComp (WorldSpec (RoSpec hs C))) α) :
    Rel prims D k fl emu id
      (StateT.mk fun st => StateT.lift (z.run st) : StateT (TsigState C) (WorldRealM hs C σ) α)
      (StateT.lift (StateT.lift z) : RealM C σ (WorldM hs C) α) := by
  intro rs log st w hrs
  refine ⟨?_, ?_⟩
  · simp [semGL, semFW, StateT.run_lift, Functor.map_map]
  · intro z hz
    simp [semFW, StateT.run_lift] at hz
    obtain ⟨_, _, _, _, -, rfl⟩ := hz
    exact hrs

theorem Rel.modify {f g : RealState C σ → RealState C σ}
    (hfg : ∀ s, KeysInv emu s → keysProj k fl (g s) = f (keysProj k fl s) ∧ KeysInv emu (g s)) :
    Rel prims D k fl emu id (StateT.lift (modify f : WorldRealM hs C σ PUnit))
      (modify g : RealM C σ (WorldM hs C) PUnit) := by
  intro rs log st w hrs
  refine ⟨?_, ?_⟩
  · simp [semGL, semFW, StateT.run_lift, (hfg rs hrs).1]
  · intro z hz
    simp only [semFW, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact (hfg rs hrs).2

theorem Rel.simulateQ_comp {κ κ' : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    {implL : QueryImpl spec' (StateT (TsigState C) (WorldRealM hs C σ))}
    {ψ : QueryImpl spec (OracleComp spec')} {implR : QueryImpl spec (RealM C σ (WorldM hs C))}
    (h : ∀ t, Rel prims D k fl emu id (_root_.simulateQ implL (ψ t)) (implR t)) {α : Type}
    (oa : OracleComp spec α) :
    Rel prims D k fl emu id (_root_.simulateQ implL (_root_.simulateQ ψ oa))
      (_root_.simulateQ implR oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using Rel.pure a
  | query_bind t k' ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_bind]
    exact (h t).bind ih

theorem Rel.tget_bind {α β : Type} {g : β → α}
    {kx : TsigState C → StateT (TsigState C) (WorldRealM hs C σ) α}
    {ky : TsigState C → RealM C σ (WorldM hs C) β}
    (hk : ∀ st, Rel prims D k fl emu g (kx st) (ky st)) :
    Rel prims D k fl emu g (get >>= kx)
      ((StateT.lift (StateT.lift get) : RealM C σ (WorldM hs C) (TsigState C)) >>= ky) := by
  intro rs log st w hrs
  have eL : semGL prims D (get >>= kx) st (keysProj k fl rs) w =
      semGL prims D (kx st) st (keysProj k fl rs) w := by
    simp [semGL, StateT.run_bind]
  have eR : semFW prims D ((StateT.lift (StateT.lift get) : RealM C σ (WorldM hs C) (TsigState C))
      >>= ky) rs log st w = semFW prims D (ky st) rs log st w := by
    simp [semFW, StateT.run_bind, StateT.run_lift]
  rw [eL, eR]
  exact hk st rs log st w hrs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem simulateQ_query_eq {κ : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m]
    [LawfulMonad m] (I : QueryImpl spec m) (t : spec.Domain) :
    simulateQ I (query (spec := spec) t : OracleComp spec _) = I t := by
  simp

theorem rel1_read : Rel1 prims D k fl emu ((fun x => x.adversary) <$>
      (get : WorldRealM hs C σ (RealState C σ)))
    ((fun x => x.adversary) <$> (get : RealM C σ (WorldM hs C) (RealState C σ))) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact Rel1.get_bind fun s _ => Rel1.pure _

end Rel

/-! ## The runs of the trees -/

section Runs

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ) (A : Adversary hs C E) {σ : Type}
  {k : C.Party → Tsig.Keys C} {fl : Bool} {emu : C.Party → Option (Tsig.Keys C)}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem forgerWorldRoles_hmap {β γ : Type} (g : β → γ)
    (oa : OracleComp (unifSpec + StreamWorld hs C) β) :
    (forgerWorldRoles prims).honest (g <$> oa) = g <$> (forgerWorldRoles prims).honest oa := by
  simp only [forgerWorldRoles, simulateQ_map]

theorem rel1_emulatedRun (openings : List (List (List Bit))) (randomizer : Randomizer)
    (tree : Tree) :
    Rel1 prims D k fl emu
      (worldEmulatedRun prims K circuits settings D A.liftStreams.net emu openings randomizer tree)
      (emulatedRun (prgHash prims.real) K circuits settings D
        (routedRoles prims.real D (forgerWorldRoles prims)) A.liftStreams.net openings randomizer
        tree) := by
  unfold worldEmulatedRun emulatedRun
  refine Rel1.get_bind fun s hs => ?_
  have hkeys : (fun i => (s.operators i).keys) = emu := funext hs
  have hop : ∀ i, s.operators i = ⟨emu i, (s.operators i).top, (s.operators i).bottom⟩ :=
    fun i => by rw [← hs i]
  refine Rel1.bind (Rel.liftW ?_) fun p => ?_
  · simp only [hkeys]
    have hprog : (fun i => emulatedProgram (prgHash prims.real) K circuits settings
        (shiftedBuildingBlocks (prgHash prims.real) K circuits settings D (gameParam D emu)
          (gameSeeds D emu) openings) randomizer i (s.operators i) tree) =
        fun i => emulatedProgram prims.hash K circuits settings
          (shiftedBuildingBlocks prims.hash K circuits settings D (gameParam D emu)
            (gameSeeds D emu) openings) randomizer i
          ⟨emu i, (s.operators i).top, (s.operators i).bottom⟩ tree :=
      funext fun i => by rw [← hop i]
    rw [hprog]
    exact dropRel_executePhase A _ _ _
  · obtain ⟨state, outputs⟩ := p
    refine Rel1.bind (Rel.liftW (dropRel_voteRound A _ _)) fun v => ?_
    refine Rel1.set ?_ ?_
    · cases tree <;> simp [keysProj, afterRun, OperatorState.keep, Bool.or_assoc]
    · intro i
      cases tree <;> exact hs i

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem runs_lt_of_mayRun {s : RealState C σ} {tree : Tree} (h : mayRun runLimit D s tree) :
    s.runs tree < runLimit := by
  cases tree with
  | top => exact h.1
  | bottom b => exact h.2.1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step of `secRunsC` whose run is `run` while the tree has fewer than `runLimit` runs. -/
theorem secRunsC_succ (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) (answer : Option (Tsig.BottomTree × Digest)) (count : ℕ)
    (run : WorldRealM hs C net.State Unit)
    (hrun : ∀ s : RealState C net.State, s.runs tree < runLimit →
      (secRunC prims K circuits settings D ⟨true, fun _ => runLimit⟩ net dealer emu tree
        answer).run s = run.run s) :
    secRunsC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ net dealer emu tree
        answer (count + 1) =
      get >>= fun s => if mayRun runLimit D s tree then
        (run >>= fun _ => secRunsC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩
          net dealer emu tree answer count) else pure () := by
  ext rs
  simp only [secRunsC, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with h
  · rw [StateT.run_bind, StateT.run_bind, hrun rs (runs_lt_of_mayRun (D := D) (runLimit := runLimit) h)]
  · rfl

theorem rel1_secRuns (dealer : Dealt C (OracleComp (LocalSpec hs C))) (tree : Tree)
    (answer : Option (Tsig.BottomTree × Digest)) (openings : List (List (List Bit)))
    (randomizer : Randomizer)
    (hrun : ∀ s : RealState C A.liftStreams.net.State, s.runs tree < runLimit →
      (secRunC prims K circuits settings D ⟨true, fun _ => runLimit⟩ A.liftStreams.net dealer emu
        tree answer).run s =
        (worldEmulatedRun prims K circuits settings D A.liftStreams.net emu openings randomizer
          tree).run s) :
    ∀ count, Rel1 prims D k fl emu
      (secRunsC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A.liftStreams.net
        dealer emu tree answer count)
      (emulatedRuns (prgHash prims.real) K circuits settings D
        (routedRoles prims.real D (forgerWorldRoles prims)) runLimit A.liftStreams.net openings
        randomizer tree count)
  | 0 => Rel1.pure ()
  | count + 1 => by
    rw [secRunsC_succ K circuits settings runLimit A.liftStreams.net dealer emu tree answer
      count _ hrun]
    simp only [ThresholdLeanXmss.Dkg.emulatedRuns]
    refine Rel1.get_bind fun s _ => Rel1.ite Iff.rfl ?_ (Rel1.pure ())
    exact Rel1.bind (rel1_emulatedRun K circuits settings A openings randomizer tree) fun _ =>
      rel1_secRuns dealer tree answer openings randomizer hrun count

/-! ## The signing phase -/

omit [Field E] [Algebra Bit E] in
theorem rel_tsig (dealer : Dealt C (OracleComp (LocalSpec hs C))) (q : Tsig.Request C) :
    Rel prims D k fl emu id
      (signLift (tsigOracles prims.hash.toHash dealer q) :
        StateT (TsigState C) (WorldRealM hs C σ) _)
      (StateT.lift (worldTsig prims (Dealt.map (fun oa => free oa) dealer) q) :
        RealM C σ (WorldM hs C) _) := by
  have e : (signLift (tsigOracles prims.hash.toHash dealer q) :
      StateT (TsigState C) (WorldRealM hs C σ) _) =
      StateT.mk fun st => StateT.lift ((tsigOracles (worldHash prims)
        (Dealt.map (fun oa => free oa) dealer) q).run st) := by
    refine StateT.ext fun st => ?_
    rw [StateT.run_mk]
    exact congrArg StateT.lift (tsigOracles_map_monad (fun oa => free oa) (fun b => free_pure b)
      (fun x f => free_bind x f) prims.hash.toHash dealer q st)
  rw [e]
  exact Rel.liftT _

omit [Field E] [Algebra Bit E] in
theorem rel_signRequest (dealer : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party)
    (e : LeafIndex) (q : Tsig.Request C) :
    Rel prims D k fl emu id (secSignRequest prims (σ := σ) dealer i e q)
      (emulatedSignRequestW prims (Dealt.map (fun oa => free oa) dealer) i e q) := by
  unfold secSignRequest emulatedSignRequestW
  refine Rel.bind (Rel.modify fun s hs => ⟨rfl, hs⟩) fun _ => ?_
  refine Rel.get_bind fun s hs => ?_
  simp only [keysProj]
  cases (s.operators i).keys <;> cases (s.operators i).top <;>
    cases (s.operators i).bottom (Tsig.treeOf e) <;>
    simp only [Option.map] <;> first | exact Rel.pure _ | exact rel_tsig dealer q

theorem rel_treeRequest (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Rel prims D k fl emu id
      (secTreeRequestC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩
        A.liftStreams.net emu dealer b)
      (emulatedTreeRequestW prims K circuits settings runLimit D
        (Dealt.map (fun oa => free oa) dealer) A.liftStreams.net b) := by
  unfold secTreeRequestC emulatedTreeRequestW
  simp only [emulatedRuns_hidden prims.real D K circuits settings runLimit (forgerWorldRoles prims)
    (forgerWorldRoles_hmap (prims := prims)) A]
  refine Rel.bind (rel_tsig dealer (.tree b)) fun answer => ?_
  rcases answer with _ | ⟨bt, ρ⟩
  · simp only [id, Option.isSome_none, Bool.false_eq_true, Bool.true_eq_false, or_self,
      ↓reduceIte]
    exact Rel.get_bind fun s _ => by
      rw [show heldBottom D (keysProj k fl s).operators b = heldBottom D s.operators b from rfl]
      rcases heldBottom D s.operators b with _ | tree <;> exact Rel.pure _
  · have hruns := rel1_secRuns (prims := prims) (D := D) (k := k) (fl := fl) (emu := emu) K
      circuits settings runLimit A dealer (.bottom b) (some (bt, ρ)) (bottomLeak settings b bt ρ)
      bt.topSignature.randomizer (fun s h => by simp [secRunC, StateT.run_bind, h]) 1
    simp only [id, Option.isSome_some]
    exact Rel.bind hruns fun _ => Rel.get_bind fun s _ => by
      rw [show heldBottom D (keysProj k fl s).operators b = heldBottom D s.operators b from rfl]
      rcases heldBottom D s.operators b with _ | tree <;> exact Rel.pure _

end Runs

/-! ## The rest of the two games -/

section Rest

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

omit [Field E] [Algebra Bit E] in
theorem dropRel_adversaryCall (t : (LocalSpec hs C).Domain) :
    DropRel prims D (worldRoles.adversary (OracleComp.lift (OracleSpec.query t)))
      (worldAdversaryCall prims t) := by
  have h := dropRel_adversary (prims := prims) (D := D)
    (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))
  simpa [forgerWorldRoles] using h

omit [Field E] [Algebra Bit E] in
theorem dropRel_toWorld {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) :
    DropRel prims D x (toWorld x) := fun log st w => by
  simp [toWorld, StateT.run_lift, Functor.map_map]

variable (prims D) in
/-- The oracles of the signing phase of `givenAnswerGame`. -/
def answerOracles (emu : C.Party → Option (Tsig.Keys C)) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl (LocalSpec hs C + (Tsig.OperatorSpec C + StateSpec net.State))
      (StateT (TsigState C) (WorldRealM hs C net.State)) :=
  let forger : QueryImpl (LocalSpec hs C) (StateT (TsigState C) (WorldRealM hs C net.State)) :=
    fun t => StateT.lift (StateT.lift
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
  let cell : QueryImpl (StateSpec net.State) (StateT (TsigState C) (WorldRealM hs C net.State)) :=
    fun q => match q with
    | .read => StateT.lift ((·.adversary) <$> (get : WorldRealM hs C net.State _))
    | .write state =>
        StateT.lift (modify fun s : RealState C net.State => { s with adversary := state })
  HAdd.hAdd forger (HAdd.hAdd (secOraclesC prims K circuits settings runLimit D
    ⟨true, fun _ => runLimit⟩ net emu dealer) cell)

variable (prims D) in
/-- The rest of `givenAnswerGame` after the vote of the seed generation, on the state of the
signing game. -/
def answerRest (emu : C.Party → Option (Tsig.Keys C)) (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    StateT (TsigState C) (WorldRealM hs C A.net.State) Bool := do
  StateT.lift (secRunsC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A.net dealer
    emu .top none runLimit)
  let s ← StateT.lift (get : WorldRealM hs C A.net.State _)
  match topHolder D s with
  | none => pure false
  | some _ => do
    let forgery ← simulateQ (answerOracles prims D K circuits settings runLimit emu A.net dealer)
      (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)
    let st ← get
    StateT.lift (realLift (forgeryWins prims.hash.toHash dealer st forgery))

variable (prims D) in
/-- The rest of `forgerWorldGame` after the vote of the seed generation, with the win test inside
and no win with no top holder. -/
def forgerRest (A : Adversary hs C E) (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) :
    RealM C A.liftStreams.net.State (WorldM hs C) Bool := do
  emulatedRuns (hiddenHash prims.real D) K circuits settings D (forgerWorldRoles prims) runLimit
    A.liftStreams.net (topLeak settings dealt.top) ⟨0, 0⟩ .top runLimit
  let s ← get
  match topHolder D s with
  | none => pure false
  | some _ => do
    let forgery ← simulateQ (forgeOraclesW prims K circuits settings runLimit D dealt
      A.liftStreams.net) (A.forge ⟨⟨dealt.top.root, dealt.publicParam⟩, dealt.top⟩)
    let st ← (StateT.lift (StateT.lift get) : RealM C A.liftStreams.net.State (WorldM hs C) (TsigState C))
    StateT.lift (toWorld (forgeryWins (worldHash prims) dealt st forgery))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem topHolder_keysProj {σ : Type} (k : C.Party → Tsig.Keys C) (fl : Bool)
    (s : RealState C σ) :
    (topHolder D (keysProj k fl s)).isSome = (topHolder D s).isSome := by
  unfold topHolder keysProj
  dsimp only
  split <;> rename_i h
  · rename_i i
    have h' : C.parties.find? (fun i => i ∉ D.1 ∧ (s.operators i).top.isSome) = some i := h
    rw [h']
    dsimp only
    cases (s.operators i).keys <;> cases (s.operators i).top <;> cases s.topOutput i <;> rfl
  · have h' : C.parties.find? (fun i => i ∉ D.1 ∧ (s.operators i).top.isSome) = none := h
    rw [h']

theorem rel_answerRest (A : Adversary hs C E) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    {k : C.Party → Tsig.Keys C} {fl : Bool} {emu : C.Party → Option (Tsig.Keys C)} :
    Rel prims D k fl emu id (answerRest prims D K circuits settings runLimit emu A.liftStreams dealer)
      (forgerRest prims D K circuits settings runLimit A (Dealt.map (fun oa => free oa) dealer)) := by
  unfold answerRest forgerRest
  simp only [emulatedRuns_hidden prims.real D K circuits settings runLimit (forgerWorldRoles prims)
    (forgerWorldRoles_hmap (prims := prims)) A]
  have hruns := rel1_secRuns (prims := prims) (D := D) (k := k) (fl := fl) (emu := emu) K circuits
    settings runLimit A dealer .top none (topLeak settings dealer.top) ⟨0, 0⟩
    (fun s h => by simp [secRunC, StateT.run_bind, h]) runLimit
  refine Rel.bind hruns fun _ => Rel.get_bind fun s _ => ?_
  have hh := topHolder_keysProj (D := D) k fl s
  cases h : topHolder D s <;> cases h' : topHolder D (keysProj k fl s) <;>
    simp only [h, h', Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      Bool.true_eq_false] at hh
  · exact Rel.pure false
  · dsimp only
    refine Rel.bind (Rel.simulateQ_comp (fun t => ?_) _) fun forgery => ?_
    · rcases t with (n | x) | (q | q)
      · dsimp only
        erw [simulateQ_query_eq]
        exact Rel.liftW (dropRel_adversaryCall (.inl n))
      · dsimp only
        erw [simulateQ_query_eq]
        exact Rel.liftW (dropRel_adversaryCall (.inr (.inl x)))
      · dsimp only
        erw [simulateQ_query_eq]
        rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact Rel.pure _
        · exact rel_treeRequest K circuits settings runLimit A dealer b
        · exact rel_signRequest dealer i e _
        · exact rel_signRequest dealer i e _
      · dsimp only
        erw [simulateQ_query_eq]
        rcases q with _ | state
        · exact rel1_read
        · exact Rel.modify fun s hs => ⟨rfl, hs⟩
    refine Rel.tget_bind fun st => ?_
    have hwin : (StateT.lift (realLift (forgeryWins prims.hash.toHash dealer st forgery)) :
        StateT (TsigState C) (WorldRealM hs C A.liftStreams.net.State) Bool) =
        StateT.lift (StateT.lift (forgeryWins (worldHash prims) (Dealt.map (fun oa => free oa) dealer)
          st forgery)) :=
      congrArg (fun x => StateT.lift (StateT.lift x))
        (forgeryWins_map_monad (fun oa => free oa) (fun b => free_pure b)
          (fun x f => free_bind x f) prims.hash.toHash dealer st forgery)
    simp only [id]
    rw [hwin]
    exact Rel.liftW (dropRel_toWorld _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem secRestC_eq (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    secRestC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A dealer emu = (do
      let s ← get
      let (state, ok) ← StateT.lift (voteRound worldRoles D A.net s.adversary fun i =>
        ((s.operators i).keys).map fun k => prims.hash.voteSeed k.publicParam)
      set (votedStart D s state ok)
      Prod.fst <$> (answerRest prims D K circuits settings runLimit (committed ok emu) A dealer).run
        (tsigStart D.1)) := by
  unfold secRestC
  refine bind_congr fun s => bind_congr fun v => ?_
  obtain ⟨state, ok⟩ := v
  refine bind_congr fun _ => ?_
  unfold secSigningC answerRest answerOracles
  simp only [StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun s => ?_
  rcases h : topHolder D s with _ | holder
  · simp
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, map_bind, pure_bind, map_pure,
      bind_pure]
    congr
    funext q
    cases q <;> rfl

end Rest

end ThresholdLeanXmssSecurity.DkgSecurityProof
