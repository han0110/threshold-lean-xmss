module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Split
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Monitor.Erase

/-!
# The ghost calls of the dealer change no law

A free computation with calls of `H` off the setup cells commutes in `loggedWorld` with each call
that is no programming call (`CommW`). So such a computation whose result is unused can be
dropped, with one law of the result and of the state of the game. `ghostErase` proves
`GhostErase`, and `SharedRefDealer` follows from `PassCleanOutput` and `GhostCouple`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_pure)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-! ## Free calls of the dealer commute -/

section Commute

variable (D : C.Coalition)

/-- A computation with calls of `H` off the setup cells on the free copy in `loggedWorld`. -/
def monitorRun {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) :
    StateT (LogState hs C) ProbComp γ :=
  simulateQ (loggedWorld prims D) (free oa)

/-- Each free computation with calls of `H` off the setup cells commutes with `X` in
`loggedWorld`. -/
def CommW {α : Type} (X : StateT (LogState hs C) ProbComp α) : Prop :=
  ∀ (γ : Type) (oa : OracleComp (LocalSpec hs C) γ), OnlySign prims oa →
    Commutes (monitorRun prims D oa) X

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A log that a call of the monitor does not extend keeps the commutation. -/
theorem commutes_withLog {κ : Type} {spec : OracleSpec κ} {W L : Type}
    (impl : QueryImpl spec (StateT W ProbComp)) (cells : κ → List L) {t t' : κ}
    (h : Commutes (impl t) (impl t')) (ht : cells t = []) :
    Commutes (withLog impl cells t) (withLog impl cells t') := fun st => by
  have e₁ : (do let a ← withLog impl cells t; let b ← withLog impl cells t'; pure (a, b)).run st =
      (fun r => (r.1, (r.2, st.2 ++ cells t'))) <$>
        (do let a ← impl t; let b ← impl t'; pure (a, b)).run st.1 := by
    simp [withLog, ht, StateT.run_bind, map_bind, bind_map_left]
  have e₂ : (do let b ← withLog impl cells t'; let a ← withLog impl cells t; pure (a, b)).run st =
      (fun r => (r.1, (r.2, st.2 ++ cells t'))) <$>
        (do let b ← impl t'; let a ← impl t; pure (a, b)).run st.1 := by
    simp [withLog, ht, StateT.run_bind, map_bind, bind_map_left]
  rw [e₁, e₂]
  exact (h st.1).map _

/-- In `loggedWorld` a call of the monitor commutes with each call that is no programming call. -/
theorem monitorCommutes_logged : MonitorCommutes prims (loggedWorld prims D) := fun t t' ht ht' => by
  have hc : countedCells t = [] := by
    rcases t with t | t
    · exact ht.elim
    · rfl
  exact commutes_withLog (streamWorld prims D) countedCells
    (monitorCommutes_stream prims D t t' ht ht') hc

theorem commW_pure {α : Type} (a : α) : CommW prims D (pure a : StateT (LogState hs C) ProbComp α) :=
  fun _ _ _ => commutes_pure _ a

theorem CommW.bind {α β : Type} {X : StateT (LogState hs C) ProbComp α}
    {f : α → StateT (LogState hs C) ProbComp β}
    (hX : CommW prims D X) (hf : ∀ a, CommW prims D (f a)) : CommW prims D (X >>= f) :=
  fun γ oa h => (hX γ oa h).bind_right fun a => hf a γ oa h

/-- A computation of the world with no programming call. -/
theorem commW_world {α : Type} (ob : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hob : AllQueriesSatisfy ob fun t => ¬ WorldProgramQuery t) :
    CommW prims D (simulateQ (loggedWorld prims D) ob) :=
  fun _ _ h => commutes_monitor_simulateQ (monitorCommutes_logged prims D) _
    (GameCount.allQueries_free prims h) ob hob

/-- A read of a function of the state that each call of the monitor keeps. -/
theorem commW_read {β : Type} (f : LogState hs C → β)
    (hf : ∀ {γ : Type} (oa : OracleComp (LocalSpec hs C) γ), OnlySign prims oa → ∀ w,
      ∀ z ∈ support ((monitorRun prims D oa).run w), f z.2 = f w) :
    CommW prims D (f <$> (get : StateT (LogState hs C) ProbComp (LogState hs C))) :=
  fun _ oa h w => by
  simp only [StateT.run_bind, StateT.run_map, StateT.run_get, map_pure, pure_bind, bind_pure_comp,
    Functor.map_map]
  refine EvalDistEq.of_eq ?_
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support _ fun z hz => by simp [hf oa h w z hz]

/-! ### What a call of the monitor keeps -/

/-- A computation with calls of `H` off the setup cells keeps each setup cell. -/
theorem localRun_keeps_setup {γ : Type} (oa : OracleComp (LocalSpec hs C) γ)
    (h : OnlySign prims oa) :
    ∀ c, ∀ z ∈ support ((simulateQ prims.localAnswer oa).run c), ∀ q,
      z.2 (prims.setupCell q) = c (prims.setupCell q) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c z hz q
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | query_bind t k ih =>
    rw [onlySign_iff, allQueriesSatisfy_query_bind_iff] at h
    obtain ⟨ht, hk⟩ := h
    intro c z hz q
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [ih p.1 ((onlySign_iff prims _).2 (hk p.1)) p.2 z hz q]
    rcases t with n | q₀ | x
    · exact ht.elim
    · change p ∈ support ((prims.hashAnswer q₀).run c) at hp
      have hne : prims.setupCell q ≠ q₀ := ht q
      by_cases hq : IsFixed prims q₀
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
        rw [hashAnswer_of_isFixed prims hu, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hp
        subst hp
        rfl
      · rw [hashAnswer_of_not_isFixed prims hq] at hp
        exact (randomOracle_support q₀ c p hp).2.2 _ hne
    · exact ht.elim

/-- A call of the monitor keeps the hidden cache, the log and each setup cell. -/
theorem monitorRun_keeps {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (w : LogState hs C) :
    ∀ z ∈ support ((monitorRun prims D oa).run w), z.2.1.2 = w.1.2 ∧
      ∀ q, z.2.1.1 (prims.setupCell q) = w.1.1 (prims.setupCell q) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := loggedFree_support prims D oa h w z hz
  exact ⟨rfl, localRun_keeps_setup prims oa h w.1.1 y hy⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two caches that agree on the setup cells have the same global events. -/
theorem globalEvent_congr {w w' : StreamState hs C}
    (h : ∀ q, w.1 (prims.setupCell q) = w'.1 (prims.setupCell q)) :
    GlobalEvent prims w ↔ GlobalEvent prims w' := by
  have key : ∀ P, splitRegionCache prims P w.1 = splitRegionCache prims P w'.1 := fun P => by
    unfold splitRegionCache
    congr 1
    funext t
    split_ifs with hs
    · obtain ⟨q, -, rfl⟩ := hs
      exact h q
    · rfl
  unfold GlobalEvent DomainCollision
  rw [key, key, key, key]

theorem commW_hidden :
    CommW prims D ((fun w : LogState hs C => w.1.2) <$> (get : StateT (LogState hs C) ProbComp _)) :=
  commW_read prims D _ fun oa h w z hz => (monitorRun_keeps prims D oa h w z hz).1

theorem commW_global :
    CommW prims D ((fun w : LogState hs C => decide (GlobalEvent prims w.1)) <$>
      (get : StateT (LogState hs C) ProbComp _)) :=
  commW_read prims D _ fun oa h w z hz => by
    simp only [decide_eq_decide]
    exact globalEvent_congr prims (monitorRun_keeps prims D oa h w z hz).2

/-! ### One law up to the calls of the monitor -/

/-- `X` and `Y`, each with a continuation that commutes with the monitor, give one law of the result
from each state. -/
def ObsW {α : Type} (X Y : StateT (LogState hs C) ProbComp α) : Prop :=
  ∀ (β : Type) (k : α → StateT (LogState hs C) ProbComp β), (∀ a, CommW prims D (k a)) → ∀ w,
    Prod.fst <$> (X >>= k).run w =ᵈ Prod.fst <$> (Y >>= k).run w

theorem ObsW.refl {α : Type} (X : StateT (LogState hs C) ProbComp α) : ObsW prims D X X :=
  fun _ _ _ _ => EvalDistEq.rfl

theorem ObsW.trans {α : Type} {X Y Z : StateT (LogState hs C) ProbComp α} (h : ObsW prims D X Y)
    (h' : ObsW prims D Y Z) : ObsW prims D X Z :=
  fun β k hk w => (h β k hk w).trans (h' β k hk w)

theorem ObsW.bind_left {α α' : Type} {X Y : StateT (LogState hs C) ProbComp α}
    (h : ObsW prims D X Y) {f : α → StateT (LogState hs C) ProbComp α'}
    (hf : ∀ a, CommW prims D (f a)) : ObsW prims D (X >>= f) (Y >>= f) := fun β k hk w => by
  rw [bind_assoc, bind_assoc]
  exact h β (fun a => f a >>= k) (fun a => CommW.bind prims D (hf a) hk) w

theorem ObsW.bind_right {α α' : Type} (X : StateT (LogState hs C) ProbComp α)
    {f g : α → StateT (LogState hs C) ProbComp α'} (h : ∀ a, ObsW prims D (f a) (g a)) :
    ObsW prims D (X >>= f) (X >>= g) := fun β k hk w => by
  simp only [bind_assoc, StateT.run_bind, map_bind]
  exact EvalDistEq.bind_right _ fun p => by
    have hp := h p.1 β k hk p.2
    simp only [StateT.run_bind, map_bind] at hp
    exact hp

/-- A computation of the monitor whose result is unused can be dropped. -/
theorem obsW_monitor {α γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (a : α) : ObsW prims D (monitorRun prims D oa >>= fun _ => pure a) (pure a) :=
  fun β k hk w => by
  have hc := (hk a γ oa h).bind (fun (_ : γ) (b : β) => (pure b : StateT (LogState hs C) ProbComp β))
    w
  simp only [bind_pure] at hc
  rw [bind_assoc]
  simp only [pure_bind]
  refine (hc.map _).trans ?_
  simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ fun p _ => ?_
  exact EvalDistEq.bind_const _ _

/-- One law of the result. -/
theorem ObsW.law {α : Type} {X Y : StateT (LogState hs C) ProbComp α} (h : ObsW prims D X Y)
    (w : LogState hs C) : Prod.fst <$> X.run w =ᵈ Prod.fst <$> Y.run w := by
  have e := h α pure (fun a => commW_pure prims D a) w
  simpa only [bind_pure] using e

/-! ### The recorded phase makes no programming call -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_stepRoundR {κ : Type} {G : OracleSpec κ} {α ρ : Type}
    (net : NetAdversary (RoSpec hs C) C E) (blank : ρ) (state : net.State)
    (steps : C.Party → RStep (RoSpec hs C) C E G α ρ) :
    NoCall WorldProgramQuery (stepRoundR worldRoles D net blank state steps) := by
  unfold stepRoundR
  refine noCall_bind _ (Collision.noProgram_adversary _) fun p => ?_
  obtain ⟨state', sent⟩ := p
  refine noCall_bind _ (noCall_sequenceFin _ _ fun j => ?_) fun _ => noCall_pure _ _
  split
  · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact Collision.noProgram_free _
  · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_executeRoundsR {κ : Type} {G : OracleSpec κ} {α ρ : Type}
    (net : NetAdversary (RoSpec hs C) C E) (blank : ρ) :
    ∀ (fuel : ℕ) (state : net.State) (steps : C.Party → RStep (RoSpec hs C) C E G α ρ),
      NoCall WorldProgramQuery (executeRoundsR worldRoles D net blank fuel state steps)
  | 0, _, _ => noCall_pure _ _
  | fuel + 1, state, steps => by
    unfold executeRoundsR
    split_ifs
    · exact noCall_pure _ _
    · refine noCall_bind _ (noProgram_stepRoundR D net blank state steps) fun p => ?_
      obtain ⟨state', steps', _⟩ := p
      exact noProgram_executeRoundsR net blank fuel state' steps'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_executePhaseR {κ : Type} {G : OracleSpec κ} {α ρ : Type}
    (net : NetAdversary (RoSpec hs C) C E) (blank : ρ) (fuel : ℕ) (state : net.State)
    (program : C.Party → OracleComp (PartySpec (RoSpec hs C) C E G) (Option α × ρ)) :
    NoCall WorldProgramQuery (executePhaseR worldRoles D net blank fuel state program) := by
  unfold executePhaseR startStepsR
  refine noCall_bind _ (noCall_sequenceFin _ _ fun i => ?_) fun steps =>
    noProgram_executeRoundsR D net blank fuel state steps
  split_ifs
  · exact noCall_pure _ _
  · exact Collision.noProgram_free _

/-! ### The programs on the state of the game -/

/-- Each call of the monitor commutes with `x` from each state of the game. -/
def CommS {σ α : Type} (x : SharedM C ProbComp (LogState hs C) σ α) : Prop :=
  ∀ s, CommW prims D (x.run s)

/-- `x` and `y` give one law of the result and of the state of the game up to the calls of the
monitor, from each state of the game. -/
def ObsS {σ α : Type} (x y : SharedM C ProbComp (LogState hs C) σ α) : Prop :=
  ∀ s, ObsW prims D (x.run s) (y.run s)

variable {σ : Type}

theorem commS_pure {α : Type} (a : α) :
    CommS prims D (pure a : SharedM C ProbComp (LogState hs C) σ α) :=
  fun s => commW_pure prims D (a, s)

theorem CommS.bind {α β : Type} {x : SharedM C ProbComp (LogState hs C) σ α}
    {f : α → SharedM C ProbComp (LogState hs C) σ β}
    (hx : CommS prims D x) (hf : ∀ a, CommS prims D (f a)) : CommS prims D (x >>= f) := fun s => by
  rw [StateT.run_bind]
  exact CommW.bind prims D (hx s) fun p => hf p.1 p.2

theorem commS_get_bind {α : Type} {f : RealState C σ → SharedM C ProbComp (LogState hs C) σ α}
    (hf : ∀ s, CommS prims D (f s)) : CommS prims D (get >>= f) := fun s => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact hf s s

theorem commS_modify (f : RealState C σ → RealState C σ) :
    CommS prims D (modify f : SharedM C ProbComp (LogState hs C) σ PUnit) := fun _ => by
  simp only [StateT.run_modify]
  exact commW_pure prims D _

theorem commS_set (x : RealState C σ) :
    CommS prims D (set x : SharedM C ProbComp (LogState hs C) σ PUnit) := fun _ => by
  simp only [StateT.run_set]
  exact commW_pure prims D _

theorem commS_mapGet {β : Type} (f : RealState C σ → β) :
    CommS prims D (f <$> (get : SharedM C ProbComp (LogState hs C) σ (RealState C σ))) := fun s => by
  simp only [StateT.run_map, StateT.run_get, map_pure]
  exact commW_pure prims D _

theorem commS_lift {α : Type} {X : StateT (LogState hs C) ProbComp α} (hX : CommW prims D X) :
    CommS prims D (StateT.lift X : SharedM C ProbComp (LogState hs C) σ α) := fun s => by
  simp only [StateT.run_lift]
  exact CommW.bind prims D hX fun a => commW_pure prims D _

/-- A computation of the world with no programming call. -/
theorem commS_inWorld {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (h : NoCall WorldProgramQuery oa) :
    CommS prims D (inWorld (loggedWorld prims D) oa : SharedM C ProbComp (LogState hs C) σ α) :=
  commS_lift prims D (commW_world prims D oa (UsedHit.allQueries_of_noCall h))

/-- A local computation of the honest operators. -/
theorem commS_sharedLift {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    CommS prims D (sharedLift (loggedWorld prims D) oa : SharedM C ProbComp (LogState hs C) σ α) :=
  commS_inWorld prims D _ (Collision.noProgram_free _)

theorem ObsS.refl {α : Type} (x : SharedM C ProbComp (LogState hs C) σ α) : ObsS prims D x x :=
  fun _ => ObsW.refl prims D _

theorem ObsS.trans {α : Type} {x y z : SharedM C ProbComp (LogState hs C) σ α}
    (h : ObsS prims D x y) (h' : ObsS prims D y z) : ObsS prims D x z :=
  fun s => (h s).trans prims D (h' s)

theorem ObsS.bind_left {α β : Type} {x y : SharedM C ProbComp (LogState hs C) σ α}
    (h : ObsS prims D x y) {f : α → SharedM C ProbComp (LogState hs C) σ β}
    (hf : ∀ a, CommS prims D (f a)) : ObsS prims D (x >>= f) (y >>= f) := fun s => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (h s).bind_left prims D fun p => hf p.1 p.2

theorem ObsS.bind_right {α β : Type} (x : SharedM C ProbComp (LogState hs C) σ α)
    {f g : α → SharedM C ProbComp (LogState hs C) σ β} (h : ∀ a, ObsS prims D (f a) (g a)) :
    ObsS prims D (x >>= f) (x >>= g) := fun s => by
  rw [StateT.run_bind, StateT.run_bind]
  exact ObsW.bind_right prims D _ fun p => h p.1 p.2

/-- A local computation with calls of `H` off the setup cells whose result is unused can be
dropped. -/
theorem obsS_monitor {α γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (a : α) :
    ObsS prims D (sharedLift (loggedWorld prims D) oa >>= fun _ => pure a :
      SharedM C ProbComp (LogState hs C) σ α) (pure a) := fun s => by
  have e : (sharedLift (loggedWorld prims D) oa >>= fun _ => pure a :
      SharedM C ProbComp (LogState hs C) σ α).run s =
      monitorRun prims D oa >>= fun _ => pure (a, s) := by
    simp [sharedLift, inWorld, monitorRun, StateT.run_lift]
  rw [e, StateT.run_pure]
  exact obsW_monitor prims D oa h (a, s)

/-- A ghost call before a program on the game state that commutes with the monitor can be
dropped. -/
theorem obsS_ghost {γ α : Type} (g : OracleComp (LocalSpec hs C) γ) (hg : OnlySign prims g)
    (x : SharedM C ProbComp (LogState hs C) σ α) (hx : CommS prims D x) :
    ObsS prims D (sharedLift (loggedWorld prims D) g >>= fun _ => x) x := by
  have h := (obsS_monitor prims D g hg ()).bind_left prims D (f := fun _ => x) fun _ => hx
  simpa using h

theorem obsS_simulateQ {κ : Type} {spec : OracleSpec κ}
    (H' H : QueryImpl spec (SharedM C ProbComp (LogState hs C) σ))
    (h : ∀ t, ObsS prims D (H' t) (H t)) (hH : ∀ t, CommS prims D (H t)) {α : Type}
    (oa : OracleComp spec α) : ObsS prims D (simulateQ H' oa) (simulateQ H oa) := by
  have commS_simulateQ : ∀ {β : Type} (ob : OracleComp spec β), CommS prims D (simulateQ H ob) :=
    fun ob => by
      induction ob using OracleComp.inductionOn with
      | pure a => simpa using commS_pure prims D a
      | query_bind t k ih =>
        rw [simulateQ_query_bind]
        exact CommS.bind prims D (hH t) ih
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun s => ObsW.refl prims D _
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (ObsS.bind_right prims D _ ih).trans prims D
      ((h t).bind_left prims D fun a => commS_simulateQ (k a))

end Commute


/-! ## The proof of `GhostErase` -/

section Erase

variable (D : C.Coalition) {σ : Type}

/-- One recorded run. Its flag reads the hidden cache before the run and the global events after
it, and each call of the monitor keeps both. -/
theorem commS_sharedRunWith (net : NetAdversary (RoSpec hs C) C E)
    (program : C.Party → RecM (RoSpec hs C) C E TreeOutput) (tree : Tree) :
    CommS prims D (sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net
      program tree) := fun s => by
  have e : (sharedRunWith prims K circuits settings (loggedWorld prims D) Prod.fst D net program
      tree).run s =
      ((fun w : LogState hs C => w.1.2) <$> (get : StateT (LogState hs C) ProbComp _)) >>=
        fun hidden =>
        simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net ([] : Record C E)
          (treeFuel circuits settings) s.adversary fun i => (program i).run.run) >>= fun r =>
        ((fun w : LogState hs C => decide (GlobalEvent prims w.1)) <$>
          (get : StateT (LogState hs C) ProbComp _)) >>= fun ge =>
        simulateQ (loggedWorld prims D) (voteRound worldRoles D net r.1 fun i =>
          ((r.2 i).output).bind (treeVote prims.hash tree)) >>= fun v =>
        pure (PUnit.unit, afterRun D s v.1 (fun i => (r.2 i).output)
          (decide (PassBad K D (fun i => (r.2 i).record []) ∨
            ReusedBefore D hidden (fun i => (r.2 i).record []) ∨ ge = true)) v.2 tree) := by
    simp only [sharedRunWith, inWorld, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_lift, StateT.run_set, bind_assoc, bind_map_left, 
      decide_eq_true_eq]
  rw [e]
  exact CommW.bind prims D (commW_hidden prims D) fun _ =>
    CommW.bind prims D (commW_world prims D _ (UsedHit.allQueries_of_noCall
      (noProgram_executePhaseR D net _ _ _ _))) fun _ =>
      CommW.bind prims D (commW_global prims D) fun _ =>
        CommW.bind prims D (commW_world prims D _ (UsedHit.allQueries_of_noCall
          (Collision.noProgram_voteRound D net _ _))) fun _ => commW_pure prims D _

/-- The real runs of a tree. -/
theorem commS_sharedRuns_real (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    ∀ count, CommS prims D (sharedRuns prims K circuits settings runLimit (loggedWorld prims D)
      Prod.fst Mode.real D net publicParam seeds dealt emu tree count)
  | 0 => commS_pure prims D ()
  | count + 1 => by
    unfold sharedRuns
    refine commS_get_bind prims D fun s => ?_
    split_ifs
    · rw [sharedRun_real]
      exact CommS.bind prims D (commS_get_bind prims D fun s' =>
        commS_sharedRunWith prims K circuits settings D net _ tree) fun _ =>
          commS_sharedRuns_real net publicParam seeds dealt emu tree count
    · exact commS_pure prims D ()

/-- The signing oracles of the real game. -/
theorem commS_ownOracles (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (q : Tsig.Request C) :
    CommS prims D (sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D)
      Prod.fst Mode.real D net publicParam seeds dealt emu q) := by
  unfold sharedOwnOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact commS_pure prims D _
  · refine CommS.bind prims D (commS_sharedRuns_real prims K circuits settings runLimit D net
      publicParam seeds dealt emu _ 1) fun _ => commS_get_bind prims D fun s => ?_
    split
    · exact CommS.bind prims D (commS_sharedLift prims D _) fun _ => commS_pure prims D _
    · exact commS_pure prims D _
  all_goals
    exact CommS.bind prims D (commS_modify prims D _) fun _ =>
      commS_get_bind prims D fun s => CommS.bind prims D (commS_sharedLift prims D _) fun p => by
        rcases p with ⟨answer, log⟩
        exact CommS.bind prims D (commS_set prims D _) fun _ => commS_pure prims D _

/-- The signing oracles with ghosts and the signing oracles of the real game. -/
theorem obsS_ghostOracles (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree)
    (q : Tsig.Request C) :
    ObsS prims D (ghostOracles prims K circuits settings runLimit D net publicParam seeds dealt top q)
      (sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real
        D net publicParam seeds dealt (fun _ => none) q) := by
  have own := commS_ownOracles prims K circuits settings runLimit D net publicParam seeds dealt
    (fun _ => none)
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact ObsS.refl prims D _
  · exact obsS_ghost prims D _ (onlySign_ghostTree prims publicParam seeds top b
      (FirstCounts.onlySign_F prims seeds)) _ (own _)
  · exact ObsS.refl prims D _
  · have ex : sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net publicParam seeds dealt (fun _ => none) (.round2 i J e message parts) =
        (get >>= fun _ => sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D)
          Prod.fst Mode.real D net publicParam seeds dealt (fun _ => none)
          (.round2 i J e message parts)) := by
      refine StateT.ext fun s => ?_
      simp [StateT.run_bind]
    rw [ex]
    unfold ghostOracles
    refine ObsS.bind_right prims D _ fun s => ?_
    split_ifs
    · exact obsS_ghost prims D _ (onlySign_bottomTree prims _ _ _ _) _ (own _)
    · exact ObsS.refl prims D _

/-- The signing phase with ghosts and the signing phase of the real game. -/
theorem obsS_ghostSigning (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) :
    ObsS prims D (ghostSigning prims K circuits settings runLimit D A publicParam seeds dealt)
      (sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst true Mode.real
        D A publicParam seeds dealt (fun _ => none)) := by
  have own := commS_ownOracles prims K circuits settings runLimit D A.net publicParam seeds dealt
    (fun _ => none)
  unfold ghostSigning sharedSigning
  simp only [↓reduceIte]
  refine ObsS.bind_right prims D _ fun s => ?_
  cases topHolder D s with
  | none => exact ObsS.refl prims D _
  | some out =>
    have hrest : ∀ forgery : Tsig.Forgery, CommS prims D (get >>= fun s =>
        sharedLift (loggedWorld prims D) (checkHeld prims.hash.toHash D s out.publicKey forgery) :
          SharedM C ProbComp (LogState hs C) A.net.State Bool) := fun _ =>
      commS_get_bind prims D fun _ => commS_sharedLift prims D _
    refine (ObsS.bind_right prims D _ fun _ => ?_).trans prims D
      (obsS_ghost prims D _ (onlySign_topTree prims publicParam seeds) _ ?_)
    · refine (obsS_simulateQ prims D _ _ (fun t => ?_) (fun t => ?_) _).bind_left prims D hrest
      · rcases t with t | q | q
        · exact ObsS.refl prims D _
        · exact obsS_ghostOracles prims K circuits settings runLimit D A.net publicParam seeds dealt
            out.top q
        · rcases q with _ | state <;> exact ObsS.refl prims D _
      · rcases t with t | q | q
        · exact commS_inWorld prims D _ (Collision.noProgram_adversary _)
        · exact own q
        · rcases q with _ | state
          · exact commS_mapGet prims D _
          · exact commS_modify prims D _
    · refine CommS.bind prims D ?_ hrest
      have commS_simulateQ : ∀ {β : Type} (ob : OracleComp ((unifSpec + RoSpec hs C) +
          (Tsig.OperatorSpec C + StateSpec A.net.State)) β),
          CommS prims D (simulateQ (fun t => match t with
            | .inl t => inWorld (loggedWorld prims D)
                (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t)))
            | .inr (.inl request) =>
                sharedOwnOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
                  Mode.real D A.net publicParam seeds dealt (fun _ => none) request
            | .inr (.inr .read) => (·.adversary) <$> get
            | .inr (.inr (.write state)) => modify fun s => { s with adversary := state } :
              QueryImpl ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
                (SharedM C ProbComp (LogState hs C) A.net.State)) ob) := fun ob => by
        induction ob using OracleComp.inductionOn with
        | pure a => simpa using commS_pure prims D a
        | query_bind t k ih =>
          rw [simulateQ_query_bind]
          refine CommS.bind prims D ?_ ih
          rcases t with t | q | q
          · exact commS_inWorld prims D _ (Collision.noProgram_adversary _)
          · exact own q
          · rcases q with _ | state
            · exact commS_mapGet prims D _
            · exact commS_modify prims D _
      exact commS_simulateQ _

end Erase

/-- The proof of `GhostErase`. -/
theorem ghostErase : GhostErase prims K circuits settings runLimit := by
  intro keys D A s w
  have h := ObsW.law prims D (obsS_ghostSigning prims K circuits settings runLimit D A
    (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys) s) w
  have e := h.prEvent_eq (fun y => y.1 = true ∧ y.2.flag = false)
  simp only [prEvent_map] at e
  exact e.symm

/-- `SharedRefDealer` from the outputs of one run and the coupling. -/
theorem sharedRefDealer_of_couple (Th : HashInput → HashOutput)
    (clean : PassCleanOutput prims K circuits settings Th)
    (couple : GhostCouple prims K circuits settings runLimit Th) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_ghosts prims K circuits settings runLimit Th clean
    (ghostErase prims K circuits settings runLimit) couple

end ThresholdLeanXmssSecurity.DkgSecurityProof
