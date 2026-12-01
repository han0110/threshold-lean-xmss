module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.JointSetup
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops

/-!
# The erasure of a monitor

A free monitor makes only free calls of `H` off the setup cells (`FreeMonitor`), and its result
only sets the flag of the game, which no step reads.
So the monitor changes no law of the game besides the flag.
A monitor call that commutes with each non-programming call and keeps `obs` can move to the end.
`dkgTsigRun` with two free monitors gives one law of the win and of `obs`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

open GameCount (MonitorCall)
open UsedHit (allQueries_of_noCall)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-! ## The handler -/

section Handler

variable {S β : Type} (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT S ProbComp)) (obs : S → β)

/-- A call of the monitor commutes with each call that is no programming call. -/
def MonitorCommutes : Prop :=
  ∀ t t', MonitorCall prims t → ¬ WorldProgramQuery t' → Commutes (impl t) (impl t')

/-- A call of the monitor keeps `obs`. -/
def MonitorKeeps : Prop :=
  ∀ t, MonitorCall prims t → ∀ s, ∀ r ∈ support ((impl t).run s), obs r.2 = obs s

variable {prims impl obs}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commutes_query_simulateQ (hcomm : MonitorCommutes prims impl)
    {t : (WorldSpec (RoSpec hs C)).Domain} (ht : MonitorCall prims t)
    {α : Type} (ob : OracleComp (WorldSpec (RoSpec hs C)) α)
        (hob : AllQueriesSatisfy ob fun t => ¬ WorldProgramQuery t) :
    Commutes (impl t) (simulateQ impl ob) := by
  induction ob using OracleComp.inductionOn with
  | pure b => rw [simulateQ_pure]; exact commutes_pure (impl t) b
  | query_bind t' k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hob
    rw [simulateQ_bind, simulateQ_query]
    exact ((hcomm t t' ht hob.1).map_right _).bind_right fun u => ih u (hob.2 u)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the monitor commutes with each computation that makes no programming call. -/
theorem commutes_monitor_simulateQ (hcomm : MonitorCommutes prims impl) {α γ : Type}
    (m : OracleComp (WorldSpec (RoSpec hs C)) γ)
    (hm : AllQueriesSatisfy m (MonitorCall prims)) (ob : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hob : AllQueriesSatisfy ob fun t => ¬ WorldProgramQuery t) :
    Commutes (simulateQ impl m) (simulateQ impl ob) := by
  induction m using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact (commutes_pure (simulateQ impl ob) a).symm
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hm
    rw [simulateQ_bind, simulateQ_query]
    exact ((commutes_query_simulateQ hcomm hm.1 ob hob).map_left _).bind_left fun u => ih u (hm.2 u)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the monitor keeps `obs`. -/
theorem monitor_keeps (hkeep : MonitorKeeps prims impl obs) {γ : Type} (m : OracleComp (WorldSpec
    (RoSpec hs C)) γ)
    (hm : AllQueriesSatisfy m (MonitorCall prims)) : ∀ s, ∀ r ∈ support
        ((simulateQ impl m).run s), obs r.2 = obs s := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    intro s r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hm
    intro s r hr
    rw [simulateQ_bind, simulateQ_query, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [StateT.run_map, support_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    exact (ih _ (hm.2 _) u'.2 r hr).trans (hkeep t hm.1 s u' hu')

end Handler

/-! ## One law of the result and of the observation -/

section Obs

variable {S β : Type} (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT S ProbComp)) (obs : S → β)

/-- `X` and `Y`, each with a continuation that makes no programming call, give one law of the result
and of `obs` of the final state, from each state. -/
def ObsEq {α : Type} (X Y : OracleComp (WorldSpec (RoSpec hs C)) α) : Prop :=
  ∀ (γ : Type) (k : α → OracleComp (WorldSpec (RoSpec hs C)) γ), (∀ a, NoCall WorldProgramQuery
      (k a)) → ∀ s : S,
    (fun r => (r.1, obs r.2)) <$> (simulateQ impl (X >>= k)).run s =ᵈ
      (fun r => (r.1, obs r.2)) <$> (simulateQ impl (Y >>= k)).run s

variable {prims impl obs}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.refl {α : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α) : ObsEq impl obs X X :=
  fun _ _ _ _ => EvalDistEq.rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.of_eq {α : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : X = Y) : ObsEq impl obs X Y :=
  h ▸ ObsEq.refl X

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.symm {α : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : ObsEq impl obs X Y) : ObsEq impl obs Y X :=
  fun γ k hk s => (h γ k hk s).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.trans {α : Type} {X Y Z : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : ObsEq impl obs X Y)
    (h' : ObsEq impl obs Y Z) : ObsEq impl obs X Z :=
  fun γ k hk s => (h γ k hk s).trans (h' γ k hk s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.bind_left {α α' : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : ObsEq impl obs X Y)
    {f : α → OracleComp (WorldSpec (RoSpec hs C)) α'} (hf : ∀ a, NoCall WorldProgramQuery (f a)) :
    ObsEq impl obs (X >>= f) (Y >>= f) := fun γ k hk s => by
  rw [bind_assoc, bind_assoc]
  exact h γ (fun a => f a >>= k) (fun a => noCall_bind _ (hf a) hk) s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.bind_right {α α' : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) α'}
    (h : ∀ a, ObsEq impl obs (f a) (g a)) : ObsEq impl obs (X >>= f) (X >>= g) := fun γ k hk s => by
  simp only [bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun p => ?_
  have hp := h p.1 γ k hk p.2
  simp only [simulateQ_bind, StateT.run_bind, map_bind] at hp
  exact hp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ObsEq.map {α α' : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : ObsEq impl obs X Y) (f : α → α') :
    ObsEq impl obs (f <$> X) (f <$> Y) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind_left fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the monitor whose result is unused can be dropped. -/
theorem obsEq_monitor_pure (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {α γ : Type}
    (m : OracleComp (WorldSpec (RoSpec hs C)) γ) (hm : AllQueriesSatisfy m (MonitorCall prims))
        (a : α) :
    ObsEq impl obs (m >>= fun _ => pure a) (pure a) := by
  intro γ' k hk s
  have e : simulateQ impl ((m >>= fun _ => pure a) >>= k) =
      (do let _ ← simulateQ impl m; simulateQ impl (k a)) := by
    simp only [bind_assoc, pure_bind, simulateQ_bind]
  have hc := (commutes_monitor_simulateQ hcomm m hm (k a) (allQueries_of_noCall (hk a))).bind
    (fun (_ : γ) (b : γ') => (pure b : StateT S ProbComp γ')) s
  simp only [bind_pure] at hc
  rw [e, pure_bind]
  refine (hc.map _).trans ?_
  simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ fun p _ => ?_
  rw [bind_congr_of_forall_mem_support _ fun r hr => by rw [monitor_keeps hkeep m hm p.2 r hr]]
  exact EvalDistEq.bind_const _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the monitor whose result is unused can be dropped before a computation `V` with
no programming call. -/
theorem obsEq_monitor_drop (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {α γ : Type}
    (m : OracleComp (WorldSpec (RoSpec hs C)) γ) (hm : AllQueriesSatisfy m (MonitorCall prims))
        (V : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hV : NoCall WorldProgramQuery V) : ObsEq impl obs (m >>= fun _ => V) V := by
  have e : (m >>= fun _ => V) = (m >>= fun _ => pure ()) >>= fun _ => V := by
      simp only [bind_assoc, pure_bind]
  rw [e]
  exact ((obsEq_monitor_pure hcomm hkeep m hm ()).bind_left fun _ => hV).trans (ObsEq.of_eq
      (pure_bind _ _))

end Obs

/-! ## Programs on the state of the game -/

section Flag

variable {S β : Type} (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT S ProbComp))
    (obs : S → β) {τ : Type}

/-- The state of the game with the flag erased. -/
def eraseFlag (s : RealState C τ) : RealState C τ := { s with flag := false }

/-- The run of `x` from `s` with the flag of the final state erased. -/
def erasedRun {α : Type} (x : WorldM hs C τ α) (s : RealState C τ) : OracleComp (WorldSpec
    (RoSpec hs C)) (α × RealState C τ) :=
  (fun r => (r.1, eraseFlag r.2)) <$> x.run s

/-- `y` makes no programming call, and from two states that differ only in the flag, the runs of `x`
and of `y` with the flag erased are `ObsEq`. -/
def FlagEq {α : Type} (x y : WorldM hs C τ α) : Prop :=
  UsedHit.NoProg y ∧ ∀ s₁ s₂, eraseFlag s₁ = eraseFlag s₂ → ObsEq impl obs (erasedRun x s₁)
      (erasedRun y s₂)

variable {prims impl obs}

theorem eraseFlag_idem (s : RealState C τ) : eraseFlag (eraseFlag s) = eraseFlag s := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_erasedRun {α : Type} {y : WorldM hs C τ α} (hy : UsedHit.NoProg y)
    (s : RealState C τ) :
    NoCall WorldProgramQuery (erasedRun y s) :=
  noCall_map _ _ (hy s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem erasedRun_bind {α α' : Type} (x : WorldM hs C τ α) (f : α → WorldM hs C τ α')
    (s : RealState C τ) :
    erasedRun (x >>= f) s = x.run s >>= fun p => erasedRun (f p.1) p.2 := by
  simp only [erasedRun, StateT.run_bind, map_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem erasedRun_bind_erase {α α' : Type} (x : WorldM hs C τ α) (f : α → WorldM hs C τ α')
    (s : RealState C τ) :
    (x.run s >>= fun p => erasedRun (f p.1) (eraseFlag p.2)) = erasedRun x s >>= fun p => erasedRun
        (f p.1) p.2 := by
  simp only [erasedRun, bind_map_left]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem FlagEq.bind {α α' : Type} {x y : WorldM hs C τ α} {f g : α → WorldM hs C τ α'}
    (hxy : FlagEq impl obs x y)
    (hfg : ∀ a, FlagEq impl obs (f a) (g a)) (hg : ∀ a, FlagEq impl obs (g a) (g a)) :
    FlagEq impl obs (x >>= f) (y >>= g) := by
  refine ⟨hxy.1.bind fun a => (hg a).1, fun s₁ s₂ h => ?_⟩
  rw [erasedRun_bind, erasedRun_bind]
  refine ObsEq.trans (ObsEq.bind_right (x.run s₁) (g := fun p => erasedRun (g p.1) (eraseFlag p.2))
    fun p => (hfg p.1).2 p.2 (eraseFlag p.2) (eraseFlag_idem p.2).symm) ?_
  rw [erasedRun_bind_erase x g s₁]
  refine ObsEq.trans (ObsEq.bind_left (hxy.2 s₁ s₂ h) fun p => noCall_erasedRun (hg p.1).1 p.2) ?_
  rw [← erasedRun_bind_erase y g s₂]
  exact ObsEq.bind_right _ fun p => (hg p.1).2 (eraseFlag p.2) p.2 (eraseFlag_idem p.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_get_bind {α : Type} {f g : RealState C τ → WorldM hs C τ α}
    (hg : ∀ s, UsedHit.NoProg (g s))
    (h : ∀ s₁ s₂, eraseFlag s₁ = eraseFlag s₂ → ObsEq impl obs (erasedRun (f s₁) s₁) (erasedRun
        (g s₂) s₂)) :
    FlagEq impl obs (get >>= f) (get >>= g) := by
  have e : ∀ (F : RealState C τ → WorldM hs C τ α) s, erasedRun (get >>= F) s = erasedRun
      (F s) s := by
    intro F s
    simp only [erasedRun, StateT.run_bind, StateT.run_get, pure_bind]
  refine ⟨UsedHit.NoProg.get.bind hg, fun s₁ s₂ hs => ?_⟩
  rw [e, e]
  exact h s₁ s₂ hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_pure {α : Type} (a : α) : FlagEq impl obs (pure a : WorldM hs C τ α) (pure a) :=
  ⟨UsedHit.NoProg.pure a, fun s₁ s₂ h => ObsEq.of_eq (by simp only [erasedRun, StateT.run_pure,
      map_pure, h])⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_lift {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall WorldProgramQuery oa) :
    FlagEq impl obs (StateT.lift oa : WorldM hs C τ α) (StateT.lift oa) :=
  ⟨UsedHit.NoProg.lift h, fun s₁ s₂ hs => ObsEq.of_eq (by simp only [erasedRun, StateT.run_lift,
      map_bind, map_pure, hs])⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_modify (f : RealState C τ → RealState C τ) (hf : ∀ s, eraseFlag (f s) = eraseFlag (f
    (eraseFlag s))) :
    FlagEq impl obs (modify f : WorldM hs C τ PUnit) (modify f) := by
  refine ⟨UsedHit.NoProg.modify f, fun s₁ s₂ hs => ObsEq.of_eq ?_⟩
  simp only [erasedRun, StateT.run_modify, map_pure]
  rw [hf s₁, hf s₂, hs]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_map_get {α : Type} (f : RealState C τ → α) (hf : ∀ s, f (eraseFlag s) = f s) :
    FlagEq impl obs (f <$> (get : WorldM hs C τ (RealState C τ))) (f <$> get) := by
  rw [map_eq_bind_pure_comp]
  refine flagEq_get_bind (fun _ => UsedHit.NoProg.pure _) fun s₁ s₂ hs => ?_
  simp only [Function.comp_apply]
  rw [← hf s₁, hs, hf s₂]
  exact (flagEq_pure _).2 s₁ s₂ hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_simulateQ {κ : Type} {spec : OracleSpec κ} {α : Type}
    (i₁ i₂ : QueryImpl spec (WorldM hs C τ))
    (h₁₂ : ∀ t, FlagEq impl obs (i₁ t) (i₂ t)) (h₂₂ : ∀ t, FlagEq impl obs (i₂ t) (i₂ t))
    (oa : OracleComp spec α) :
    FlagEq impl obs (simulateQ i₁ oa) (simulateQ i₂ oa) ∧
      FlagEq impl obs (simulateQ i₂ oa) (simulateQ i₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact ⟨flagEq_pure a, flagEq_pure a⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact ⟨(h₁₂ t).bind (fun u => (ih u).1) fun u => (ih u).2,
      (h₂₂ t).bind (fun u => (ih u).2) fun u => (ih u).2⟩

end Flag

/-! ## The game -/

section Game

variable {S β : Type} {impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT S ProbComp)} {obs : S → β}

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (D : C.Coalition)

/-- A monitor that makes only free calls of `H` off the setup cells. -/
def FreeMonitor (monitor : TreeMonitor (RoSpec hs C) C) : Prop :=
  ∀ keys tree outputs, NoCall (fun t => ¬ MonitorCall prims t)
    (worldRoles.honest (monitor keys tree outputs))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem FreeMonitor.allQueries {monitor : TreeMonitor (RoSpec hs C) C}
    (h : FreeMonitor prims monitor) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    AllQueriesSatisfy (worldRoles.honest (monitor keys tree outputs)) (MonitorCall prims) := by
  have h' := (noCall_iff _ _).1 (h keys tree outputs)
  rw [← isQueryBoundP_zero_iff]
  convert h'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem FreeMonitor.noProgram {monitor : TreeMonitor (RoSpec hs C) C}
    (h : FreeMonitor prims monitor) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    NoCall WorldProgramQuery (worldRoles.honest (monitor keys tree outputs)) :=
  noCall_mono _ (fun t hp hm => by
    rcases t with (_ | _) | _ <;> simp_all [WorldProgramQuery, MonitorCall]) (h keys tree outputs)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeMonitor_noMonitor : FreeMonitor prims (noMonitor : TreeMonitor (RoSpec hs C) C) :=
  fun _ _ _ => by
    change NoCall _ (free (pure false))
    rw [free_pure]
    exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeMonitor_wrongOutput : FreeMonitor prims (wrongOutput prims.hash.toHash D) :=
  fun keys tree outputs => GameCount.wrongOutput_noCall prims D _
      (fun _ ht h => h ht) keys tree outputs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fields_of_eraseFlag {τ : Type} {s₁ s₂ : RealState C τ} (h : eraseFlag s₁ = eraseFlag s₂) :
    s₁.adversary = s₂.adversary ∧ s₁.operators = s₂.operators ∧ s₁.topOutput = s₂.topOutput ∧
      s₁.runs = s₂.runs ∧ s₁.closed = s₂.closed ∧ s₁.log = s₂.log := by
  have h₁ := congrArg RealState.adversary h
  have h₂ := congrArg RealState.operators h
  have h₃ := congrArg RealState.topOutput h
  have h₄ := congrArg RealState.runs h
  have h₅ := congrArg RealState.closed h
  have h₆ := congrArg RealState.log h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_treeRun (hcomm : MonitorCommutes prims impl) (hkeep : MonitorKeeps prims impl obs)
    {M₁ M₂ : TreeMonitor (RoSpec hs C) C} (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    FlagEq impl obs
      (treeRun worldRoles prims.hash circuits settings D (treeProgram prims.hash K circuits
          settings)
        net M₁ tree)
      (treeRun worldRoles prims.hash circuits settings D (treeProgram prims.hash K circuits
          settings)
        net M₂ tree) := by
  unfold treeRun
  refine flagEq_get_bind (fun s => ?_) fun s₁ s₂ hst => ?_
  · exact (UsedHit.NoProg.lift (Collision.noProgram_executePhase D net _ _ _)).bind fun r =>
      (UsedHit.NoProg.lift (h₂.noProgram prims _ _ _)).bind fun _ =>
        (UsedHit.NoProg.lift (Collision.noProgram_voteRound D net _ _)).bind fun _ =>
          UsedHit.NoProg.set _
  · obtain ⟨a₁, o₁, t₁, r₁, c₁, f₁, l₁⟩ := s₁
    obtain ⟨a₂, o₂, t₂, r₂, c₂, f₂, l₂⟩ := s₂
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := fields_of_eraseFlag hst
    simp only [erasedRun, StateT.run_bind, StateT.run_lift, StateT.run_set, bind_assoc, pure_bind,
      map_bind, map_pure, eraseFlag, afterRun]
    refine ObsEq.bind_right _ fun r => ?_
    have hV := fun (x : net.State × Bool → Unit × RealState C net.State) =>
      noCall_bind (f := fun v => (pure (x v) : OracleComp (WorldSpec (RoSpec hs C)) _)) _
        (Collision.noProgram_voteRound D net r.1 fun i => (r.2 i).bind
          (treeVote prims.hash tree)) fun v => noCall_pure _ _
    exact (obsEq_monitor_drop hcomm hkeep _ (h₁.allQueries prims _ _ _) _ (hV _)).trans
      (obsEq_monitor_drop hcomm hkeep _ (h₂.allQueries prims _ _ _) _ (hV _)).symm

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_treeRuns (hcomm : MonitorCommutes prims impl) (hkeep : MonitorKeeps prims impl obs)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count {M₁ M₂ : TreeMonitor (RoSpec hs C) C}, FreeMonitor prims M₁ → FreeMonitor prims M₂ →
      FlagEq impl obs
        (treeRuns worldRoles prims.hash circuits settings D runLimit
          (treeProgram prims.hash K circuits settings) net M₁ tree count)
        (treeRuns worldRoles prims.hash circuits settings D runLimit
          (treeProgram prims.hash K circuits settings) net M₂ tree count)
  | 0, _, _, _, _ => flagEq_pure ()
  | count + 1, M₁, M₂, h₁, h₂ => by
    have run₁₂ := flagEq_treeRun prims K circuits settings D hcomm hkeep h₁ h₂ net tree
    have run₂₂ := flagEq_treeRun prims K circuits settings D hcomm hkeep h₂ h₂ net tree
    have rest₁₂ := flagEq_treeRuns hcomm hkeep net tree count h₁ h₂
    have rest₂₂ := flagEq_treeRuns hcomm hkeep net tree count h₂ h₂
    unfold treeRuns
    refine flagEq_get_bind (fun s => ?_) fun s₁ s₂ hst => ?_
    · split
      · exact run₂₂.1.bind fun _ => rest₂₂.1
      · exact UsedHit.NoProg.pure _
    · have hm : mayRun runLimit D s₁ tree ↔ mayRun runLimit D s₂ tree := by
        obtain ⟨-, ho, -, hr, hc, -⟩ := fields_of_eraseFlag hst
        cases tree <;> simp only [mayRun, ho, hr, hc]
      by_cases h : mayRun runLimit D s₁ tree
      · rw [ite_eq_left h, ite_eq_left (hm.1 h)]
        exact (run₁₂.bind (fun _ => rest₁₂) fun _ => rest₂₂).2 s₁ s₂ hst
      · rw [ite_eq_right h, ite_eq_right (mt hm.2 h)]
        exact (flagEq_pure ()).2 s₁ s₂ hst

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_treeRequest (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {M₁ M₂ : TreeMonitor (RoSpec hs C) C}
    (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    FlagEq impl obs
      (treeRequest worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net M₁ b)
      (treeRequest worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net M₂ b) := by
  unfold treeRequest
  refine (flagEq_treeRuns prims K circuits settings runLimit D hcomm hkeep net _ 1 h₁ h₂).bind
    (fun _ => ?_) fun _ => ?_ <;>
  · refine flagEq_get_bind (fun s => ?_) fun s₁ s₂ hst => ?_
    · split
      · exact (UsedHit.NoProg.lift (Collision.noProgram_free _)).bind fun _ => UsedHit.NoProg.pure _
      · exact UsedHit.NoProg.pure _
    · rw [(fields_of_eraseFlag hst).2.1]
      refine (show FlagEq impl obs _ _ from ?_).2 s₁ s₂ hst
      split
      · exact (flagEq_lift (Collision.noProgram_free _)).bind (fun _ => flagEq_pure _)
          fun _ => flagEq_pure _
      · exact flagEq_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A signing request reads the operators and the log only, and closes a bottom tree. -/
theorem flagEq_signRequest {τ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    FlagEq impl obs (signRequest worldRoles prims.hash D (σ := τ) i leafIndex request)
      (signRequest worldRoles prims.hash D (σ := τ) i leafIndex request) := by
  have tail : FlagEq impl obs
      (get >>= fun s : RealState C τ => StateT.lift (worldRoles.honest (heldAnswer prims.hash.toHash
          D (s.operators i) s.log request)) >>= fun p => set { s with log := p.2 } >>=
            fun _ => pure p.1)
      (get >>= fun s : RealState C τ => StateT.lift (worldRoles.honest (heldAnswer prims.hash.toHash
          D (s.operators i) s.log request)) >>= fun p => set { s with log := p.2 } >>=
            fun _ => pure p.1) := by
    refine flagEq_get_bind (fun s => ?_) fun s₁ s₂ hst => ?_
    · exact (UsedHit.NoProg.lift (Collision.noProgram_free _)).bind fun p =>
        (UsedHit.NoProg.set _).bind fun _ => UsedHit.NoProg.pure _
    · obtain ⟨a₁, o₁, t₁, r₁, c₁, f₁, l₁⟩ := s₁
      obtain ⟨a₂, o₂, t₂, r₂, c₂, f₂, l₂⟩ := s₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := fields_of_eraseFlag hst
      refine ObsEq.of_eq ?_
      simp only [erasedRun, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, map_bind, map_pure, eraseFlag]
  unfold signRequest
  exact (flagEq_modify _ fun _ => rfl).bind (fun _ => tail) fun _ => tail

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_realOracles (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {M₁ M₂ : TreeMonitor (RoSpec hs C) C}
    (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂) (net : NetAdversary (RoSpec hs C) C E)
    (request : Tsig.Request C) :
    FlagEq impl obs
      (realOracles worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net M₁ request)
      (realOracles worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) net M₂ request) := by
  cases request with
  | corrupt i => exact flagEq_pure _
  | tree b => exact flagEq_treeRequest prims K circuits settings runLimit D hcomm hkeep h₁ h₂ net b
  | round1 i J leafIndex message => exact flagEq_signRequest prims D i leafIndex _
  | round2 i J leafIndex message parts => exact flagEq_signRequest prims D i leafIndex _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_forgeImpl (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {M₁ M₂ : TreeMonitor (RoSpec hs C) C}
    (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    FlagEq impl obs
      (forgeImpl worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A M₁ t)
      (forgeImpl worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A M₂ t) := by
  rcases t with t | request | q
  · exact flagEq_lift (Collision.noProgram_adversary _)
  · exact flagEq_realOracles prims K circuits settings runLimit D hcomm hkeep h₁ h₂ A.net request
  · rcases q with _ | state
    · exact flagEq_map_get _ fun _ => rfl
    · exact flagEq_modify _ fun _ => rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The win test reads the operators and the log only. -/
theorem flagEq_checkHeld {τ : Type} (publicKey : PublicKey) (forgery : Tsig.Forgery) :
    FlagEq impl obs
      (get >>= fun s : RealState C τ => StateT.lift (worldRoles.honest
        (checkHeld prims.hash.toHash D s publicKey forgery)))
      (get >>= fun s : RealState C τ => StateT.lift (worldRoles.honest
        (checkHeld prims.hash.toHash D s publicKey forgery))) := by
  refine flagEq_get_bind (fun s => UsedHit.NoProg.lift (Collision.noProgram_free _))
    fun s₁ s₂ hst => ?_
  have e : ∀ s : RealState C τ, checkHeld prims.hash.toHash D s publicKey forgery =
      checkHeld prims.hash.toHash D (eraseFlag s) publicKey forgery := fun _ => rfl
  rw [e s₁, e s₂, hst]
  exact (flagEq_lift (Collision.noProgram_free _)).2 s₁ s₂ hst

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagEq_signingPhase (hcomm : MonitorCommutes prims impl)
    (hkeep : MonitorKeeps prims impl obs) {M₁ M₂ : TreeMonitor (RoSpec hs C) C}
    (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂) (A : Adversary (RoSpec hs C) C E) :
    FlagEq impl obs
      (signingPhase worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A M₁)
      (signingPhase worldRoles prims.hash circuits settings D runLimit
        (treeProgram prims.hash K circuits settings) A M₂) := by
  have sim := fun out => flagEq_simulateQ _ _
    (flagEq_forgeImpl prims K circuits settings runLimit D hcomm hkeep h₁ h₂ A)
    (flagEq_forgeImpl prims K circuits settings runLimit D hcomm hkeep h₂ h₂ A) (A.forge out)
  have e : ∀ s : RealState C A.net.State, topHolder D s = topHolder D (eraseFlag s) := fun _ => rfl
  unfold signingPhase
  refine flagEq_get_bind (fun s => ?_) fun s₁ s₂ hst => ?_
  · split
    · exact UsedHit.NoProg.pure _
    · exact (sim _).2.1.bind fun forgery =>
        (flagEq_checkHeld (impl := impl) (obs := obs) prims D _ forgery).1
  · rw [e s₁, e s₂, hst]
    refine (show FlagEq impl obs _ _ from ?_).2 s₁ s₂ hst
    split
    · exact flagEq_pure _
    · exact (sim _).1.bind (fun forgery => flagEq_checkHeld prims D _ forgery)
        fun forgery => flagEq_checkHeld prims D _ forgery

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The erasure of a free monitor.
`dkgTsigRun` with two free monitors gives one law of the win and of `obs` of the final state of
`impl`, for each continuation with no programming call. -/
theorem dkgTsigRun_obsEq (hcomm : MonitorCommutes prims impl) (hkeep : MonitorKeeps prims impl obs)
    {M₁ M₂ : TreeMonitor (RoSpec hs C) C} (h₁ : FreeMonitor prims M₁) (h₂ : FreeMonitor prims M₂)
    (A : Adversary (RoSpec hs C) C E) :
    ObsEq impl obs (Prod.fst <$> dkgTsigRun prims.hash circuits settings D runLimit K A M₁)
      (Prod.fst <$> dkgTsigRun prims.hash circuits settings D runLimit K A M₂) := by
  have body := (flagEq_treeRuns prims K circuits settings runLimit D hcomm hkeep A.net .top runLimit
    h₁ h₂).bind
    (fun _ => flagEq_signingPhase prims K circuits settings runLimit D hcomm hkeep h₁ h₂ A)
    fun _ => flagEq_signingPhase prims K circuits settings runLimit D hcomm hkeep h₂ h₂ A
  unfold dkgTsigRun gameRun
  simp only [map_bind]
  refine ObsEq.bind_right _ fun p => ObsEq.bind_right _ fun v => ObsEq.bind_right _ fun w => ?_
  have h := (body.2 (seedState D w.1 v.2 w.2) (seedState D w.1 v.2 w.2) rfl).map Prod.fst
  simp only [erasedRun, Functor.map_map] at h
  simpa [map_eq_bind_pure_comp] using h

end Game

end ThresholdLeanXmssSecurity.DkgSecurityProof
