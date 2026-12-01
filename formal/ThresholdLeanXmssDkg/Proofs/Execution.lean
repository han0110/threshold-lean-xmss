module

public import ThresholdLeanXmssDkg.Proofs.Base.SecureComputation
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# The execution model

Lemmas that unfold the execution model.
The module also holds the runs with a fixed `H`, the query counting and the facts that several
claim proofs share.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-! ## The local steps of a program -/

section Advance

theorem advance_query_bind {α : Type} (t : (unifSpec + hs).Domain)
    (f : (unifSpec + hs).Range t → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl
        (Sum.inl t))) >>= f) =
      OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>= fun r => advance (f r) := rfl

theorem advance_run_pure {α : Type} (a : α) :
    advance (pure a : PartyM hs C E G α).run = pure (.done (some a)) := rfl

theorem advance_run_failure {α : Type} :
    advance (failure : PartyM hs C E G α).run = pure (.done none) := rfl

theorem advance_localStep_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → PartyM hs C E G α) :
    advance (localStep oa >>= f).run = oa >>= fun b => advance (f b).run := by
  have : (localStep (E := E) (G := G) oa >>= f).run =
      liftComp oa (PartySpec hs C E G) >>= fun b => (f b).run := by
    simp [localStep, OptionT.run_bind, OptionT.lift]
  rw [this, advance_liftComp_bind]

/-- The continuation of `exchange`.
It aborts on an abort frame from any operator. -/
def exchangeResume {α : Type} (f : Mail C E → PartyM hs C E G α) (inbox : Mail C E) :
    OracleComp (PartySpec hs C E G) (Option α) :=
  if C.parties.any fun j => Msg.isAbort (inbox j) then pure none else (f inbox).run

theorem advance_exchange_bind {α : Type} (outbox : Mail C E) (f : Mail C E → PartyM hs C E G α) :
    advance (exchange outbox >>= f).run = pure (.wait outbox (exchangeResume f)) := by
  have : (exchange (C := C) (G := G) outbox >>= f).run =
      OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inr outbox))) >>=
        exchangeResume f := by
    simp only [exchange, OptionT.run_bind, OptionT.lift, bind_assoc, OptionT.run_mk, pure_bind,
      Option.elimM]
    refine bind_congr fun inbox => ?_
    simp only [Option.elim]
    unfold exchangeResume
    split <;> simp_all
  rw [this]
  rfl

theorem advance_require_bind {α : Type} (c : Prop) (f : Unit → PartyM hs C E G α) :
    advance (require c >>= f).run = if c then advance (f ()).run else pure (.done none) := by
  unfold require
  split_ifs
  · simp
  · simp; rfl

end Advance

/-! ## Aborts -/

section Abort

variable {α : Type}

@[simp] theorem delivered_wait (outbox : Mail C E) (resume : Mail C E → OracleComp
    (PartySpec hs C E G) (Option α)) :
    (Step.wait outbox resume).delivered = outbox := rfl

@[simp] theorem delivered_done_none : (Step.done (hs := hs) (C := C) (E := E) (G := G)
    (none : Option α)).delivered =
    fun _ => some .abort := rfl

@[simp] theorem delivered_done_some (a : α) : (Step.done (hs := hs) (C := C) (E := E) (G := G)
    (some a)).delivered =
    fun _ => none := rfl

@[simp] theorem delivered_call (input : κ) (resume : G input → OracleComp (PartySpec hs C E G)
    (Option α)) :
    (Step.call input resume).delivered = fun _ => none := rfl

/-- The inbox of operator `j` in a round, as `stepRound` builds it. -/
def roundInbox (D : C.Coalition) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step hs C E G α) (j : C.Party) : Mail C E :=
  fun k => if k ∈ D.1 then sent k j else (steps k).delivered j

/-- An honest operator that aborted sends the abort frame to every operator. -/
theorem roundInbox_abort (D : C.Coalition) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step hs C E G α) (j k : C.Party) (hk : k ∉ D.1)
        (habort : steps k = .done none) :
    roundInbox D sent steps j k = some .abort := by
  simp [roundInbox, hk, habort]

end Abort

/-! ## Sequences and the world -/

section World

theorem sequenceFin_bind_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} :
    ∀ {n : ℕ} (X : Fin n → m α) (h : Fin n → α → β),
    OverPermutation.sequenceFin (fun i => X i >>= fun r => pure (h i r)) =
      OverPermutation.sequenceFin X >>= fun rs => pure fun i => h i (rs i)
  | 0, X, h => by
    simp only [OverPermutation.sequenceFin, pure_bind]
    congr 1; funext i; exact i.elim0
  | n + 1, X, h => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [sequenceFin_bind_pure (fun i : Fin n => X i.succ) (fun i => h i.succ)]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun a => bind_congr fun rs => ?_
    congr 1; funext i; cases i using Fin.cases <;> rfl

theorem sequenceFin_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ {n : ℕ} (f : Fin n → α), OverPermutation.sequenceFin (fun i => (pure (f i) : m α)) = pure f
  | 0, f => by
    simp only [OverPermutation.sequenceFin]; congr 1; funext i; exact i.elim0
  | n + 1, f => by
    simp only [OverPermutation.sequenceFin, pure_bind]
    rw [sequenceFin_pure (fun i : Fin n => f i.succ)]
    simp only [pure_bind]
    congr 1; funext i; cases i using Fin.cases <;> rfl

theorem mem_support_sequenceFin_oc {ι : Type} {spec : OracleSpec ι} {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α) (x : Fin n → α), x ∈ support
        (OverPermutation.sequenceFin f) →
      ∀ i, x i ∈ support (f i)
  | 0, f, x, _ => fun i => i.elim0
  | n + 1, f, x, hx => by
    simp only [OverPermutation.sequenceFin, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨a, ha, t, ht, rfl⟩ := hx
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact mem_support_sequenceFin_oc (fun i : Fin n => f i.succ) t ht i

theorem free_sequenceFin {α : Type} {n : ℕ} (f : Fin n → OracleComp (unifSpec + hs) α) :
    free (OverPermutation.sequenceFin f) = OverPermutation.sequenceFin fun i => free (f i) :=
  simulateQ_sequenceFin _ f

end World

section WorldP

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

theorem run_simulateQ_withAddCost_zero {κ : Type} {spec : OracleSpec κ} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) :
    (simulateQ (impl.withAddCost (fun _ => (0 : ℕ))) oa).run = (·, 1) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [WriterT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map,
      WriterT.run_bind, ih, map_bind, QueryImpl.withAddCost_apply]
    simp [AddWriterT.addTell]

theorem world_eq_add :
    prims.world = (QueryImpl.withAddCost (prims.localAnswer + prims.programAnswer :
      QueryImpl (SimulatorSpec (RoSpec hs C)) (StateT hs.QueryCache ProbComp))
      (fun t : (SimulatorSpec (RoSpec hs C)).Domain => match t with
        | .inl (.inl _) => 0
        | .inl (.inr (.inl t)) => if (prims.fixed t).isSome then 0 else 1
        | _ => 1) : QueryImpl (SimulatorSpec (RoSpec hs C)) _) +
      prims.localAnswer.withAddCost (fun _ => (0 : ℕ)) := by
  funext t
  have hL := QueryImpl.withAddCost_apply (prims.localAnswer + prims.programAnswer :
      QueryImpl (SimulatorSpec (RoSpec hs C)) (StateT hs.QueryCache ProbComp))
    (fun t : (SimulatorSpec (RoSpec hs C)).Domain => match t with
      | .inl (.inl _) => 0
      | .inl (.inr (.inl t)) => if (prims.fixed t).isSome then 0 else 1
      | _ => 1)
  have hR := QueryImpl.withAddCost_apply prims.localAnswer (fun _ => (0 : ℕ))
  rcases t with ((t | t | t) | t) | t
  · rw [Primitives.world, QueryImpl.withAddCost_apply]
    exact (hL (.inl (.inl t))).symm
  · rw [Primitives.world, QueryImpl.withAddCost_apply]
    exact (hL (.inl (.inr (.inl t)))).symm
  · rw [Primitives.world, QueryImpl.withAddCost_apply]
    exact (hL (.inl (.inr (.inr t)))).symm
  · rw [Primitives.world, QueryImpl.withAddCost_apply]
    exact (hL (.inr t)).symm
  · rw [Primitives.world, QueryImpl.withAddCost_apply]
    exact (hR t).symm

/-- The free copy costs nothing, from any cache. -/
theorem simulateQ_world_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) (s : hs.QueryCache) :
    (simulateQ prims.world (free oa)).run.run s =
      (fun z => ((z.1, 1), z.2)) <$> (simulateQ prims.localAnswer oa).run s := by
  rw [world_eq_add, simulateQ_free, run_simulateQ_withAddCost_zero, StateT.run_map]

end WorldP

/-! ## The map of the outputs of an execution -/

section Map

variable {α β : Type}

/-- A step with the output under `f`. -/
def Step.map (f : α → β) : Step hs C E G α → Step hs C E G β
  | .done out => .done (out.map f)
  | .wait outbox resume => .wait outbox fun inbox => Option.map f <$> resume inbox
  | .call input resume => .call input fun r => Option.map f <$> resume r

theorem advance_map (f : α → β) (oa : OracleComp (PartySpec hs C E G) (Option α)) :
    advance (Option.map f <$> oa) = Step.map f <$> advance oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    rcases t with (t | outbox) | input
    · have h : ∀ {γ : Type} (g : (unifSpec + hs).Range t → OracleComp (PartySpec hs C E G)
          (Option γ)),
          advance (liftM (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t))) >>=
            g) =
            OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>= fun r => advance
                (g r) :=
        fun g => rfl
      rw [map_bind, h, h, map_bind]
      simp only [ih]
    · rw [map_bind]
      rfl
    · rw [map_bind]
      rfl

theorem Step.outbox_map (f : α → β) (s : Step hs C E G α) : (Step.map f s).outbox = s.outbox := by
  cases s <;> rfl

theorem Step.delivered_map (f : α → β) (s : Step hs C E G α) :
    (Step.map f s).delivered = s.delivered := by
  rcases s with (_ | _) | _ | _ <;> rfl

theorem Step.isDone_map (f : α → β) (s : Step hs C E G α) : (Step.map f s).isDone = s.isDone := by
  cases s <;> rfl

theorem Step.output_map (f : α → β) (s : Step hs C E G α) :
    (Step.map f s).output = s.output.map f := by
  cases s <;> rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem startSteps_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (f : α → β) (program : C.Party → PartyM hs C E G α) :
    startSteps Ro D (fun i => f <$> program i) =
      (fun steps i => Step.map f (steps i)) <$> startSteps Ro D program := by
  unfold startSteps
  have h : ∀ i : C.Party, (if i ∈ D.1 then pure (Step.done none) else
      Ro.honest (advance (f <$> program i).run)) =
      ((if i ∈ D.1 then pure (Step.done none) else Ro.honest (advance (program i).run)) >>=
        fun s => pure (Step.map f s)) := by
    intro i
    split_ifs
    · simp [Step.map]
    · rw [OptionT.run_map, advance_map, hRo, map_eq_bind_pure_comp]
      rfl
  simp only [h]
  rw [sequenceFin_bind_pure, map_eq_bind_pure_comp]
  rfl

theorem sequenceFin_map_bind {γ δ ε : Type} {n : ℕ} (X : Fin n → m γ) (g : γ → δ)
    (k : (Fin n → δ) → m ε) :
    (OverPermutation.sequenceFin X >>= fun rs => k fun i => g (rs i)) =
      OverPermutation.sequenceFin (fun j => g <$> X j) >>= k := by
  have h' : (fun j => g <$> X j) = fun j => X j >>= fun r => pure (g r) := by
    funext j
    rw [map_eq_bind_pure_comp]
    rfl
  rw [h', sequenceFin_bind_pure, bind_assoc]
  simp only [pure_bind]

theorem stepRound_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (A : NetAdversary hs C E) (f : α → β) (state : A.State)
    (steps : C.Party → Step hs C E G α) :
    stepRound Ro D A state (fun i => Step.map f (steps i)) =
      (fun r => (r.1, (fun i => Step.map f (r.2.1 i)), r.2.2)) <$> stepRound Ro D A state steps :=
          by
  unfold stepRound
  simp only [Step.outbox_map, Step.delivered_map]
  simp only [map_bind, map_pure]
  refine bind_congr fun r => ?_
  rw [sequenceFin_map_bind (g := Step.map f) (k := fun steps' => pure (r.1, steps', r.2))]
  congr 2
  funext j
  cases hs : steps j with
  | done out => simp [Step.map]
  | wait outbox resume =>
    simp only [Step.map]
    split_ifs
    · simp [Step.map]
    · rw [advance_map, hRo]
  | call input resume => simp [Step.map]

theorem executeRounds_map (Ro : Roles hs m) (hRo : ∀ {γ δ : Type} (g : γ → δ)
      (oa : OracleComp (unifSpec + hs) γ), Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (A : NetAdversary hs C E) (f : α → β) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α),
    executeRounds Ro D A fuel state (fun i => Step.map f (steps i)) =
      (fun r => (r.1, fun i => (r.2 i).map f)) <$> executeRounds Ro D A fuel state steps
  | 0, state, steps => by simp [executeRounds, Step.output_map]
  | fuel + 1, state, steps => by
    simp only [executeRounds, Step.isDone_map]
    split_ifs
    · simp [Step.output_map]
    · rw [stepRound_map Ro hRo, map_bind, bind_map_left]
      refine bind_congr fun r => ?_
      exact executeRounds_map Ro hRo D A f fuel r.1 r.2.1

/-- The honest role of the world commutes with a map.
It is the hypothesis of the map lemmas. -/
theorem worldRoles_honest_map {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ) :
    (worldRoles (hs := hs)).honest (g <$> oa) = g <$> (worldRoles (hs := hs)).honest oa := by
  simp only [worldRoles, map_eq_bind_pure_comp, free_bind, Function.comp_def, free_pure]

end Map

/-!
## The lazy random oracle

`H` reorders freely, a repeated query returns the cached answer, and the cache only grows.
Each fact holds from every starting cache.
-/

section Cache

variable {σ : Type}

local notation "CacheM" => StateT σ ProbComp

/-- Two computations commute when, from every cache, the two orders give the same distribution of
the pair of results and the final cache. -/
def Commutes {α β : Type} (x : CacheM α) (y : CacheM β) : Prop :=
  ∀ s, (do let a ← x; let b ← y; pure (a, b)).run s =ᵈ (do let b ← y; let a ← x; pure (a, b)).run s

theorem evalDist_run_bind_congr {α β : Type} (m : CacheM α) {f g : α → CacheM β}
    (h : ∀ a s, (f a).run s =ᵈ (g a).run s) (s : σ) :
    (m >>= f).run s =ᵈ (m >>= g).run s := by
  simp only [StateT.run_bind]
  exact EvalDistEq.bind_right _ fun p => h p.1 p.2

theorem evalDist_run_bind_of_eq {α β : Type} {m₁ m₂ : CacheM α} (f : α → CacheM β)
    (s : σ) (h : m₁.run s =ᵈ m₂.run s) :
    (m₁ >>= f).run s =ᵈ (m₂ >>= f).run s := by
  rw [StateT.run_bind, StateT.run_bind]
  exact h.bind_left _

theorem Commutes.bind {α β γ : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (k : α → β → CacheM γ) (s : σ) :
    (do let a ← x; let b ← y; k a b).run s =ᵈ (do let b ← y; let a ← x; k a b).run s := by
  have e1 : (do let a ← x; let b ← y; k a b) =
      ((do let a ← x; let b ← y; pure (a, b)) >>= fun p => k p.1 p.2) := by simp [bind_assoc]
  have e2 : (do let b ← y; let a ← x; k a b) =
      ((do let b ← y; let a ← x; pure (a, b)) >>= fun p => k p.1 p.2) := by simp [bind_assoc]
  rw [e1, e2]
  exact evalDist_run_bind_of_eq _ s (h s)

theorem Commutes.symm {α β : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y) :
    Commutes y x := fun s => (h.bind (fun a b => pure (b, a)) s).symm

theorem Commutes.map_left {α α' β : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (f : α → α') : Commutes (f <$> x) y := fun s => by
  have e1 : (do let a ← f <$> x; let b ← y; pure (a, b)) =
      (do let a ← x; let b ← y; pure (f a, b)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  have e2 : (do let b ← y; let a ← f <$> x; pure (a, b)) =
      (do let b ← y; let a ← x; pure (f a, b)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  rw [e1, e2]
  exact h.bind (fun a b => pure (f a, b)) s

theorem Commutes.map_right {α β β' : Type} {x : CacheM α} {y : CacheM β} (h : Commutes x y)
    (f : β → β') : Commutes x (f <$> y) := (h.symm.map_left f).symm

theorem commutes_pure {α β : Type} (x : CacheM α) (b : β) : Commutes x (pure b) := fun s => by
  have e : (do let b' ← (pure b : CacheM β); let a ← x; pure (a, b')) =
      (do let a ← x; let b' ← (pure b : CacheM β); pure (a, b')) := by
    rw [pure_bind]
    exact (bind_congr fun a => (pure_bind b fun b' => (pure (a, b') : CacheM (α × β)))).symm
  rw [e]

theorem Commutes.bind_right {α β γ : Type} {x : CacheM α} {y : CacheM β} {g : β → CacheM γ}
    (h : Commutes x y) (hg : ∀ b, Commutes x (g b)) : Commutes x (y >>= g) := fun s => by
  have e1 : (do let a ← x; let c ← y >>= g; pure (a, c)) =
      (do let a ← x; let b ← y; (g b >>= fun c => pure (a, c))) := by simp only [bind_assoc]
  have e2 : (do let c ← y >>= g; let a ← x; pure (a, c)) =
      (do let b ← y; (do let c ← g b; let a ← x; pure (a, c))) := by simp only [bind_assoc]
  rw [e1, e2]
  exact (h.bind (fun a b => g b >>= fun c => pure (a, c)) s).trans
    (evalDist_run_bind_congr y (fun b s' => hg b s') s)

theorem Commutes.bind_left {α β γ : Type} {x : CacheM α} {f : α → CacheM β} {y : CacheM γ}
    (h : Commutes x y) (hf : ∀ a, Commutes (f a) y) : Commutes (x >>= f) y :=
  (h.symm.bind_right fun a => (hf a).symm).symm

theorem commutes_simulateQ {κ : Type} {spec : OracleSpec κ} (I : QueryImpl spec CacheM)
    (hI : ∀ t t', Commutes (I t) (I t')) {α β : Type} (oa : OracleComp spec α)
    (ob : OracleComp spec β) : Commutes (simulateQ I oa) (simulateQ I ob) := by
  have hquery : ∀ t {β : Type} (ob : OracleComp spec β), Commutes (I t) (simulateQ I ob) := by
    intro t β ob
    induction ob using OracleComp.inductionOn with
    | pure b => rw [simulateQ_pure]; exact commutes_pure (I t) b
    | query_bind t' k ih =>
        rw [simulateQ_bind, simulateQ_query]
        exact ((hI t t').map_right _).bind_right ih
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact (commutes_pure (simulateQ I ob) a).symm
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_query]
      exact ((hquery t ob).map_left _).bind_left ih

section RandomOracle

variable {Dom : Type} {spec : OracleSpec Dom} [DecidableEq Dom] [∀ t, SampleableType (spec.Range t)]

theorem run_liftM_stateT {α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = p >>= fun a => pure (a, s) := rfl

theorem commutes_lift_lift {α β : Type} (p : ProbComp α) (q : ProbComp β) :
    Commutes (StateT.lift p : StateT σ ProbComp α) (StateT.lift q) := fun s => by
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

theorem commutes_lift_randomOracle {α : Type} (p : ProbComp α) (x : Dom) :
    Commutes (StateT.lift p : StateT spec.QueryCache ProbComp α) (spec.randomOracle x) :=
  fun s => by
  simp only [randomOracle.apply_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
    pure_bind, StateT.run_get]
  rcases hs : s x with _ | u
  · simp only [StateT.run_bind, StateT.run_modifyGet, bind_assoc, pure_bind]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · simp only [StateT.run_pure, pure_bind, EvalDistEq.refl]

theorem commutes_randomOracle_randomOracle (x y : Dom) :
    Commutes (spec.randomOracle x) (spec.randomOracle y) := fun s => by
  simp only [randomOracle.apply_eq, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind, StateT.run_get]
  by_cases hxy : x = y
  · subst hxy
    rcases hs : s x with _ | u
    · simp only [StateT.run_bind, StateT.run_modifyGet, bind_assoc, pure_bind,
        QueryCache.cacheQuery_self, StateT.run_pure, EvalDistEq.refl]
    · simp only [StateT.run_pure, pure_bind, hs, EvalDistEq.refl]
  · rcases hs : s x with _ | u <;> rcases ht : s y with _ | v <;>
      simp only [StateT.run_bind, StateT.run_modifyGet, bind_assoc, pure_bind, StateT.run_pure,
        run_liftM_stateT, QueryCache.cacheQuery_of_ne _ _ hxy,
        QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy), hs, ht, EvalDistEq.refl]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    simp only [QueryCache.cacheQuery_comm s hxy, EvalDistEq.refl]

end RandomOracle

end Cache

section LazyOracle

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- A step of the world is a sampling that ignores the cache, or a map of one query of `H`. -/
def IsAtom {α : Type} (m : StateT hs.QueryCache ProbComp α) : Prop :=
  (∃ p : ProbComp α, m = StateT.lift p) ∨
    ∃ (x : ι) (f : hs.Range x → α), m = f <$> hs.randomOracle x

omit [∀ t, SampleableType (hs.Range t)] in
theorem commutes_of_isAtom [∀ t, SampleableType (hs.Range t)] {α β : Type}
    {x : StateT hs.QueryCache ProbComp α} {y : StateT hs.QueryCache ProbComp β} (hx : IsAtom x)
    (hy : IsAtom y) : Commutes x y := by
  rcases hx with ⟨p, rfl⟩ | ⟨a, f, rfl⟩ <;> rcases hy with ⟨q, rfl⟩ | ⟨b, g, rfl⟩
  · exact commutes_lift_lift p q
  · exact (commutes_lift_randomOracle p b).map_right g
  · exact ((commutes_lift_randomOracle q a).map_right f).symm
  · exact ((commutes_randomOracle_randomOracle a b).map_left f).map_right g

theorem isAtom_pure {α : Type} (a : α) : IsAtom (pure a : StateT hs.QueryCache ProbComp α) :=
  .inl ⟨pure a, StateT.ext fun s => by simp [StateT.run_lift]⟩

theorem IsAtom.map {α β : Type} {m : StateT hs.QueryCache ProbComp α} (h : IsAtom m)
    (g : α → β) : IsAtom (g <$> m) := by
  rcases h with ⟨p, rfl⟩ | ⟨x, f, rfl⟩
  · exact .inl ⟨g <$> p, StateT.ext fun s => by simp [StateT.run_lift]⟩
  · exact .inr ⟨x, g ∘ f, by rw [Functor.map_map]; rfl⟩

/-- The inputs of `H` that the table answers. -/
def IsFixed (q : ι) : Prop := (prims.fixed q).isSome

theorem hashAnswer_of_isFixed {q : ι} {u : hs.Range q} (h : prims.fixed q = some u) :
    prims.hashAnswer q = pure u := by
  simp [Primitives.hashAnswer, Dkg.hashAnswer, h]

theorem hashAnswer_of_not_isFixed {q : ι} (h : ¬ IsFixed prims q) :
    prims.hashAnswer q = hs.randomOracle q := by
  have h' : prims.fixed q = none := by simpa [IsFixed] using h
  simp [Primitives.hashAnswer, Dkg.hashAnswer, h']

theorem isAtom_hashAnswer (q : ι) : IsAtom (prims.hashAnswer q) := by
  by_cases h : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    rw [hashAnswer_of_isFixed prims hu]
    exact isAtom_pure _
  · rw [hashAnswer_of_not_isFixed prims h]
    exact .inr ⟨q, id, (id_map _).symm⟩

/-- A step of the local oracles of the claims is an atom. -/
theorem isAtom_dkgLocalAnswer (t : (unifSpec + hs).Domain) :
    IsAtom (Dkg.localAnswer prims.fixed t) := by
  rcases t with n | x
  · exact .inl ⟨_, rfl⟩
  · exact isAtom_hashAnswer prims x

/-- Two steps of the local oracles commute.
A step of `PRG` is the stream of `real`, so it is a run of atoms and not one atom. -/
theorem commutes_localAnswer (t t' : (LocalSpec hs C).Domain) :
    Commutes (prims.localAnswer t) (prims.localAnswer t') := by
  rw [Primitives.localAnswer_eq_streamLocal]
  exact commutes_simulateQ _ (fun u u' => commutes_of_isAtom (isAtom_dkgLocalAnswer prims u)
    (isAtom_dkgLocalAnswer prims u')) _ _

theorem isAtom_localAnswer (t : (LocalSpec hs C).Domain) : IsAtom (prims.localAnswer t) := by
  rcases t with n | x | x
  · exact .inl ⟨_, rfl⟩
  · exact isAtom_hashAnswer prims x
  · have h := (isAtom_hashAnswer prims (prims.streamCell x.1.2)).map
      (fun d => prims.aes.eval (prims.decode x.1.2 d) x.2)
    rw [map_eq_bind_pure_comp] at h
    exact h

/-- Two computations are the same in the world when, from every cache, they give the same
distribution of the result and the final cache. -/
def SameRun {α : Type} (oa ob : OracleComp (LocalSpec hs C) α) : Prop :=
  ∀ s, (simulateQ (prims.localAnswer) oa).run s =ᵈ (simulateQ (prims.localAnswer) ob).run s

/-- Lazy sampling.
Two computations in the local oracles commute in distribution. -/
theorem sameRun_swap {α β γ : Type} (oa : OracleComp (LocalSpec hs C) α) (ob : OracleComp
    (LocalSpec hs C) β)
    (k : α → β → OracleComp (LocalSpec hs C) γ) :
    SameRun prims (do let a ← oa; let b ← ob; k a b) (do let b ← ob; let a ← oa; k a b) := by
  intro s
  simp only [simulateQ_bind]
  exact (commutes_simulateQ _ (commutes_localAnswer prims) oa ob).bind _ s

theorem SameRun.refl {α : Type} (oa : OracleComp (LocalSpec hs C) α) : SameRun prims oa oa := fun _
    => .rfl

variable {prims}

theorem SameRun.symm {α : Type} {oa ob : OracleComp (LocalSpec hs C) α} (h : SameRun prims oa ob) :
    SameRun prims ob oa := fun s => (h s).symm

theorem SameRun.trans {α : Type} {oa ob oc : OracleComp (LocalSpec hs C) α}
    (h : SameRun prims oa ob)
    (h' : SameRun prims ob oc) : SameRun prims oa oc := fun s => (h s).trans (h' s)

theorem SameRun.bind {α β : Type} {oa ob : OracleComp (LocalSpec hs C) α}
    {f g : α → OracleComp (LocalSpec hs C) β}
    (h : SameRun prims oa ob) (hfg : ∀ a, SameRun prims (f a) (g a)) : SameRun prims (oa >>= f)
        (ob >>= g) :=
  fun s => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h s).bind fun p => hfg p.1 p.2

theorem SameRun.of_eq {α : Type} {oa ob : OracleComp (LocalSpec hs C) α}
    (h : oa = ob) : SameRun prims oa ob :=
  h ▸ SameRun.refl prims oa

theorem SameRun.bind_right {α β : Type} (oa : OracleComp (LocalSpec hs C) α)
    {f g : α → OracleComp (LocalSpec hs C) β}
    (hfg : ∀ a, SameRun prims (f a) (g a)) : SameRun prims (oa >>= f) (oa >>= g) :=
  (SameRun.refl prims oa).bind hfg

theorem SameRun.map {α β : Type} {oa ob : OracleComp (LocalSpec hs C) α} (h : SameRun prims oa ob)
    (f : α → β) :
    SameRun prims (f <$> oa) (f <$> ob) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind fun a => SameRun.refl prims _

/-- Equal runs from the empty cache give equal outputs. -/
theorem SameRun.run'_eq {α : Type} {oa ob : OracleComp (LocalSpec hs C) α}
    (h : SameRun prims oa ob) :
    (simulateQ (prims.localAnswer) oa).run' ∅ =ᵈ (simulateQ (prims.localAnswer) ob).run' ∅ := by
  simp only [StateT.run'_eq]
  exact (h ∅).map Prod.fst

variable (prims)

/-- The steps of `n` operators reorder in distribution, each with its own continuation. -/
theorem sameRun_sequenceFin_dep {β₁ β₂ γ : Type} :
    ∀ {n : ℕ} (A : Fin n → OracleComp (LocalSpec hs C) β₁) (B : Fin n → β₁ → OracleComp
        (LocalSpec hs C) β₂)
      (m : Fin n → β₁ → β₂ → γ),
    SameRun prims
      (OverPermutation.sequenceFin fun j => do let u ← A j; let v ← B j u; pure (m j u v))
      (do
        let x ← OverPermutation.sequenceFin A
        let y ← OverPermutation.sequenceFin fun j => B j (x j)
        pure fun j => m j (x j) (y j))
  | 0, A, B, m => by
      simp only [OverPermutation.sequenceFin, pure_bind]
      have : (fun j : Fin 0 => m j (Fin.elim0 j) (Fin.elim0 j)) = Fin.elim0 := funext fun j =>
          j.elim0
      rw [this]
      exact SameRun.refl _ _
  | n + 1, A, B, m => by
      simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
      refine SameRun.bind_right (A 0) fun u => ?_
      refine (SameRun.bind_right (B 0 u) fun v =>
        (sameRun_sequenceFin_dep (fun i : Fin n => A i.succ) (fun i => B i.succ)
          (fun i => m i.succ)).bind fun t => SameRun.refl _ _).trans ?_
      simp only [bind_assoc, pure_bind]
      refine (sameRun_swap prims (B 0 u) (OverPermutation.sequenceFin fun i : Fin n => A i.succ)
          _).trans ?_
      refine SameRun.bind_right _ fun x => ?_
      simp only [Fin.cases_zero, Fin.cases_succ]
      refine SameRun.bind_right _ fun v => SameRun.bind_right _ fun y => ?_
      have : (Fin.cases (m 0 u v) fun j => m j.succ (x j) (y j) : Fin (n + 1) → γ) =
          fun j => m j (Fin.cases u x j) (Fin.cases v y j) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [this]
      exact SameRun.refl _ _


/-- A cached input of a random-oracle domain returns its cached answer and keeps the cache. -/
theorem hashAnswer_run_cached {q : ι} (h : ¬ IsFixed prims q) {s : hs.QueryCache}
    {u : hs.Range q} (hs : s q = some u) : (prims.hashAnswer q).run s = pure (u, s) := by
  rw [hashAnswer_of_not_isFixed prims h, OracleSpec.randomOracle,
    QueryImpl.withCaching_run_some _ hs]

/-- After a query of a random-oracle domain, the cache holds its answer. -/
theorem hashAnswer_cached {q : ι} (h : ¬ IsFixed prims q) (s : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer q).run s), z.2 q = some z.1 := by
  rw [hashAnswer_of_not_isFixed prims h, OracleSpec.randomOracle]
  rcases hs : s q with _ | u
  · rw [QueryImpl.withCaching_run_none _ hs]
    intro z hz
    rw [support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryImpl.withCaching_run_some _ hs]
    intro z hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs

/-- A repeated query of `H` returns the first answer. -/
theorem hashAnswer_dup (q : ι) {γ : Type}
    (f : hs.Range q → hs.Range q → StateT hs.QueryCache ProbComp γ) :
    (prims.hashAnswer q >>= fun a => prims.hashAnswer q >>= fun b => f a b) =
      prims.hashAnswer q >>= fun a => f a a := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    simp [hashAnswer_of_isFixed prims hu]
  · rw [hashAnswer_of_not_isFixed prims hq]
    refine StateT.ext fun s => ?_
    rcases hs : s q with _ | u
    · simp only [StateT.run_bind]
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hs]
      simp only [bind_map_left]
      refine bind_congr fun a => ?_
      rw [QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _)]
      simp
    · simp only [StateT.run_bind]
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs]
      simp [hs]

theorem simulateQ_localAnswer_liftComp {α : Type} (oa : OracleComp (RoSpec hs C) α) :
    simulateQ prims.localAnswer (liftComp oa (LocalSpec hs C)) =
      simulateQ (prims.hashAnswer + prims.prgAnswer) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, simulateQ_bind]
    simp only [ih]
    congr 1

/-- An implementation whose steps only add entries to the cache. -/
def Grows {κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec
    (StateT hs.QueryCache ProbComp)) : Prop :=
  ∀ t s, ∀ z ∈ support ((impl t).run s), s ≤ z.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Grows.simulateQ {κ : Type} {spec : OracleSpec κ}
    {impl : QueryImpl spec (StateT hs.QueryCache ProbComp)}
    (h : Grows impl) {α : Type} (oa : OracleComp spec α) :
    ∀ s, ∀ z ∈ support ((simulateQ impl oa).run s), s ≤ z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact (h t s p hp).trans (ih p.1 p.2 z hz)

theorem grows_hashAnswer : Grows prims.hashAnswer := by
  intro q s z hz
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hu, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  · rw [hashAnswer_of_not_isFixed prims hq, OracleSpec.randomOracle] at hz
    rcases hs : s q with _ | u
    · rw [QueryImpl.withCaching_run_none _ hs, support_map] at hz
      obtain ⟨v, -, rfl⟩ := hz
      exact QueryCache.le_cacheQuery _ hs
    · rw [QueryImpl.withCaching_run_some _ hs, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl

theorem grows_dkgLocalAnswer : Grows (Dkg.localAnswer prims.fixed) := by
  rintro (n | q) s z hz
  · simp [Dkg.localAnswer, unifFwdImpl] at hz
    obtain ⟨_, rfl⟩ := hz
    exact le_rfl
  · exact grows_hashAnswer prims q s z hz

theorem grows_localAnswer : Grows prims.localAnswer := by
  rintro (n | q | x) s z hz
  · exact grows_dkgLocalAnswer prims (.inl n) s z hz
  · exact grows_hashAnswer prims q s z hz
  · simp [Primitives.localAnswer, Primitives.prgAnswer] at hz
    obtain ⟨p, cache, hp, rfl⟩ := hz
    exact grows_hashAnswer prims _ s (p, cache) hp

omit [∀ t, SampleableType (hs.Range t)] in
theorem grows_programAnswer : Grows prims.programAnswer := by
  rintro ⟨t | t, u⟩ s z hz
  · simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
      pure_bind] at hz
    split_ifs at hz with h
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      have : (s t).isNone := by simp_all
      exact QueryCache.le_cacheQuery _ (Option.isNone_iff_eq_none.mp this)
  · simp only [Primitives.programAnswer, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl

theorem grows_worldAnswer : Grows prims.worldAnswer := by
  rintro ((t | t) | t)
  · exact grows_localAnswer prims t
  · exact grows_programAnswer prims t
  · exact grows_localAnswer prims t

end LazyOracle

/-!
## The honest network

With no corrupt operator and the honest adversary, an execution is one computation in the local
oracles on the free copy.
-/

section Honest

variable {α : Type}

@[simp] theorem noCoalition_val : (noCoalition (C := C)).1 = ∅ := rfl

/-- One step of the honest network, which is `stepRound` with no corrupt operator. -/
def honestStep (steps : C.Party → Step hs C E G α) :
    OracleComp (unifSpec + hs) (C.Party → Step hs C E G α) :=
  OverPermutation.sequenceFin fun j => match steps j with
    | .done out => pure (Step.done out)
    | .wait _ resume => advance (resume fun k => (steps k).delivered j)
    | .call _ _ => pure (Step.done none)

/-- At most `fuel` steps of the honest network. -/
def honestRounds : ℕ → (C.Party → Step hs C E G α) → OracleComp (unifSpec + hs) (C.Party → Option α)
  | 0, steps => pure fun i => (steps i).output
  | fuel + 1, steps =>
    if ∀ i, (steps i).isDone then pure fun i => (steps i).output else
      honestStep steps >>= honestRounds fuel

/-- The first steps of the honest programs. -/
def honestStart (program : C.Party → PartyM hs C E G α) :
    OracleComp (unifSpec + hs) (C.Party → Step hs C E G α) :=
  OverPermutation.sequenceFin fun i => advance (program i).run

@[simp] theorem worldRoles_adversary_pure {β : Type} (b : β) :
    (worldRoles (hs := hs)).adversary (pure b) = pure b :=
  rfl

@[simp] theorem worldRoles_honest {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (worldRoles (hs := hs)).honest oa = free oa := rfl

@[simp] theorem honestNet_round (state : (honestNet (hs := hs) (C := C) (E := E)).State)
    (sent : C.Party → C.Party → Option (Msg E)) :
    (honestNet (hs := hs) (C := C) (E := E)).round state sent = pure ((), fun _ _ => none) := rfl

/-- One step with the honest adversary is one step of the honest network on the free copy. -/
theorem stepRound_honest (state : (honestNet (hs := hs) (C := C) (E := E)).State)
    (steps : C.Party → Step hs C E G α) :
    stepRound worldRoles noCoalition honestNet state steps =
      (fun s => (state, s, fun _ _ => none)) <$> free (honestStep steps) := by
  unfold stepRound honestStep
  simp only [honestNet_round, free_sequenceFin, noCoalition_val, Finset.notMem_empty, ite_false]
  erw [worldRoles_adversary_pure, pure_bind]
  rw [map_eq_bind_pure_comp]
  congr 2
  funext j
  cases steps j <;> rfl

/-- The honest execution is the honest network on the free copy. -/
theorem executeRounds_honest (state : (honestNet (hs := hs) (C := C) (E := E)).State) :
    ∀ (fuel : ℕ) (steps : C.Party → Step hs C E G α),
    executeRounds worldRoles noCoalition honestNet fuel state steps =
      (fun o => (state, o)) <$> free (honestRounds fuel steps)
  | 0, steps => by simp [executeRounds, honestRounds]
  | fuel + 1, steps => by
    unfold executeRounds honestRounds
    by_cases h : ∀ i, (steps i).isDone
    · rw [ite_eq_left (by simpa using h), ite_eq_left h]
      simp
    · rw [ite_eq_right (by simpa using h), ite_eq_right h, stepRound_honest]
      simp only [bind_map_left, free_bind, map_bind]
      exact bind_congr fun steps' => executeRounds_honest state fuel steps'

theorem startSteps_honest (program : C.Party → PartyM hs C E G α) :
    startSteps worldRoles noCoalition program = free (honestStart program) := by
  simp [startSteps, honestStart, free_sequenceFin]

/-- A phase with no corrupt operator and the honest adversary. -/
theorem executePhase_honest (fuel : ℕ) (program : C.Party → PartyM hs C E G α) :
    executePhase worldRoles noCoalition (honestNet (hs := hs) (C := C) (E := E)) fuel () program =
      (fun o => ((), o)) <$> free (honestStart program >>= honestRounds fuel) := by
  unfold executePhase
  rw [startSteps_honest]
  simp only [free_bind, map_bind]
  exact bind_congr fun steps => executeRounds_honest () fuel steps

theorem honestRounds_succ (fuel : ℕ) (steps : C.Party → Step hs C E G α)
    (h : ¬ ∀ i, (steps i).isDone) :
    honestRounds (fuel + 1) steps = honestStep steps >>= honestRounds fuel := by
  simp [honestRounds, h]

/-- An inbox with no abort frame passes the check of `exchange`. -/
theorem exchangeResume_of_no_abort (f : Mail C E → PartyM hs C E G α) (inbox : Mail C E)
    (h : ∀ k, Msg.isAbort (inbox k) = false) : exchangeResume f inbox = (f inbox).run := by
  have : (C.parties.any fun j => Msg.isAbort (inbox j)) = false := by simp [h]
  simp [exchangeResume, this]

/-- A round of operators that all wait in `exchange`.
Each one resumes with the messages to it. -/
theorem honestStep_exchange (outbox : C.Party → Mail C E) (f : C.Party → Mail C E → PartyM hs C E G
    α) :
    honestStep (fun i => .wait (outbox i) (exchangeResume (f i))) =
      OverPermutation.sequenceFin fun j => advance (exchangeResume (f j) fun k => outbox k j) :=
  rfl

end Honest

/-!
## Identical until bad

Two implementations that agree on every state outside a bad set, where the bad set is closed
under both, are within the probability of the bad set.
-/

/-!
## Identical until bad

Two implementations that agree on every state outside a bad set, where the bad set is closed
under both, are within the probability of the bad set.
-/

section Coupling

variable {κ : Type} {spec : OracleSpec κ} {σ α : Type}

/-- Two games whose good parts accept with the same probability differ by at most the larger
probability of their bad events. -/
theorem abs_probEvent_sub_le_of_eq_until_bad {β γ : Type} (mx : ProbComp β) (my : ProbComp γ)
    (A bad₁ : β → Prop) (B bad₂ : γ → Prop)
    (h : Pr{let a ← mx}[A a ∧ ¬ bad₁ a] = Pr{let b ← my}[B b ∧ ¬ bad₂ b]) :
    |Pr{let z ← mx}[A z].toReal - Pr{let z ← my}[B z].toReal| ≤
      max Pr{let z ← mx}[bad₁ z].toReal Pr{let z ← my}[bad₂ z].toReal := by
  have split : ∀ {δ : Type} (mz : ProbComp δ) (P bad : δ → Prop),
      Pr{let a ← mz}[P a ∧ ¬ bad a].toReal ≤ Pr{let z ← mz}[P z].toReal ∧
        Pr{let z ← mz}[P z].toReal ≤ Pr{let a ← mz}[P a ∧ ¬ bad a].toReal + Pr{let z ← mz}[bad
            z].toReal := by
    intro δ mz P bad
    constructor
    · exact ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_mono _ _ _ fun a ha => ha.1)
    · rw [← ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩) ?_
      refine le_trans (prEvent_mono _ _ _ fun a ha => ?_) (prEvent_or_le mz _ bad)
      by_cases hb : bad a
      · exact Or.inr hb
      · exact Or.inl ⟨ha, hb⟩
  obtain ⟨hA₁, hA₂⟩ := split mx A bad₁
  obtain ⟨hB₁, hB₂⟩ := split my B bad₂
  rw [h] at hA₁ hA₂
  rw [abs_le]
  constructor <;> linarith [le_max_left Pr{let z ← mx}[bad₁ z].toReal Pr{let z ← my}[bad₂ z].toReal,
    le_max_right Pr{let z ← mx}[bad₁ z].toReal Pr{let z ← my}[bad₂ z].toReal]

theorem runWorld_map [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {β γ : Type}
    (prims : Primitives hs C) (f : β → γ) (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    prims.runWorld (f <$> oa) = (fun r => (f r.1, r.2)) <$> prims.runWorld oa := by
  simp only [Primitives.runWorld, simulateQ_map, StateT.run'_eq, WriterT.run_map, StateT.run_map,
      Functor.map_map]
  erw [Functor.map_map]
  rfl

/-- Identical until bad in the world.
Each game outputs its decision and a bad flag.
When the two games output `true` with no bad flag with the same probability, their acceptance
differs by at most the larger probability of the bad flag. -/
theorem abs_accepts_sub_le_of_eq_until_bad [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (prims : Primitives hs C) (oa ob : OracleComp (WorldSpec (RoSpec hs C)) (Bool × Bool))
    (h : Pr{let r ← prims.runWorld oa}[r.1 = (true, false)] =
      Pr{let r ← prims.runWorld ob}[r.1 = (true, false)]) :
    |prims.accepts (Prod.fst <$> oa) - prims.accepts (Prod.fst <$> ob)| ≤
      max Pr{let r ← prims.runWorld oa}[r.1.2 = true].toReal
        Pr{let r ← prims.runWorld ob}[r.1.2 = true].toReal := by
  unfold Primitives.accepts
  rw [runWorld_map, runWorld_map, prEvent_map, prEvent_map]
  refine abs_probEvent_sub_le_of_eq_until_bad _ _ _ _ _ _ ?_
  convert h using 3 <;> funext r <;> simp [Prod.ext_iff]

end Coupling

/-! ### Runs with a fixed `H`

Every run of a local computation is a possible run with `H` fixed to any `h` that
agrees with the final cache. -/

section Fixed

variable (prims : Primitives hs C)

/-- The oracles with `H` fixed to `h`. -/
def fixedImpl (h : (t : ι) → hs.Range t) : QueryImpl (RoSpec hs C) Id :=
  (fun (t : ι) => (pure (h t) : Id (hs.Range t))) +
    (fun (x : PrgInput C) =>
      (pure (prims.aes.eval (prims.decode x.1.2 (h (prims.streamCell x.1.2))) x.2) : Id Bit))

/-- A computation with `H` fixed to `h`. -/
def D (h : (t : ι) → hs.Range t) {α : Type} (oa : OracleComp (RoSpec hs C) α) : α :=
  Id.run (simulateQ (fixedImpl prims h) oa)

/-- The local oracles with `H` fixed to `h`, and private sampling. -/
def fixedLocal (h : (t : ι) → hs.Range t) : QueryImpl (LocalSpec hs C) ProbComp :=
  ((fun n => OracleComp.lift (OracleSpec.query (spec := unifSpec) n)) :
      QueryImpl unifSpec ProbComp) +
    ((fun t => pure (fixedImpl prims h t)) : QueryImpl (RoSpec hs C) ProbComp)

/-- `h` is the table on the inputs that the table answers. -/
def Good (h : (t : ι) → hs.Range t) : Prop := ∀ t u, prims.fixed t = some u → h t = u

def Agrees (h : (t : ι) → hs.Range t) (s : hs.QueryCache) : Prop :=
  ∀ t v, s t = some v → h t = v

/-- The cache has no input of the table. -/
def NoMpc (s : hs.QueryCache) : Prop := ∀ t, (prims.fixed t).isSome → s t = none

/-- The cache as a function, with the table on the inputs that the table answers. -/
def hashOf [∀ t, SampleableType (hs.Range t)] (s : hs.QueryCache) : (t : ι) → hs.Range t :=
  fun t => match prims.fixed t with
    | some u => u
    | none => (s t).getD (Classical.arbitrary _)

theorem good_hashOf [∀ t, SampleableType (hs.Range t)] (s : hs.QueryCache) :
    Good prims (hashOf prims s) := fun t u hu => by
  simp [hashOf, hu]

theorem agrees_hashOf [∀ t, SampleableType (hs.Range t)] {s : hs.QueryCache}
    (hn : NoMpc prims s) : Agrees (hashOf prims s) s := fun t v ht => by
  rcases hf : prims.fixed t with _ | u
  · simp [hashOf, hf, ht]
  · rw [hn t (by simp [hf])] at ht
    cases ht

theorem noMpc_empty : NoMpc prims (∅ : hs.QueryCache) := fun _ _ => rfl

variable {prims}

theorem Agrees.mono {h : (t : ι) → hs.Range t} {s s' : hs.QueryCache} (hle : s ≤ s')
    (ha : Agrees h s') : Agrees h s := fun q v hq => ha q v (hle hq)

theorem randomOracle_support [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (q : ι)
    (s : hs.QueryCache) (p : hs.Range q × hs.QueryCache)
    (hp : p ∈ support ((hs.randomOracle q).run s)) :
    s ≤ p.2 ∧ p.2 q = some p.1 ∧ ∀ q', q' ≠ q → p.2 q' = s q' := by
  rcases hs : s q with _ | u
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hs] at hp
    erw [support_map, Set.mem_image] at hp
    obtain ⟨u, _, rfl⟩ := hp
    exact ⟨QueryCache.le_cacheQuery _ hs, by simp,
      fun q' hq' => by simp [QueryCache.cacheQuery_of_ne _ _ hq']⟩
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs] at hp
    simp at hp
    subst hp
    exact ⟨le_rfl, hs, fun _ _ => rfl⟩

theorem hashAnswer_support [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (q : ι)
    (s : hs.QueryCache) (p : hs.Range q × hs.QueryCache)
    (hp : p ∈ support ((prims.hashAnswer q).run s)) :
    s ≤ p.2 ∧ (NoMpc prims s → NoMpc prims p.2) ∧
      ∀ h, Good prims h → Agrees h p.2 → h q = p.1 := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hu] at hp
    simp at hp
    subst hp
    exact ⟨le_rfl, id, fun h hg _ => hg q u hu⟩
  · rw [hashAnswer_of_not_isFixed prims hq] at hp
    obtain ⟨hle, hself, hother⟩ := randomOracle_support q s p hp
    refine ⟨hle, fun hn t ht => ?_, fun h _ ha => ha q p.1 hself⟩
    rw [hother t fun e => hq (e ▸ ht)]
    exact hn t ht

theorem localAnswer_support [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (h : (t : ι) → hs.Range t) (t : (LocalSpec hs C).Domain) (s : hs.QueryCache)
    (p : (LocalSpec hs C).Range t × hs.QueryCache)
    (hp : p ∈ support ((prims.localAnswer t).run s)) :
    s ≤ p.2 ∧ (NoMpc prims s → NoMpc prims p.2) ∧
      (Good prims h → Agrees h p.2 → p.1 ∈ support (fixedLocal prims h t)) := by
  rcases t with n | q | x
  · change p ∈ support ((unifFwdImpl hs n).run s) at hp
    simp [unifFwdImpl] at hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨le_rfl, id, fun _ _ => by simp [fixedLocal]⟩
  · obtain ⟨hle, hn, hd⟩ := hashAnswer_support q s p hp
    refine ⟨hle, hn, fun hg ha => ?_⟩
    change p.1 ∈ support (pure (h q) : ProbComp _)
    rw [hd h hg ha]
    simp
  · change p ∈ support ((prims.prgAnswer x).run s) at hp
    unfold Primitives.prgAnswer at hp
    rw [StateT.run_bind] at hp
    simp only [support_bind] at hp
    obtain ⟨p', hp', hp⟩ := Set.mem_iUnion₂.mp hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    obtain ⟨hle, hn, hd⟩ := hashAnswer_support _ s p' hp'
    refine ⟨hle, hn, fun hg ha => ?_⟩
    change _ ∈ support (pure (prims.aes.eval (prims.decode x.1.2
      (h (prims.streamCell x.1.2))) x.2) : ProbComp _)
    rw [hd h hg ha]
    simp

/-- Every run of a local computation is a possible run with `H` fixed to any `h` that agrees with
the final cache. -/
theorem localRun_support [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {α : Type}
    (oa : OracleComp (LocalSpec hs C) α) :
    ∀ s z, z ∈ support ((simulateQ (prims.localAnswer) oa).run s) →
      s ≤ z.2 ∧ (NoMpc prims s → NoMpc prims z.2) ∧
        ∀ h, Good prims h → Agrees h z.2 → z.1 ∈ support (simulateQ (fixedLocal prims h) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s z hz
    simp at hz
    subst hz
    exact ⟨le_rfl, id, fun _ _ _ => by simp⟩
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map] at hp
    obtain ⟨hle2, hn2, hd2⟩ := ih p.1 p.2 z hz
    have h0 := localAnswer_support (fun t => Classical.arbitrary (hs.Range t)) t s p hp
    refine ⟨fun q v hq => ?_, fun hn => hn2 (h0.2.1 hn), fun h hg ha => ?_⟩
    · exact hle2 (h0.1 hq)
    · obtain ⟨_, _, hd1⟩ := localAnswer_support h t s p hp
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, support_bind, Set.mem_iUnion]
      exact ⟨p.1, hd1 hg (ha.mono hle2), hd2 h hg ha⟩

theorem D_pure (h : (t : ι) → hs.Range t) {α : Type} (a : α) :
    D prims h (pure a : OracleComp (RoSpec hs C) α) = a := rfl

theorem D_bind (h : (t : ι) → hs.Range t) {α β : Type} (oa : OracleComp (RoSpec hs C) α)
    (f : α → OracleComp (RoSpec hs C) β) : D prims h (oa >>= f) = D prims h (f (D prims h oa)) := by
  simp [D, simulateQ_bind]

theorem D_hashQuery (h : (t : ι) → hs.Range t) (q : ι) :
    D prims h (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) = h q := by
  simp [D]
  rfl

theorem D_mapM (h : (t : ι) → hs.Range t) {α β : Type} (f : α → OracleComp (RoSpec hs C) β) :
    ∀ l : List α, D prims h (l.mapM f) = l.map fun a => D prims h (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, D_bind, D_bind, D_mapM h f l, D_pure, List.map_cons]

theorem D_map (h : (t : ι) → hs.Range t) {α β : Type} (f : α → β)
    (oa : OracleComp (RoSpec hs C) α) : D prims h (f <$> oa) = f (D prims h oa) := by
  simp [D]

/-- A lifted computation of `H` with `H` fixed is its value. -/
theorem simulateQ_fixedLocal_liftComp (h : (t : ι) → hs.Range t) {α : Type}
    (oa : OracleComp (RoSpec hs C) α) :
    simulateQ (fixedLocal prims h) (liftComp oa (LocalSpec hs C)) = pure (D prims h oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [D_pure]
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, D_bind]
    simp only [ih]
    rcases t with q | x <;> rfl

end Fixed

/-!
## Query counting

The counted queries of a computation.
-/

section Cost

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_liftComp_query (t : unifSpec.Domain) :
    free (hs := RoSpec hs C) (liftComp (liftM (unifSpec.query t) : ProbComp _) (LocalSpec hs C)) =
      (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl t))) : OracleComp (WorldSpec
          (RoSpec hs C)) _) := by
  rfl

theorem world_inl_cost (prims : Primitives hs C) (t : (LocalSpec hs C).Domain) (s : hs.QueryCache) :
    ∀ r ∈ support ((simulateQ (prims.world) (liftM ((WorldSpec (RoSpec hs C)).query (.inl
        (.inl t))) :
        OracleComp (WorldSpec (RoSpec hs C)) _)).run.run s),
      Multiplicative.toAdd r.1.2 = if prims.Counted t then 1 else 0 := by
  intro r hr
  rw [simulateQ_query] at hr
  simp only [OracleQuery.cont_query, id_map, OracleQuery.input_query] at hr
  simp only [Primitives.world, QueryImpl.withAddCost_apply, WriterT.run_bind,
    AddWriterT.run_addTell] at hr
  simp at hr
  obtain ⟨p, cache, -, rfl⟩ := hr
  simp only [toAdd_ofAdd]
  rcases t with t | (q | x)
  · simp [Primitives.Counted, Primitives.cost]
  · cases h : prims.fixed q <;> simp [Primitives.Counted, Primitives.cost, h]
  · simp [Primitives.Counted, Primitives.cost]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem counted_bind {α β : Type} (oa : OracleComp (SimulatorSpec (RoSpec hs C)) α)
    (f : α → OracleComp (SimulatorSpec (RoSpec hs C)) β) :
    counted (oa >>= f) = counted oa >>= fun a => counted (f a) := simulateQ_bind _ _ _

theorem mem_support_world_bind (prims : Primitives hs C) {α β : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) α)
    (k : α → OracleComp (WorldSpec (RoSpec hs C)) β) (s : hs.QueryCache) (r)
    (hr : r ∈ support ((simulateQ (prims.world) (oa >>= k)).run.run s)) :
    ∃ p ∈ support ((simulateQ (prims.world) oa).run.run s),
      ∃ q ∈ support ((simulateQ (prims.world) (k p.1.1)).run.run p.2), r =
          ((q.1.1, p.1.2 * q.1.2), q.2) := by
  rw [simulateQ_bind, WriterT.run_bind, StateT.run_bind] at hr
  simp only [support_bind, Set.mem_iUnion, exists_prop, StateT.run_map, support_map,
      Set.mem_image] at hr
  obtain ⟨p, hp, q, hq, rfl⟩ := hr
  exact ⟨p, hp, q, hq, rfl⟩

theorem cost_counted (prims : Primitives hs C) {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (n : ℕ)
    (h : IsQueryBoundP oa prims.Counted n) (s : hs.QueryCache) :
    ∀ r ∈ support ((simulateQ (prims.world) (counted (ofLocal oa))).run.run s),
      Multiplicative.toAdd r.1.2 ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    intro r hr
    change r ∈ support (pure ((x, 1), s) : ProbComp _) at hr
    simp at hr; subst hr; simp
  | query_bind t mx ih =>
    intro r hr
    rw [isQueryBoundP_query_bind_iff] at h
    have hb : ofLocal (liftM ((LocalSpec hs C).query t) >>= mx) =
        ofLocal (liftM ((LocalSpec hs C).query t)) >>= fun u => ofLocal (mx u) :=
      simulateQ_bind _ _ _
    rw [hb, counted_bind] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_support_world_bind prims _ _ s r hr
    have e : counted (ofLocal (liftM ((LocalSpec hs C).query t) : OracleComp (LocalSpec hs C) _)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp (WorldSpec
            (RoSpec hs C)) _) := by
      rcases t with t | (q | x) <;> rfl
    rw [e] at hp
    have hp' := world_inl_cost prims t s p hp
    have hq' := ih _ _ (h.2 p.1.1) p.2 q hq
    simp only [toAdd_mul, hp']
    split_ifs at hq' ⊢ with hc
    · have := h.1.resolve_left (not_not.mpr hc); omega
    · omega

variable (prims : Primitives hs C)

/-- Every run from every cache makes at most `n` counted queries. -/
def CostLe {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (n : ℕ) : Prop :=
  ∀ s, ∀ r ∈ support ((simulateQ (prims.world) oa).run.run s), Multiplicative.toAdd r.1.2 ≤ n

theorem CostLe.mono {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α} {n m : ℕ}
    (h : CostLe prims oa n) (hnm : n ≤ m) :
    CostLe prims oa m := fun s r hr => (h s r hr).trans hnm

theorem CostLe.bind {α β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    {k : α → OracleComp (WorldSpec (RoSpec hs C)) β} {n m : ℕ}
    (h : CostLe prims oa n) (hk : ∀ a, CostLe prims (k a) m) : CostLe prims (oa >>= k)
        (n + m) := fun s r hr => by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_support_world_bind prims oa k s r hr
  simp only [toAdd_mul]
  exact Nat.add_le_add (h s p hp) (hk p.1.1 p.2 q hq)

theorem CostLe.pure {α : Type} (a : α) : CostLe prims (C := C) (pure a) 0 := fun s r hr => by
  change r ∈ support (Pure.pure ((a, 1), s) : ProbComp _) at hr
  simp at hr; subst hr; simp

theorem CostLe.of_counted {α : Type} (oa : OracleComp (LocalSpec hs C) α) (n : ℕ)
    (h : IsQueryBoundP oa prims.Counted n) :
    CostLe prims (counted (ofLocal oa)) n := cost_counted prims oa n h

theorem hasHashQueryBound_of_costLe {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    {n : ℕ} (h : CostLe prims oa n) :
    HasHashQueryBound (prims.runWorld oa) n := fun r hr => by
  unfold Primitives.runWorld at hr
  rw [StateT.run'_eq] at hr
  erw [support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  exact h ∅ r' hr'

theorem CostLe.free {α : Type} (oa : OracleComp (LocalSpec hs C) α) : CostLe prims
    (free oa) 0 := fun s r hr => by
  rw [simulateQ_world_free] at hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨z, -, rfl⟩ := hr
  simp

theorem CostLe.map {α β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α} {n : ℕ} (f : α → β)
    (h : CostLe prims oa n) :
    CostLe prims (f <$> oa) n := by
  rw [map_eq_bind_pure_comp]
  exact (h.bind prims fun a => CostLe.pure prims (f a)).mono prims (by simp)

theorem CostLe.query_inl (t : (LocalSpec hs C).Domain) :
    CostLe prims (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp (WorldSpec
        (RoSpec hs C)) _)
      (if prims.Counted t then 1 else 0) := fun s r hr => (world_inl_cost prims t s r hr).le

theorem CostLe.program (q : ι) (value : hs.Range q) :
    CostLe prims (Dkg.program q value) 1 := fun s r hr => by
  unfold Dkg.program counted at hr
  erw [simulateQ_query] at hr
  simp only [Primitives.world, QueryImpl.withAddCost_apply] at hr
  simp at hr
  obtain ⟨a, b, -, rfl⟩ := hr
  exact le_rfl

theorem CostLe.mapM {α β : Type} (f : α → OracleComp (WorldSpec (RoSpec hs C)) β) (k : ℕ) :
    ∀ l : List α, (∀ a ∈ l, CostLe prims (f a) k) → CostLe prims (l.mapM f) (l.length * k)
  | [], _ => by simpa using CostLe.pure prims ([] : List β)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ((h a (List.mem_cons_self ..)).bind prims fun b => ((CostLe.mapM f k l fun a' ha' =>
      h a' (List.mem_cons_of_mem _ ha')).bind prims fun bs => CostLe.pure prims
          (b :: bs))).mono prims ?_
    simp [Nat.succ_mul, Nat.add_comm]

theorem CostLe.sequenceFin {α : Type} : ∀ {n : ℕ} (f : Fin n → OracleComp (WorldSpec
    (RoSpec hs C)) α),
    (∀ i, CostLe prims (f i) 0) → CostLe prims (OverPermutation.sequenceFin f) 0
  | 0, f, _ =>
      by simpa [OverPermutation.sequenceFin] using CostLe.pure prims (Fin.elim0 : Fin 0 → α)
  | n + 1, f, h => by
    simp only [OverPermutation.sequenceFin]
    exact ((h 0).bind prims fun a => ((CostLe.sequenceFin (fun i : Fin n => f i.succ) fun i => h
        i.succ).bind
      prims fun rest => CostLe.pure prims _)).mono prims (by simp)

/-- A simulation into a writer of the world whose steps cost what the queries cost on the counted
copy. -/
theorem CostLe.simulateQ_writer {ω : Type} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (impl : QueryImpl (LocalSpec hs C) (WriterT ω (OracleComp (WorldSpec (RoSpec hs C)))))
    (himpl : ∀ t, CostLe prims (impl t).run (if prims.Counted t then 1 else 0)) {α : Type}
        (oa : OracleComp (LocalSpec hs C) α) :
    ∀ n, IsQueryBoundP oa prims.Counted n → CostLe prims (simulateQ impl oa).run n := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro n _; exact (CostLe.pure prims _).mono prims (Nat.zero_le _)
  | query_bind t k ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_query, WriterT.run_bind]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    refine ((himpl t).bind prims fun p => CostLe.map prims _ (ih p.1 _ (h.2 p.1))).mono prims ?_
    split_ifs with hc
    · have := h.1.resolve_left (not_not.mpr hc); omega
    · omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem adversary_query (t : (LocalSpec hs C).Domain) :
    worldRoles.adversary (OracleComp.lift (OracleSpec.query t)) =
      (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp (WorldSpec
          (RoSpec hs C)) _) := by
  rcases t with t | (q | x) <;> rfl

theorem CostLe.writer_bind {α β : Type} (x : WriterT (CallLog hs) (OracleComp (WorldSpec
    (RoSpec hs C))) α)
    (f : α → WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) β) {n m : ℕ}
        (hx : CostLe prims x.run n)
    (hf : ∀ a, CostLe prims (f a).run m) : CostLe prims (x >>= f).run (n + m) := by
  rw [WriterT.run_bind]
  exact hx.bind prims fun p => CostLe.map prims _ (hf p.1)

theorem CostLe.writer_liftM {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) {n : ℕ}
    (hx : CostLe prims x n) :
    CostLe prims (liftM x : WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) α).run n :=
  CostLe.map prims _ hx

theorem CostLe.writer_tell (w : CallLog hs) :
    CostLe prims (tell w : WriterT (CallLog hs) (OracleComp (WorldSpec
        (RoSpec hs C))) PUnit).run 0 :=
  CostLe.pure prims _

theorem CostLe.writer_pure {α : Type} (a : α) :
    CostLe prims (Pure.pure a : WriterT (CallLog hs) (OracleComp (WorldSpec
        (RoSpec hs C))) α).run 0 :=
  CostLe.pure prims _

/-- An observed computation costs what the computation costs on the counted copy. -/
theorem CostLe.observe {α : Type} (oa : OracleComp (LocalSpec hs C) α) (n : ℕ)
    (h : IsQueryBoundP oa prims.Counted n) :
    CostLe prims (Dkg.observe oa) n := by
  unfold Dkg.observe
  refine CostLe.simulateQ_writer prims _ (fun t => ?_) oa n h
  rcases t with u | q | x
  · refine CostLe.writer_liftM prims _ ?_
    rw [adversary_query]
    exact CostLe.query_inl prims _
  · dsimp only
    have hq : CostLe prims (worldRoles.adversary (OracleComp.lift (OracleSpec.query
        (spec := LocalSpec hs C) (.inr (.inl q)))))
        (if prims.Counted (Sum.inr (Sum.inl q) : (LocalSpec hs C).Domain) then 1 else 0) := by
      rw [adversary_query]
      exact CostLe.query_inl prims _
    exact (CostLe.writer_bind prims _ _ (CostLe.writer_liftM prims _ hq) fun y =>
      (CostLe.writer_bind prims _ _ (CostLe.writer_tell prims _) fun _ => CostLe.writer_pure prims
          y)).mono prims
        (by simp)
  · refine CostLe.writer_liftM prims _ ?_
    rw [adversary_query]
    exact CostLe.query_inl prims _

theorem CostLe.writer_sequenceFin {α : Type} : ∀ {n : ℕ} (f : Fin n → WriterT (CallLog hs)
    (OracleComp (WorldSpec (RoSpec hs C))) α),
    (∀ i, CostLe prims (f i).run 0) → CostLe prims (OverPermutation.sequenceFin f).run 0
  | 0, f, _ => CostLe.writer_pure prims _
  | n + 1, f, h => by
    simp only [OverPermutation.sequenceFin]
    exact (CostLe.writer_bind prims _ _ (h 0) fun a => (CostLe.writer_bind prims _ _
      (CostLe.writer_sequenceFin (fun i : Fin n => f i.succ) fun i => h i.succ) fun rest =>
        CostLe.writer_pure prims _)).mono prims (by simp)

/-- A round with the observed adversary costs at most one round of the adversary. -/
theorem CostLe.stepRound_observed {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    CostLe prims (stepRound observedRoles D A state steps).run step := by
  unfold stepRound
  refine (CostLe.writer_bind prims _ _ (CostLe.observe prims _ step (hround _ _)) fun p =>
    (CostLe.writer_bind prims _ _ (CostLe.writer_sequenceFin prims _ fun j => ?_) fun steps' =>
      CostLe.writer_pure prims _)).mono prims (by simp)
  split
  · exact CostLe.writer_pure prims _
  · split_ifs
    · exact CostLe.writer_pure prims _
    · exact CostLe.writer_liftM prims _ (CostLe.free prims _)
  · exact CostLe.writer_pure prims _

/-- The rounds with the observed adversary cost at most `fuel` rounds of the adversary. -/
theorem CostLe.executeRounds_observed {α : Type} (D : C.Coalition) (A : NetAdversary
    (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
      CostLe prims (executeRounds observedRoles D A fuel state steps).run (fuel * step)
  | 0, state, steps => by
    rw [Nat.zero_mul]
    exact CostLe.writer_pure prims _
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · exact (CostLe.writer_pure prims _).mono prims (Nat.zero_le _)
    · refine (CostLe.writer_bind prims _ _ (CostLe.stepRound_observed prims D A step hround state
        steps) fun p =>
        CostLe.executeRounds_observed D A step hround fuel _ _).mono prims
            (by rw [Nat.succ_mul, Nat.add_comm])


end Cost

/-! ## Shared facts -/

section Shared

theorem evalDist_eq_pure_of_support {α : Type} (mx : ProbComp α) (a : α)
    (h : ∀ y ∈ support mx, y = a) :
    mx =ᵈ (pure a : ProbComp α) := by
  have hbind : mx >>= pure =ᵈ mx >>= fun _ => (pure a : ProbComp α) :=
    OracleComp.EvalDistEq.bind_congr_of_support mx fun y hy => by rw [h y hy]
  rw [bind_pure] at hbind
  exact hbind.trans (OracleComp.EvalDistEq.bind_const mx (pure a))

/-- A uniform sample that the next steps do not read does not change the distribution. -/
theorem evalDist_uniform_bind_const {α β : Type} [SampleableType α] (mx : ProbComp β) :
    ($ᵗ α >>= fun _ => mx : ProbComp β) =ᵈ mx :=
  OracleComp.EvalDistEq.bind_const _ _

/-- A bind meets `q` only after a prefix that meets `p`, and then with probability at most `ε`. -/
theorem probEvent_bind_le_mul {α β : Type} {mx : ProbComp α} {my : α → ProbComp β} {p : α → Prop}
    {q : β → Prop} [DecidablePred p] {ε : ENNReal}
    (h : ∀ x ∈ support mx, Pr{let z ← my x}[q z] ≤ if p x then ε else 0) :
    Pr{let z ← mx >>= my}[q z] ≤ Pr{let z ← mx}[p z] * ε := by
  classical
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · refine (mul_le_mul' le_rfl (h x hx)).trans ?_
    split_ifs <;> simp
  · simp [prEvent_eq_zero_of_not_mem_support _ hx]

theorem exists_holder (T : C.Term) : ∃ i, i ∈ C.holders T := by
  have hcard : (C.holders T).card = C.t := by
    have h1 := Finset.card_compl T.1
    simp only [Fintype.card_fin, T.2] at h1
    simp only [Committee.holders, h1, Committee.n]
    have := C.one_le_t
    omega
  have : (C.holders T).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact C.one_le_t
  exact this

theorem terms_nodup : C.terms.Nodup := Finset.nodup_toList _

end Shared

/-! ## The honest computations under a monad map -/

section Hom

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (h : m →ᵐ n)

theorem hom_map {α β : Type} (f : α → β) (x : m α) : h (f <$> x) = f <$> h x := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, MonadHom.mmap_bind]
  simp only [Function.comp_def, MonadHom.mmap_pure]

theorem hom_mapM {α β : Type} (f : α → m β) (xs : List α) :
    h (xs.mapM f) = xs.mapM (fun x => h (f x)) := by
  induction xs with
  | nil => exact h.toFun_pure' _
  | cons x xs ih => simp only [List.mapM_cons, MonadHom.mmap_bind, MonadHom.mmap_pure, ih]

end Hom

section Counted

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A lifted computation of `ProbComp` makes no counted call. -/
theorem isQueryBoundP_liftComp_counted {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftComp oa (LocalSpec hs C)) prims.Counted 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t f ih =>
    rw [liftComp_bind]
    erw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [Primitives.Counted]), fun u => by
      simpa only [Nat.zero_sub, ite_self] using ih u⟩

end Counted

end ThresholdLeanXmssSecurity
