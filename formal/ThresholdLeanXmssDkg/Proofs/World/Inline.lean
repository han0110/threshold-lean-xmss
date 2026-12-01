module

public import ThresholdLeanXmssDkg.Proofs.World.Through

/-!
# Proofs: the executor under a change of the local oracles

A change `φ` of the local oracles of the honest programs and of the adversary.
The executor and the vote of the changed programs and adversary are the images of the executor
and the vote of the first ones.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}

/-! ## The programs -/

section Programs

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))

/-- The oracles of a program after `φ`.
A local query gets its answer from `φ`, and a round and a call stay. -/
def partyImpl : QueryImpl (PartySpec hs' C E G) (OracleComp (PartySpec hs C E G)) :=
  fun t => match t with
    | .inl (.inl q) => liftComp (φ q) (PartySpec hs C E G)
    | .inl (.inr outbox) =>
        OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (.inl (.inr outbox)))
    | .inr input => OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (.inr input))

/-- A program after `φ`. -/
def mapParty {α : Type} (p : PartyM hs' C E G α) : PartyM hs C E G α :=
  OptionT.mk (simulateQ (partyImpl φ) p.run)

/-- A stopped program after `φ`. -/
def Step.mapImpl {α : Type} : Step hs' C E G α → Step hs C E G α
  | .done out => .done out
  | .wait outbox resume => .wait outbox fun inbox => simulateQ (partyImpl φ) (resume inbox)
  | .call input resume => .call input fun r => simulateQ (partyImpl φ) (resume r)

theorem liftM_query_party (t : (unifSpec + hs).Domain) :
    (liftM (OracleSpec.query t) : OracleComp (PartySpec hs C E G) _) =
      OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t))) := by
  rcases t with n | x <;> rfl

theorem advance_liftComp_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftComp oa (PartySpec hs C E G) >>= f) = oa >>= fun b => advance (f b) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, bind_assoc]
    have hq : ((OracleSpec.query t).cont <$> liftM (OracleSpec.query (OracleSpec.query t).input) :
        OracleComp (PartySpec hs C E G) _) =
        OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t))) := by
      rw [← liftM_query_party]; rfl
    rw [hq]
    refine (show advance (OracleComp.lift (OracleSpec.query (spec := PartySpec hs C E G)
        (Sum.inl (Sum.inl t))) >>= fun x => (k x).liftComp (PartySpec hs C E G) >>= f) =
      OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>= fun r =>
        advance ((k r).liftComp (PartySpec hs C E G) >>= f) from rfl).trans ?_
    simp only [ih]

/-- The local steps of a program after `φ` are the local steps of the program, after `φ`. -/
theorem advance_simulateQ_partyImpl {α : Type} (p : OracleComp (PartySpec hs' C E G) (Option α)) :
    advance (simulateQ (partyImpl φ) p) = Step.mapImpl φ <$> simulateQ φ (advance p) := by
  induction p using OracleComp.inductionOn with
  | pure out =>
    change pure (Step.done out) = Step.mapImpl φ <$> simulateQ φ (pure (Step.done out))
    simp [Step.mapImpl]
  | query_bind t k ih =>
    rcases t with (q | outbox) | input
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      change advance (liftComp (φ q) (PartySpec hs C E G) >>= _) = _
      rw [advance_liftComp_bind]
      change _ = Step.mapImpl φ <$> simulateQ φ
        (OracleComp.lift (OracleSpec.query (spec := unifSpec + hs') q) >>= fun r => advance (k r))
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, map_bind, ih]
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      rfl
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      rfl


theorem simulateQ_lift_query {κ₀ : Type} {spec : OracleSpec κ₀} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl spec n) (t : spec.Domain) :
    simulateQ impl (OracleComp.lift (OracleSpec.query t)) = impl t :=
  (simulateQ_query impl (OracleSpec.query t)).trans (id_map _)

theorem simulateQ_partyImpl_liftComp {β : Type} (oa : OracleComp (unifSpec + hs') β) :
    simulateQ (partyImpl (C := C) (E := E) (G := G) φ) (liftComp oa (PartySpec hs' C E G)) =
      liftComp (simulateQ φ oa) (PartySpec hs C E G) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, ih]
    rw [liftM_query_party, simulateQ_lift_query]
    rfl

@[simp] theorem mapParty_pure {α : Type} (a : α) :
    mapParty (C := C) (E := E) (G := G) φ (pure a) = pure a := by
  simp [mapParty]; rfl

@[simp] theorem mapParty_failure {α : Type} :
    mapParty (C := C) (E := E) (G := G) φ (failure : PartyM hs' C E G α) = failure := by
  simp [mapParty]; rfl

theorem mapParty_bind {α β : Type} (x : PartyM hs' C E G α) (f : α → PartyM hs' C E G β) :
    mapParty φ (x >>= f) = mapParty φ x >>= fun a => mapParty φ (f a) := by
  apply OptionT.ext
  simp only [mapParty, OptionT.run_bind, OptionT.run_mk, simulateQ_bind, Option.elimM]
  refine bind_congr fun o => ?_
  cases o <;> simp

theorem mapParty_localStep {β : Type} (oa : OracleComp (unifSpec + hs') β) :
    mapParty (C := C) (E := E) (G := G) φ (localStep oa) = localStep (simulateQ φ oa) := by
  apply OptionT.ext
  simp [mapParty, localStep, OptionT.lift, simulateQ_partyImpl_liftComp]

theorem mapParty_exchange (outbox : Mail C E) :
    mapParty (G := G) φ (exchange (hs := hs') outbox) = exchange outbox := by
  apply OptionT.ext
  simp only [mapParty, exchange, OptionT.run_bind, OptionT.run_mk, OptionT.lift, simulateQ_bind,
    Option.elimM, simulateQ_lift_query, bind_assoc, pure_bind]
  refine bind_congr fun inbox => ?_
  simp only [Option.elim]
  split_ifs <;> simp

theorem mapParty_require (c : Prop) :
    mapParty (C := C) (E := E) (G := G) φ (require (hs := hs') c) = require c := by
  unfold require
  split_ifs <;> simp

/-- A program with a state after `φ`. -/
def mapRun {σ α : Type} (x : StateT σ (PartyM hs' C E G) α) : StateT σ (PartyM hs C E G) α :=
  fun s => mapParty φ (x.run s)

variable {σ : Type}

@[simp] theorem run_mapRun {α : Type} (x : StateT σ (PartyM hs' C E G) α) (s : σ) :
    (mapRun φ x).run s = mapParty φ (x.run s) := rfl

@[simp] theorem mapRun_pure {α : Type} (a : α) :
    mapRun (σ := σ) (C := C) (E := E) (G := G) φ (pure a) = pure a := by
  funext s
  exact mapParty_pure φ (a, s)

theorem mapRun_bind {α β : Type} (x : StateT σ (PartyM hs' C E G) α)
    (f : α → StateT σ (PartyM hs' C E G) β) :
    mapRun φ (x >>= f) = mapRun φ x >>= fun a => mapRun φ (f a) := by
  funext s
  change mapParty φ ((x >>= f).run s) = (mapRun φ x >>= fun a => mapRun φ (f a)).run s
  simp only [StateT.run_bind, mapParty_bind, run_mapRun]

@[simp] theorem mapRun_get :
    mapRun (σ := σ) (C := C) (E := E) (G := G) φ (get : StateT σ (PartyM hs' C E G) σ) = get := by
  funext s
  exact mapParty_pure φ (s, s)

@[simp] theorem mapRun_set (s' : σ) :
    mapRun (C := C) (E := E) (G := G) φ (set s' : StateT σ (PartyM hs' C E G) PUnit) = set s' := by
  funext s
  exact mapParty_pure φ (PUnit.unit, s')

@[simp] theorem mapRun_modifyGet {α : Type} (f : σ → α × σ) :
    mapRun (C := C) (E := E) (G := G) φ (modifyGet f : StateT σ (PartyM hs' C E G) α) =
      modifyGet f := by
  funext s
  exact mapParty_pure φ (f s)

@[simp] theorem mapRun_modify (f : σ → σ) :
    mapRun (C := C) (E := E) (G := G) φ (modify f : StateT σ (PartyM hs' C E G) PUnit) =
      modify f := by
  funext s
  exact mapParty_pure φ (PUnit.unit, f s)

@[simp] theorem mapRun_lift {α : Type} (p : PartyM hs' C E G α) :
    mapRun (σ := σ) φ (StateT.lift p) = StateT.lift (mapParty φ p) := by
  funext s
  change mapParty φ (p >>= fun a => pure (a, s)) = mapParty φ p >>= fun a => pure (a, s)
  simp only [mapParty_bind, mapParty_pure]

end Programs

/-! ## The executor -/

section Execution

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs))) {α : Type}

/-- The adversary on the network after `φ`. -/
abbrev NetAdversary.mapImpl (A : NetAdversary hs' C E) : NetAdversary hs C E :=
  ⟨A.State, simulateQ φ A.start, fun state sent => simulateQ φ (A.round state sent)⟩

@[simp] theorem outbox_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).outbox = s.outbox := by
  cases s <;> rfl

@[simp] theorem delivered_mapImpl (s : Step hs' C E G α) :
    (Step.mapImpl φ s).delivered = s.delivered := by
  rcases s with (_ | _) | _ <;> rfl

@[simp] theorem output_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).output = s.output := by
  cases s <;> rfl

@[simp] theorem isDone_mapImpl (s : Step hs' C E G α) : (Step.mapImpl φ s).isDone ↔ s.isDone := by
  cases s <;> rfl

theorem sequenceFin_map {m : Type → Type} [Monad m] [LawfulMonad m] {β γ : Type} (f : β → γ) :
    ∀ {k : ℕ} (c : Fin k → m β),
    OverPermutation.sequenceFin (fun j => f <$> c j) =
      (fun v => f ∘ v) <$> OverPermutation.sequenceFin c
  | 0, c => by
    simp only [OverPermutation.sequenceFin, map_pure]
    congr 1
    funext j
    exact j.elim0
  | k + 1, c => by
    simp only [OverPermutation.sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun a => ?_
    rw [sequenceFin_map f (fun i : Fin k => c i.succ), bind_map_left]
    refine bind_congr fun v => ?_
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

variable (D : C.Coalition) (A : NetAdversary hs' C E)

theorem map_simulateQ_stepRound (state : A.State) (steps : C.Party → Step hs' C E G α) :
    (fun r => (r.1, Step.mapImpl φ ∘ r.2.1, r.2.2)) <$>
        simulateQ φ (stepRound publicRoles D A state steps) =
      stepRound publicRoles D (A.mapImpl φ) state (Step.mapImpl φ ∘ steps) := by
  simp only [stepRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin, map_bind,
    map_pure, Function.comp_apply, outbox_mapImpl]
  refine bind_congr fun x => ?_
  rw [← bind_map_left (fun a => Step.mapImpl φ ∘ a) _ (fun b => pure (x.1, b, x.2)),
    ← sequenceFin_map]
  congr 2
  funext j
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp [Step.mapImpl]
  · simp only [Step.mapImpl]
    split_ifs
    · simp [Step.mapImpl]
    · simp only [publicRoles, advance_simulateQ_partyImpl]
      congr 4
      funext k
      split_ifs
      · rfl
      · exact congrFun (delivered_mapImpl φ (steps k)).symm j
  · simp [Step.mapImpl]

theorem simulateQ_executeRounds_mapImpl (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step hs' C E G α) :
    simulateQ φ (executeRounds publicRoles D A fuel state steps) =
      executeRounds publicRoles D (A.mapImpl φ) fuel state (Step.mapImpl φ ∘ steps) := by
  induction fuel generalizing state steps with
  | zero => simp [executeRounds]
  | succ fuel ih =>
    simp only [executeRounds, Function.comp_apply, isDone_mapImpl]
    split_ifs
    · simp
    · rw [← map_simulateQ_stepRound, simulateQ_bind, bind_map_left]
      refine bind_congr fun r => ?_
      exact ih _ _

theorem map_simulateQ_startSteps (program : C.Party → PartyM hs' C E G α) :
    (fun v => Step.mapImpl φ ∘ v) <$> simulateQ φ (startSteps publicRoles D program) =
      startSteps publicRoles D fun i => mapParty φ (program i) := by
  rw [startSteps, startSteps, simulateQ_sequenceFin, ← sequenceFin_map]
  congr 1
  funext i
  split_ifs
  · simp [Step.mapImpl]
  · simp only [publicRoles, mapParty, OptionT.run_mk, advance_simulateQ_partyImpl]

theorem simulateQ_executePhase_mapImpl (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs' C E G α) :
    simulateQ φ (executePhase publicRoles D A fuel state program) =
      executePhase publicRoles D (A.mapImpl φ) fuel state fun i => mapParty φ (program i) := by
  unfold executePhase
  rw [← map_simulateQ_startSteps, simulateQ_bind, bind_map_left]
  exact bind_congr fun steps => simulateQ_executeRounds_mapImpl φ D A fuel state steps

theorem simulateQ_voteRound_mapImpl (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs') Seed)) :
    simulateQ φ (voteRound publicRoles D A state vote) =
      voteRound publicRoles D (A.mapImpl φ) state fun j => (vote j).map (simulateQ φ) := by
  simp only [voteRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  congr 1
  · congr 1
    funext j
    cases vote j with
    | none => rfl
    | some hashed => simp only [Option.map_some, publicRoles]; split_ifs <;> simp

end Execution

end ThresholdLeanXmss.Dkg
