module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.StreamNatural

/-!
# Local oracle handlers for operator programs

Changing the handler for coins and hash queries preserves network exchanges and functionality
calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}

section PartyMap

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))

/-- The local calls of an operator by `impl`. The rounds and the calls of `G` stay. -/
def partyImpl : QueryImpl (PartySpec hs C E G) (OracleComp (PartySpec hs' C E G)) := fun t =>
  match t with
  | .inl (.inl q) => liftComp (impl q) (PartySpec hs' C E G)
  | .inl (.inr outbox) => query (spec := PartySpec hs' C E G) (.inl (.inr outbox))
  | .inr x => query (spec := PartySpec hs' C E G) (.inr x)

/-- An operator program with its local calls by `impl`. -/
def mapParty {α : Type} (p : PartyM hs C E G α) : PartyM hs' C E G α :=
  OptionT.mk (simulateQ (partyImpl (C := C) (E := E) (G := G) impl) p.run)

/-- Changing the local oracle handler preserves a pure operator result. -/
theorem mapParty_pure {α : Type} (a : α) :
    mapParty (C := C) (E := E) (G := G) impl (pure a) = pure a := by
  apply OptionT.ext
  simp [mapParty]

/-- Handling local calls commutes with sequencing operator programs. -/
theorem mapParty_bind {α β : Type} (p : PartyM hs C E G α) (f : α → PartyM hs C E G β) :
    mapParty impl (p >>= f) = mapParty impl p >>= fun a => mapParty impl (f a) := by
  apply OptionT.ext
  simp only [mapParty, OptionT.run_bind, OptionT.run_mk, Option.elimM, simulateQ_bind]
  congr 1
  funext o
  cases o <;> simp

/-- The map on operator programs preserves pure results and sequencing. -/
theorem isMonadHom_mapParty :
    Cslib.IsMonadHom (PartyM hs C E G) (PartyM hs' C E G) (mapParty impl) :=
  Cslib.IsMonadHom.mk' (mapParty_pure impl) (mapParty_bind impl)

/-- Lifting a base query places it in the local branch of the operator oracle. -/
theorem liftComp_query_party (q : (unifSpec + hs).Domain) :
    liftComp (liftM ((unifSpec + hs).query q) : OracleComp (unifSpec + hs) _)
        (PartySpec hs C E G) =
      (liftM ((PartySpec hs C E G).query (.inl (.inl q))) : OracleComp _ _) := by
  rw [liftComp_liftM_query]
  rcases q with n | x <;> rfl

private theorem simulateQ_partyImpl_liftComp {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (partyImpl (C := C) (E := E) (G := G) impl) (liftComp oa (PartySpec hs C E G)) =
      liftComp (simulateQ impl oa) (PartySpec hs' C E G) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    simp only [liftComp_bind, simulateQ_bind, ih, liftComp_query_party, simulateQ_query]
    simp [partyImpl]

/-- Mapping a local step runs its computation through the local handler. -/
theorem mapParty_localStep {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    mapParty (C := C) (E := E) (G := G) impl (localStep oa) = localStep (simulateQ impl oa) := by
  apply OptionT.ext
  simp [mapParty, localStep, simulateQ_partyImpl_liftComp]

/-- Changing the local handler preserves an operator abort. -/
theorem mapParty_failure {α : Type} :
    mapParty (C := C) (E := E) (G := G) impl (failure : PartyM hs C E G α) = failure := by
  apply OptionT.ext
  simp [mapParty]

/-- Changing the local handler preserves a network exchange. -/
theorem mapParty_exchange (outbox : Mail C E) :
    mapParty (G := G) impl (exchange outbox) = exchange outbox := by
  unfold exchange
  rw [mapParty_bind]
  congr 1
  funext inbox
  split_ifs
  · exact mapParty_failure impl
  · exact mapParty_pure impl inbox

/-- Changing the local handler preserves a conditional abort. -/
theorem mapParty_require (condition : Prop) :
    mapParty (C := C) (E := E) (G := G) impl (require condition) = require condition := by
  unfold require
  split_ifs
  · exact mapParty_pure impl ()
  · exact mapParty_failure impl

end PartyMap

/-! ## The stopped programs -/

section Steps

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))

/-- A stopped program with its local calls by `impl`. -/
def mapStep {α : Type} : Step hs C E G α → Step hs' C E G α
  | .done out => .done out
  | .wait outbox resume => .wait outbox fun inbox => simulateQ (partyImpl impl) (resume inbox)
  | .call input resume => .call input fun out => simulateQ (partyImpl impl) (resume out)

/-- Handling local calls preserves the outbox of a stopped program. -/
@[simp] theorem mapStep_outbox {α : Type} (st : Step hs C E G α) :
    (mapStep impl st).outbox = st.outbox := by
  cases st <;> rfl

/-- Handling local calls preserves the delivered value of a stopped program. -/
@[simp] theorem mapStep_delivered {α : Type} (st : Step hs C E G α) :
    (mapStep impl st).delivered = st.delivered := by
  rcases st with (_ | _) | _ <;> rfl

/-- Handling local calls preserves the final output of a stopped program. -/
@[simp] theorem mapStep_output {α : Type} (st : Step hs C E G α) :
    (mapStep impl st).output = st.output := by
  cases st <;> rfl

/-- Handling local calls preserves whether a program has finished. -/
@[simp] theorem mapStep_isDone {α : Type} (st : Step hs C E G α) :
    (mapStep impl st).isDone ↔ st.isDone := by
  cases st <;> rfl

/-- Advancing past a local call supplies its answer before advancing the continuation. -/
theorem advance_local_bind {α : Type} (q : (unifSpec + hs).Domain)
    (g : (unifSpec + hs).Range q → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftM ((PartySpec hs C E G).query (.inl (.inl q))) >>= g) =
      liftM ((unifSpec + hs).query q) >>= fun r => advance (g r) := rfl

private theorem advance_liftComp_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftComp oa (PartySpec hs C E G) >>= f) = oa >>= fun r => advance (f r) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    simp only [liftComp_bind, bind_assoc, liftComp_query_party]
    exact (advance_local_bind q _).trans (bind_congr fun r => ih r)

/-- The local steps of a program commute with the map of its local calls. -/
private theorem simulateQ_advance {α : Type} (p : OracleComp (PartySpec hs C E G) (Option α)) :
    mapStep impl <$> simulateQ impl (advance p) = advance (simulateQ (partyImpl impl) p) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    show mapStep impl <$> simulateQ impl (pure (Step.done a)) = advance (pure a)
    simp only [simulateQ_pure, map_pure]
    rfl
  | query_bind t k ih =>
    rcases t with (q | outbox) | input
    · show mapStep impl <$> simulateQ impl (liftM ((unifSpec + hs).query q) >>= fun r =>
        advance (k r)) = _
      simp only [simulateQ_bind, simulateQ_query, map_bind, ih]
      simp only [partyImpl, OracleQuery.cont_query, OracleQuery.input_query, id_map,
        advance_liftComp_bind]
      rfl
    · show mapStep impl <$> simulateQ impl (pure (Step.wait outbox k)) = _
      simp only [simulateQ_bind, simulateQ_query, simulateQ_pure, map_pure]
      simp only [partyImpl, OracleQuery.cont_query, OracleQuery.input_query, id_map]
      rfl
    · show mapStep impl <$> simulateQ impl (pure (Step.call input k)) = _
      simp only [simulateQ_bind, simulateQ_query, simulateQ_pure, map_pure]
      simp only [partyImpl, OracleQuery.cont_query, OracleQuery.input_query, id_map]
      rfl

end Steps

/-! ## The executor -/

section Executor

private theorem map_sequenceFin {m n : Type → Type} [Monad m] [Monad n] {F : ∀ {α}, m α → n α}
    (hF : Cslib.IsMonadHom m n F) {α : Type} :
    ∀ {k : ℕ} (c : Fin k → m α),
      F (OverPermutation.sequenceFin c) = OverPermutation.sequenceFin fun i => F (c i)
  | 0, c => by simp only [OverPermutation.sequenceFin, hF.map_pure]
  | k + 1, c => by
    simp only [OverPermutation.sequenceFin, hF.map_bind, hF.map_pure, map_sequenceFin hF]

variable (impl : QueryImpl (unifSpec + hs) (OracleComp (unifSpec + hs')))

/-- The adversary of the network with its calls by `impl`. -/
abbrev mapNet (A : NetAdversary hs C E) : NetAdversary hs' C E where
  State := A.State
  start := simulateQ impl A.start
  round state sent := simulateQ impl (A.round state sent)

private theorem simulateQ_stepRound {α : Type} (D : Coalition C) (A : NetAdversary hs C E)
    (state : A.State) (steps : C.Party → Step hs C E G α) :
    (fun r => (r.1, fun j => mapStep impl (r.2.1 j), r.2.2)) <$>
        simulateQ impl (stepRound publicRoles D A state steps) =
      stepRound publicRoles D (mapNet impl A) state fun j => mapStep impl (steps j) := by
  unfold stepRound
  simp only [publicRoles, simulateQ_bind, map_bind, mapStep_outbox]
  refine bind_congr fun r => ?_
  rw [map_sequenceFin (simulateQ_isMonadHom impl)]
  have e : ∀ S : OracleComp (unifSpec + hs') (C.Party → Step hs C E G α),
      (S >>= fun a => pure (r.1, fun j => mapStep impl (a j), r.2)) =
        ((fun a j => mapStep impl (a j)) <$> S) >>= fun a => pure (r.1, a, r.2) := fun S => by
    simp
  simp only [simulateQ_pure, map_pure]
  rw [e, sequenceFin_map_pi]
  congr 1
  congr 1
  funext j
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp [mapStep]
  · simp only [mapStep_delivered]
    simp only [mapStep]
    split_ifs
    · simp [mapStep]
    · exact simulateQ_advance impl _
  · simp [mapStep]

private theorem simulateQ_executeRounds {α : Type} (D : Coalition C) (A : NetAdversary hs C E) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α),
      simulateQ impl (executeRounds publicRoles D A fuel state steps) =
        executeRounds publicRoles D (mapNet impl A) fuel state fun j => mapStep impl (steps j)
  | 0, state, steps => by simp [executeRounds]
  | fuel + 1, state, steps => by
    simp only [executeRounds, mapStep_isDone, mapStep_output]
    split_ifs
    · simp
    · rw [simulateQ_bind, ← simulateQ_stepRound]
      simp only [bind_map_left]
      exact bind_congr fun r => simulateQ_executeRounds D A fuel r.1 r.2.1

private theorem simulateQ_startSteps {α : Type} (D : Coalition C) (program : C.Party → PartyM hs C E G α) :
    (fun steps j => mapStep impl (steps j)) <$> simulateQ impl (startSteps publicRoles D program) =
      startSteps publicRoles D fun i => mapParty impl (program i) := by
  unfold startSteps
  rw [map_sequenceFin (simulateQ_isMonadHom impl), sequenceFin_map_pi]
  congr 1
  funext i
  split_ifs
  · simp [mapStep]
  · exact simulateQ_advance impl _

/-- One phase commutes with the map of the local calls. -/
theorem simulateQ_executePhase {α : Type} (D : Coalition C) (A : NetAdversary hs C E) (fuel : ℕ)
    (state : A.State) (program : C.Party → PartyM hs C E G α) :
    simulateQ impl (executePhase publicRoles D A fuel state program) =
      executePhase publicRoles D (mapNet impl A) fuel state fun i => mapParty impl (program i) := by
  unfold executePhase
  rw [simulateQ_bind, ← simulateQ_startSteps, bind_map_left]
  exact bind_congr fun steps => simulateQ_executeRounds impl D A fuel state steps

/-- The vote commutes with the map of the local calls. -/
theorem simulateQ_voteRound (D : Coalition C) (A : NetAdversary hs C E) (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    simulateQ impl (voteRound publicRoles D A state vote) =
      voteRound publicRoles D (mapNet impl A) state fun j => (vote j).map (simulateQ impl) := by
  unfold voteRound
  rw [simulateQ_bind, map_sequenceFin (simulateQ_isMonadHom impl)]
  congr 1
  · congr 1
    funext j
    dsimp only
    rcases vote j with _ | hashed
    · simp
    · simp only [Option.map_some]
      split_ifs <;> simp [publicRoles]
  · funext honest
    simp only [publicRoles, simulateQ_bind, mapNet]
    refine bind_congr fun p => ?_
    rcases p with ⟨s, sent⟩
    simp

end Executor
