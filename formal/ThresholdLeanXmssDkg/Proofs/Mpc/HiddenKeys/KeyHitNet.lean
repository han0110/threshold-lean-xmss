module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HiddenKeys.KeyBadNet

/-!
# The calls of a phase on the network, for each spec

A phase and a vote make only calls with a property `Pl`, when the honest programs and the rounds of
the network adversary make only such calls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc.AnySpec

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type}

/-- Each call of a program of an operator, after each answer, is a local call with `Pl`, or a
round. -/
def POk (Pl : (unifSpec + hs).Domain → Prop) {α : Type} (y : PartyM hs C E RealSpec α) : Prop :=
  Reach (PartyQuery C E Pl) (fun _ => True) y.run

section Phase

variable (Pl : (unifSpec + hs).Domain → Prop)

/-- The rest of a stopped program makes only local calls with `Pl`. -/
private def StepOk {β : Type} : Step (hs) C E RealSpec β → Prop
  | .done _ => True
  | .wait _ resume => ∀ inbox, Reach (PartyQuery C E Pl) (fun _ => True) (resume inbox)
  | .call _ resume => ∀ u, Reach (PartyQuery C E Pl) (fun _ => True) (resume u)

variable {Pl}

private theorem advance_reach {β : Type} :
    ∀ (op : OracleComp (PartySpec (hs) C E RealSpec) (Option β)),
      Reach (PartyQuery C E Pl) (fun _ => True) op → Reach Pl (StepOk Pl) (advance op)
  | .pure out, _ => by
      simp only [advance]
      exact reach_pure trivial
  | .liftBind (Sum.inl (Sum.inl q)) k, h =>
      ⟨h.1 q rfl, fun u => reach_bind _ _ (advance_reach (k u) (h.2 u)) fun _ h' => h'⟩
  | .liftBind (Sum.inl (Sum.inr outbox)) k, h => by
      simp only [advance]
      exact reach_pure fun u => h.2 u
  | .liftBind (Sum.inr input) k, h => by
      simp only [advance]
      exact reach_pure fun u => h.2 u

private theorem sequenceFin_reach {α : Type} :
    ∀ {n : ℕ} (Q : Fin n → α → Prop) (X : Fin n → OracleComp (unifSpec + hs) α),
      (∀ i, Reach Pl (Q i) (X i)) → Reach Pl (fun z => ∀ i, Q i (z i)) (OverPermutation.sequenceFin X)
  | 0, Q, X, _ => reach_pure fun i => i.elim0
  | n + 1, Q, X, h => by
      unfold OverPermutation.sequenceFin
      refine reach_bind _ _ (h 0) fun a ha => reach_bind _ _
        (sequenceFin_reach (fun i : Fin n => Q i.succ) (fun i => X i.succ) fun i => h i.succ)
        fun t ht => reach_pure fun i => ?_
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact ht i

variable (D : Coalition C) (net : NetAdversary (hs) C E)
  (hnet : ∀ state sent, Reach Pl (fun _ => True) (net.round state sent))

include hnet

private theorem stepRound_reach {β : Type} (state : net.State)
    (steps : C.Party → Step (hs) C E RealSpec β) (h : ∀ j, StepOk Pl (steps j)) :
    Reach Pl (fun z => ∀ j, StepOk Pl (z.2.1 j)) (stepRound publicRoles D net state steps) := by
  unfold stepRound
  simp only [publicRoles]
  refine reach_bind _ _ (hnet _ _) fun out _ => ?_
  refine reach_bind _ _ (sequenceFin_reach (fun _ => StepOk Pl) _ fun j => ?_) fun steps' h' =>
    reach_pure h'
  rcases hj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact reach_pure trivial
  · by_cases hD : j ∈ D.1
    · simp only [hD, ite_true]
      exact reach_pure trivial
    · simp only [hD, ite_false]
      have hr := h j
      rw [hj] at hr
      exact advance_reach _ (hr _)
  · exact reach_pure trivial

private theorem executeRounds_reach {β : Type} :
    ∀ (fuel : ℕ) (state : net.State) (steps : C.Party → Step (hs) C E RealSpec β),
      (∀ j, StepOk Pl (steps j)) →
        Reach Pl (fun _ => True) (executeRounds publicRoles D net fuel state steps)
  | 0, state, steps, _ => reach_pure trivial
  | fuel + 1, state, steps, h => by
      simp only [executeRounds]
      split_ifs
      · exact reach_pure trivial
      · exact reach_bind _ _ (stepRound_reach D net hnet state steps h) fun z hz =>
          executeRounds_reach fuel z.1 z.2.1 hz

/-- A network phase preserves a query restriction shared by honest programs and adversary
rounds. -/
private theorem executePhase_reach {β : Type} (fuel : ℕ) (state : net.State)
    (program : C.Party → PartyM (hs) C E RealSpec β)
    (hp : ∀ i, i ∉ D.1 → POk Pl (program i)) :
    Reach Pl (fun _ => True) (executePhase publicRoles D net fuel state program) := by
  unfold executePhase startSteps
  simp only [publicRoles]
  refine reach_bind _ _ (sequenceFin_reach (fun _ => StepOk Pl) _ fun i => ?_) fun steps hs =>
    executeRounds_reach D net hnet fuel state steps hs
  by_cases hD : i ∈ D.1
  · simp only [hD, ite_true]
    exact reach_pure trivial
  · simp only [hD, ite_false]
    exact advance_reach _ (hp i hD)

/-- A vote makes only calls with `Pl`, when each honest vote and each round of the adversary
does. -/
private theorem voteRound_reach (state : net.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed))
    (hv : ∀ j x, vote j = some x → Reach Pl (fun _ => True) x) :
    Reach Pl (fun _ => True) (voteRound publicRoles D net state vote) := by
  unfold voteRound
  simp only [publicRoles]
  refine reach_bind _ _ (sequenceFin_reach (fun _ _ => True) _ fun j => ?_) fun _ _ =>
    reach_bind _ _ (hnet _ _) fun _ _ => reach_pure trivial
  rcases hj : vote j with _ | x
  · exact reach_pure trivial
  · dsimp only
    split_ifs
    · exact reach_pure trivial
    · exact reach_map _ (hv j x hj) fun _ _ => trivial

end Phase

section Ceremony

variable (D : Coalition C) (Pl : (unifSpec + hs).Domain → Prop)

variable {F : MpcFamily C} in
/-- The honest programs of a ceremony make only local calls with `Pl`. -/
def ProgramOk
    (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)) :
    Prop :=
  ∀ session tree, Reach Pl (fun ps => ∀ i, i ∉ D.1 → POk Pl (ps i)) (program session tree)

variable {F : MpcFamily C} in
/-- `ProgramOk` grows with the property of the calls. -/
theorem programOk_mono {D : Coalition C} {Pl Pl' : (unifSpec + hs).Domain → Prop}
    (hP : ∀ t, Pl t → Pl' t)
    {program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out)}
    (h : ProgramOk D Pl program) : ProgramOk D Pl' program := fun session tree =>
  reach_mono hP (fun _ hps i hi => reach_mono (fun _ ht q e => hP _ (ht q e)) (fun _ h => h) _
    (hps i hi)) _ (h session tree)

/-- A simulation of a computation whose calls have `Pout` makes only calls with `Pl`, when each
answer to a call with `Pout` does, from each state. -/
theorem reach_simulateQ_run {κ σ α : Type} {spec' : OracleSpec κ} (Pout : κ → Prop)
    (impl : QueryImpl spec' (StateT σ (OracleComp (unifSpec + hs))))
    (himpl : ∀ t, Pout t → ∀ s, Reach Pl (fun _ => True) ((impl t).run s)) :
    ∀ (oa : OracleComp spec' α), Reach Pout (fun _ => True) oa →
      ∀ s, Reach Pl (fun _ => True) ((simulateQ impl oa).run s) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ s
    simp only [simulateQ_pure, StateT.run_pure]
    exact reach_pure trivial
  | query_bind t k ih =>
    intro h s
    obtain ⟨ht, hk⟩ : Pout t ∧ ∀ u, Reach Pout (fun _ => True) (k u) := h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind]
    exact reach_bind _ _ (himpl t ht s) fun p _ => ih p.1 (hk p.1) p.2

variable {D Pl} (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony request inherits the query restriction of its honest programs, monitor, votes and
adversary rounds. -/
theorem sessionRequest_reach {α : Type} (hprog : ProgramOk D Pl program)
    (hmon : ∀ keys tree outputs, Reach Pl (fun _ => True) (monitor keys tree outputs))
    (hvote : ∀ publicParam tree t, Reach Pl (fun _ => True) (F.runVote hash publicParam tree t))
    (net : NetAdversary hs C E) (hnet : ∀ state sent, Reach Pl (fun _ => True) (net.round state sent))
    (tree : F.Request) (st : SessionState F net.State α) :
    Reach Pl (fun _ => True)
      ((sessionRequest publicRoles hash mode D sessions program monitor net
        tree).run st) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, publicRoles]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine reach_bind _ _ (hprog _ _) fun parties hp => ?_
    refine reach_bind _ _ (executePhase_reach D net hnet _ _ _ hp) fun r _ => ?_
    rcases r with ⟨state, outputs⟩
    refine reach_bind _ _ (hmon _ _ _) fun bad _ => ?_
    refine reach_bind _ _ (voteRound_reach D net hnet _ _ fun j x hx => ?_) fun r' _ => ?_
    · obtain ⟨t, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hvote _ _ _
    · rcases r' with ⟨_, _⟩
      simp only [StateT.run_set, StateT.run_pure, pure_bind]
      exact reach_pure trivial
  · simp only [StateT.run_pure]
    exact reach_pure trivial

/-- The adversary's main computation respects the common query restriction of its own calls,
ceremony handlers and auxiliary answers. -/
theorem mpcImpl_reach (hprog : ProgramOk D Pl program)
    (hmon : ∀ keys tree outputs, Reach Pl (fun _ => True) (monitor keys tree outputs))
    (hvote : ∀ publicParam tree t, Reach Pl (fun _ => True) (F.runVote hash publicParam tree t))
    {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hnet : ∀ state sent, Reach Pl (fun _ => True) (A.net.round state sent))
    (hX : ∀ held state x, Reach Pl (fun _ => True) (X.answer held state x))
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (ht : ∀ q, t = .inl q → Pl q) (st : SessionState F A.net.State X.State) :
    Reach Pl (fun _ => True)
      ((mpcImpl publicRoles hash mode D sessions program monitor A t).run st) := by
  rcases t with q | (tree | x) | (_ | state)
  · simp only [mpcImpl, publicRoles, StateT.run_lift]
    exact reach_query_bind _ _ (ht q rfl) fun _ => reach_pure trivial
  · exact sessionRequest_reach hash F mode sessions program monitor hprog hmon hvote
      A.net hnet tree st
  · simp only [mpcImpl, mpcAuxRequest, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_lift, bind_assoc, publicRoles]
    refine reach_bind _ _ (hX _ _ _) fun r _ => ?_
    simp only [StateT.run_set, StateT.run_pure, pure_bind]
    exact reach_pure trivial
  · exact reach_pure trivial
  · exact reach_pure trivial

end Ceremony

end ThresholdLeanXmss.Mpc.AnySpec
