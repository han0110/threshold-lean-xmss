module

public import ThresholdLeanXmssDkg.Proofs.Execution

/-!
# Proofs: the executor of the hybrid model

The executor with the functionality branch of GS20, Section 3.1, and the adversary that answers
the leaks of a functionality.
On a program that makes no call it is the executor of the games.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- A rushing adversary that also answers the leaks of the functionality of the hybrid model. -/
structure HybridAdversary (hs : OracleSpec ι) (C : Committee) (E L R : Type) extends
    NetAdversary hs C E where
  answer : State → L → OracleComp (unifSpec + hs) (State × R)

section Network

variable {α : Type}

def _root_.ThresholdLeanXmss.Dkg.Step.callInput : Step hs C E G α → Option κ
  | .call input _ => some input
  | _ => none

end Network

section Execution

variable {m : Type → Type} [Monad m] {I O L R α : Type}

/-- The functionality of the hybrid model on the inputs of the honest operators.
If an honest operator has no input, every honest operator aborts and nothing leaks. -/
def runFunctionality (Ro : Roles hs m) (D : C.Coalition) (A : HybridAdversary hs C E L R)
    (F : Functionality hs C I O L R) (state : A.State) (inputs : C.Party → Option I) :
    m (A.State × (C.Party → Option O)) := do
  if ¬ ∀ i, i ∉ D.1 → (inputs i).isSome then return (state, fun _ => none)
  let impl : QueryImpl ((unifSpec + hs) + (L →ₒ R)) (StateT A.State m) :=
    (fun t => StateT.lift (Ro.honest (OracleComp.lift (OracleSpec.query t)))) +
    (fun (l : L) => (StateT.mk fun st => do
      let (st, r) ← Ro.adversary (A.answer st l)
      pure (r, st) : StateT A.State m R))
  let (outputs, state) ← (simulateQ impl (F.run D inputs)).run state
  pure (state, outputs)

/-- One synchronous step.
When every running honest operator calls the functionality, it runs.
Otherwise one round runs, and an honest operator that calls out of turn aborts. -/
def hybridStepRound (Ro : Roles hs m) (D : C.Coalition) (A : HybridAdversary hs C E L R)
    (F : Functionality hs C I O L R) (state : A.State)
    (steps : C.Party → Step hs C E (CallSpec I O) α) :
    m (A.State × (C.Party → Step hs C E (CallSpec I O) α) ×
      (C.Party → C.Party → Option (Msg E))) := do
  if (∃ i, i ∉ D.1 ∧ (steps i).callInput.isSome) ∧
      ∀ i, i ∉ D.1 → (steps i).callInput.isSome ∨ (steps i).isDone then
    let (state, outputs) ← runFunctionality Ro D A F state fun i =>
      if i ∈ D.1 then none else (steps i).callInput
    let steps' ← OverPermutation.sequenceFin fun j => match steps j with
      | .call _ resume => if j ∈ D.1 then pure (Step.done none) else
          Ro.honest (advance (resume (outputs j)))
      | step => pure step
    pure (state, steps', fun _ _ => none)
  else
    let (state, sent) ← Ro.adversary (A.round state fun c i =>
      if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none)
    let steps' ← OverPermutation.sequenceFin fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          Ro.honest (advance (resume fun k => if k ∈ D.1 then sent k j else (steps k).delivered j))
      | .call _ _ => pure (Step.done none)
    pure (state, steps', sent)

/-- Run the honest programs for at most `fuel` steps.
A program that is still running then aborts. -/
def hybridExecuteRounds (Ro : Roles hs m) (D : C.Coalition) (A : HybridAdversary hs C E L R)
    (F : Functionality hs C I O L R) :
    ℕ → A.State → (C.Party → Step hs C E (CallSpec I O) α) → m (A.State × (C.Party → Option α))
  | 0, state, steps => pure (state, fun i => (steps i).output)
  | fuel + 1, state, steps =>
    if ∀ i, i ∉ D.1 → (steps i).isDone then pure (state, fun i => (steps i).output) else do
    let (state, steps, _) ← hybridStepRound Ro D A F state steps
    hybridExecuteRounds Ro D A F fuel state steps

/-- One phase of at most `fuel` steps. -/
def hybridExecutePhase (Ro : Roles hs m) (D : C.Coalition) (A : HybridAdversary hs C E L R)
    (F : Functionality hs C I O L R) (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs C E (CallSpec I O) α) :
    m (A.State × (C.Party → Option α)) := do
  hybridExecuteRounds Ro D A F fuel state (← startSteps Ro D program)

/-- A step of a program with no call has no call input. -/
theorem _root_.ThresholdLeanXmss.Dkg.Step.callInput_real (s : Step hs C E RealSpec α) : s.callInput = none := by
  rcases s with _ | _ | ⟨x, _⟩
  · rfl
  · rfl
  · exact x.elim

theorem hybridStepRound_real (Ro : Roles hs m) (D : C.Coalition) (A : HybridAdversary hs C E L R)
    (F : Functionality hs C PEmpty PEmpty L R) (state : A.State)
    (steps : C.Party → Step hs C E RealSpec α) :
    hybridStepRound Ro D A F state steps = stepRound Ro D A.toNetAdversary state steps := by
  simp only [hybridStepRound, stepRound, Step.callInput_real, Option.isSome_none,
    Bool.false_eq_true, and_false, exists_false, false_and, ite_false]
  refine bind_congr fun x => ?_
  congr 2
  funext j
  rcases steps j with _ | _ | ⟨y, _⟩
  · rfl
  · rfl
  · exact y.elim

theorem hybridExecuteRounds_real (Ro : Roles hs m) (D : C.Coalition)
    (A : HybridAdversary hs C E L R) (F : Functionality hs C PEmpty PEmpty L R) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E RealSpec α),
      hybridExecuteRounds Ro D A F fuel state steps =
        executeRounds Ro D A.toNetAdversary fuel state steps
  | 0, _, _ => rfl
  | fuel + 1, state, steps => by
    simp only [hybridExecuteRounds, executeRounds, hybridStepRound_real]
    split_ifs
    · rfl
    · exact bind_congr fun p => hybridExecuteRounds_real Ro D A F fuel p.1 p.2.1

/-- On a program that makes no call, the executor of the hybrid model is the executor of the
games. -/
theorem hybridExecutePhase_real (Ro : Roles hs m) (D : C.Coalition)
    (A : HybridAdversary hs C E L R) (F : Functionality hs C PEmpty PEmpty L R) (fuel : ℕ)
    (state : A.State) (program : C.Party → PartyM hs C E RealSpec α) :
    hybridExecutePhase Ro D A F fuel state program =
      executePhase Ro D A.toNetAdversary fuel state program := by
  simp only [hybridExecutePhase, executePhase]
  exact bind_congr fun steps => hybridExecuteRounds_real Ro D A F fuel state steps

end Execution

/-! ## The honest network of the hybrid model

With no corrupt operator and the honest adversary, an execution is one computation in the local
oracles on the free copy. -/

section Honest

variable {I O L R α : Type}

/-- The local oracles answer themselves, and each leak gets the reply `reply`. -/
def replyImpl (reply : L → R) : QueryImpl ((unifSpec + hs) + (L →ₒ R)) (OracleComp (unifSpec + hs)) :=
  (fun (t : (unifSpec + hs).Domain) => OracleComp.lift (OracleSpec.query t)) +
    fun (l : L) => (pure (reply l) : OracleComp (unifSpec + hs) R)

/-- A functionality in an honest run. -/
def honestFunctionality (F : Functionality hs C I O L R) (reply : L → R)
    (inputs : C.Party → Option I) : OracleComp (unifSpec + hs) (C.Party → Option O) :=
  if ¬ ∀ i, (inputs i).isSome then pure fun _ => none else
    simulateQ (replyImpl reply) (F.run noCoalition inputs)

/-- One step of the honest network, which is `hybridStepRound` with no corrupt operator. -/
def hybridHonestStep (F : Functionality hs C I O L R) (reply : L → R)
    (steps : C.Party → Step hs C E (CallSpec I O) α) :
    OracleComp (unifSpec + hs) (C.Party → Step hs C E (CallSpec I O) α) :=
  if (∃ i, (steps i).callInput.isSome) ∧ ∀ i, (steps i).callInput.isSome ∨ (steps i).isDone then do
    let outputs ← honestFunctionality F reply fun i => (steps i).callInput
    OverPermutation.sequenceFin fun j => match steps j with
      | .call _ resume => advance (resume (outputs j))
      | step => pure step
  else
    OverPermutation.sequenceFin fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => advance (resume fun k => (steps k).delivered j)
      | .call _ _ => pure (Step.done none)

/-- At most `fuel` steps of the honest network. -/
def hybridHonestRounds (F : Functionality hs C I O L R) (reply : L → R) :
    ℕ → (C.Party → Step hs C E (CallSpec I O) α) → OracleComp (unifSpec + hs) (C.Party → Option α)
  | 0, steps => pure fun i => (steps i).output
  | fuel + 1, steps =>
    if ∀ i, (steps i).isDone then pure fun i => (steps i).output else
      hybridHonestStep F reply steps >>= hybridHonestRounds F reply fuel

/-- With no call, an honest step is one round, and each waiting operator reads what the others
deliver. -/
theorem hybridHonestStep_of_no_call (F : Functionality hs C I O L R) (reply : L → R)
    (steps : C.Party → Step hs C E (CallSpec I O) α) (h : ∀ i, (steps i).callInput = none) :
    hybridHonestStep F reply steps = OverPermutation.sequenceFin fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => advance (resume fun k => (steps k).delivered j)
      | .call _ _ => pure (Step.done none) := by
  unfold hybridHonestStep
  rw [ite_eq_right]
  rintro ⟨⟨i, hi⟩, -⟩
  simp [h i] at hi

/-- When every operator is done, the honest network returns the outputs for every fuel. -/
theorem hybridHonestRounds_done (F : Functionality hs C I O L R) (reply : L → R) (fuel : ℕ)
    (steps : C.Party → Step hs C E (CallSpec I O) α) (h : ∀ i, (steps i).isDone) :
    hybridHonestRounds F reply fuel steps = pure fun i => (steps i).output := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [hybridHonestRounds, h]

theorem hybridHonestRounds_succ (F : Functionality hs C I O L R) (reply : L → R) (fuel : ℕ)
    (steps : C.Party → Step hs C E (CallSpec I O) α) (h : ¬ ∀ i, (steps i).isDone) :
    hybridHonestRounds F reply (fuel + 1) steps =
      hybridHonestStep F reply steps >>= hybridHonestRounds F reply fuel := by
  simp [hybridHonestRounds, h]

/-- A round of operators that all wait in `exchange`.
Each one resumes with the messages to it. -/
theorem hybridHonestStep_exchange (F : Functionality hs C I O L R) (reply : L → R)
    (outbox : C.Party → Mail C E) (f : C.Party → Mail C E → PartyM hs C E (CallSpec I O) α) :
    hybridHonestStep F reply (fun i => .wait (outbox i) (exchangeResume (f i))) =
      OverPermutation.sequenceFin fun j => advance (exchangeResume (f j) fun k => outbox k j) :=
  hybridHonestStep_of_no_call F reply _ fun _ => rfl

end Honest

end ThresholdLeanXmssSecurity
