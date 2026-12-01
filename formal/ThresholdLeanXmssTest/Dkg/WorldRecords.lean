module

public import ThresholdLeanXmssDkg.Proofs.World.Bridge
public import ThresholdLeanXmssDkg.Proofs.World.Inline

/-!
# The executor with a record for each operator

A program gives its output with a record, and an operator that aborts keeps its record.
With the records dropped, the executor is the executor of the DKG.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}
  {α R : Type}

/-! ## The steps with a record -/

/-- A program stopped at its output with its record, at its next round, or at its next call. -/
inductive RStep (hs : OracleSpec ι) (C : Committee) (E : Type) {κ : Type} (G : OracleSpec κ)
    (α R : Type) where
  | done (out : Option α) (record : R)
  | wait (outbox : Mail C E)
      (resume : Mail C E → OracleComp (PartySpec hs C E G) (Option α × R))
  | call (input : κ) (resume : G input → OracleComp (PartySpec hs C E G) (Option α × R))

/-- A step with its record dropped. -/
def RStep.erase : RStep hs C E G α R → Step hs C E G α
  | .done out _ => .done out
  | .wait outbox resume => .wait outbox fun inbox => Prod.fst <$> resume inbox
  | .call input resume => .call input fun r => Prod.fst <$> resume r

/-- Run the local steps of a program up to its output, its next round or its next call. -/
def advanceR : OracleComp (PartySpec hs C E G) (Option α × R) →
    OracleComp (unifSpec + hs) (RStep hs C E G α R)
  | .pure out => pure (.done out.1 out.2)
  | .liftBind (Sum.inl (Sum.inl q)) k => do
      let r ← OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) q)
      advanceR (k r)
  | .liftBind (Sum.inl (Sum.inr outbox)) k => pure (.wait outbox k)
  | .liftBind (Sum.inr input) k => pure (.call input k)

def RStep.outbox : RStep hs C E G α R → Mail C E
  | .wait outbox _ => outbox
  | _ => fun _ => none

/-- The message to `j` in a round, with the abort frame of an operator that aborted. -/
def RStep.delivered : RStep hs C E G α R → Mail C E
  | .wait outbox _ => outbox
  | .done none _ => fun _ => some .abort
  | _ => fun _ => none

def RStep.output : RStep hs C E G α R → Option α
  | .done out _ => out
  | _ => none

def RStep.isDone : RStep hs C E G α R → Prop
  | .done _ _ => True
  | _ => False

/-- The record of a step, or `blank` before the end. -/
def RStep.record (blank : R) : RStep hs C E G α R → R
  | .done _ record => record
  | _ => blank

theorem RStep.isDone_erase (s : RStep hs C E G α R) : s.erase.isDone = s.isDone := by
  cases s <;> rfl

theorem RStep.outbox_erase (s : RStep hs C E G α R) : s.erase.outbox = s.outbox := by
  cases s <;> rfl

theorem RStep.delivered_erase (s : RStep hs C E G α R) : s.erase.delivered = s.delivered := by
  rcases s with ⟨_ | _, _⟩ | _ | _ <;> rfl

theorem RStep.output_erase (s : RStep hs C E G α R) : s.erase.output = s.output := by
  cases s <;> rfl

/-- With the records dropped, `advanceR` is `advance`. -/
theorem advanceR_erase (oa : OracleComp (PartySpec hs C E G) (Option α × R)) :
    RStep.erase <$> advanceR oa = advance (Prod.fst <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    rcases t with (t | outbox) | input
    · have h : ∀ {γ : Type}
          (g : (unifSpec + hs).Range t → OracleComp (PartySpec hs C E G) (Option γ)),
          advance (liftM (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t)))
            >>= g) =
            OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>=
              fun r => advance (g r) :=
        fun g => rfl
      have hR : ∀ (g : (unifSpec + hs).Range t →
          OracleComp (PartySpec hs C E G) (Option α × R)),
          advanceR (liftM (OracleSpec.query (spec := PartySpec hs C E G) (Sum.inl (Sum.inl t)))
            >>= g) =
            OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>=
              fun r => advanceR (g r) :=
        fun g => rfl
      rw [map_bind, h, hR, map_bind]
      simp only [ih]
    · rw [map_bind]
      rfl
    · rw [map_bind]
      rfl

/-! ## The executor with the records -/

section Execution

variable {m : Type → Type} [Monad m] {ρ : Type}

/-- One synchronous round with the records.
An operator that `stepRound` sets to an abort gets the record `blank`. -/
def stepRoundR (Ro : Roles hs m) (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ)
    (state : A.State) (steps : C.Party → RStep hs C E G α ρ) :
    m (A.State × (C.Party → RStep hs C E G α ρ) × (C.Party → C.Party → Option (Msg E))) := do
  let (state, sent) ← Ro.adversary (A.round state fun c i =>
    if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none)
  let steps' ← OverPermutation.sequenceFin fun j => match steps j with
    | .done out record => pure (RStep.done out record)
    | .wait _ resume => if j ∈ D.1 then pure (RStep.done none blank) else
        Ro.honest (advanceR (resume fun k =>
          if k ∈ D.1 then sent k j else (steps k).delivered j))
    | .call _ _ => pure (RStep.done none blank)
  pure (state, steps', sent)

/-- Run the honest programs for at most `fuel` rounds, with the last step of each operator. -/
def executeRoundsR (Ro : Roles hs m) (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ) :
    ℕ → A.State → (C.Party → RStep hs C E G α ρ) → m (A.State × (C.Party → RStep hs C E G α ρ))
  | 0, state, steps => pure (state, steps)
  | fuel + 1, state, steps =>
    if ∀ i, i ∉ D.1 → (steps i).isDone then pure (state, steps) else do
    let (state, steps, _) ← stepRoundR Ro D A blank state steps
    executeRoundsR Ro D A blank fuel state steps

/-- The first steps of the honest programs with the records. -/
def startStepsR (Ro : Roles hs m) (D : C.Coalition) (blank : ρ)
    (program : C.Party → OracleComp (PartySpec hs C E G) (Option α × ρ)) :
    m (C.Party → RStep hs C E G α ρ) :=
  OverPermutation.sequenceFin fun i =>
    if i ∈ D.1 then pure (RStep.done none blank) else Ro.honest (advanceR (program i))

/-- One phase of at most `fuel` rounds with the records. -/
def executePhaseR (Ro : Roles hs m) (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ)
    (fuel : ℕ) (state : A.State)
    (program : C.Party → OracleComp (PartySpec hs C E G) (Option α × ρ)) :
    m (A.State × (C.Party → RStep hs C E G α ρ)) := do
  executeRoundsR Ro D A blank fuel state (← startStepsR Ro D blank program)

variable [LawfulMonad m]

variable (Ro : Roles hs m)
  (hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
    Ro.honest (g <$> oa) = g <$> Ro.honest oa)
  (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ)

include hRo

/-- With the records dropped, one round with the records is one round. -/
theorem stepRoundR_erase (state : A.State) (steps : C.Party → RStep hs C E G α ρ) :
    (fun r => (r.1, (fun i => (r.2.1 i).erase), r.2.2)) <$>
        stepRoundR Ro D A blank state steps =
      stepRound Ro D A state fun i => (steps i).erase := by
  simp only [stepRoundR, stepRound, map_bind, map_pure, RStep.outbox_erase]
  refine bind_congr fun x => ?_
  have h : (OverPermutation.sequenceFin fun j => match (steps j).erase with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          Ro.honest (advance (resume fun k =>
            if k ∈ D.1 then x.2 k j else ((steps k).erase).delivered j))
      | .call _ _ => pure (Step.done none)) =
      (fun v => RStep.erase ∘ v) <$> OverPermutation.sequenceFin fun j =>
        match steps j with
        | .done out record => pure (RStep.done out record)
        | .wait _ resume => if j ∈ D.1 then pure (RStep.done none blank) else
            Ro.honest (advanceR (resume fun k =>
              if k ∈ D.1 then x.2 k j else (steps k).delivered j))
        | .call _ _ => pure (RStep.done none blank) := by
    rw [← sequenceFin_map]
    congr 1
    funext j
    cases steps j with
    | done out record => simp [RStep.erase]
    | wait outbox resume =>
        simp only [RStep.delivered_erase]
        change (if j ∈ D.1 then pure (Step.done none) else
          Ro.honest (advance (Prod.fst <$> resume fun k =>
            if k ∈ D.1 then x.2 k j else (steps k).delivered j))) = _
        split_ifs
        · simp [RStep.erase]
        · rw [← hRo, advanceR_erase]
    | call input resume => simp [RStep.erase]
  refine Eq.trans ?_
    (congrArg (fun z => z >>= fun steps' => pure (x.1, steps', x.2)) h.symm)
  rw [bind_map_left]
  rfl

/-- With the records dropped, the rounds with the records are the rounds. -/
theorem executeRoundsR_erase (fuel : ℕ) (state : A.State)
    (steps : C.Party → RStep hs C E G α ρ) :
    (fun r => (r.1, fun i => (r.2 i).output)) <$> executeRoundsR Ro D A blank fuel state steps =
      executeRounds Ro D A fuel state fun i => (steps i).erase := by
  induction fuel generalizing state steps with
  | zero => simp [executeRoundsR, executeRounds, RStep.output_erase]
  | succ fuel ih =>
      simp only [executeRoundsR, executeRounds, RStep.isDone_erase]
      split_ifs
      · simp [RStep.output_erase]
      · rw [← stepRoundR_erase Ro hRo D A blank, map_bind, bind_map_left]
        exact bind_congr fun r => ih r.1 r.2.1

/-- With the records dropped, a phase with the records is the phase of the programs with no
record. -/
theorem executePhaseR_erase (fuel : ℕ) (state : A.State)
    (program : C.Party → OracleComp (PartySpec hs C E G) (Option α × ρ)) :
    (fun r => (r.1, fun i => (r.2 i).output)) <$>
        executePhaseR Ro D A blank fuel state program =
      executePhase Ro D A fuel state fun i => OptionT.mk (Prod.fst <$> program i) := by
  have hs : startSteps Ro D (fun i => (OptionT.mk (Prod.fst <$> program i) : PartyM hs C E G α)) =
      (fun v => RStep.erase ∘ v) <$> startStepsR Ro D blank program := by
    rw [startSteps, startStepsR, ← sequenceFin_map]
    congr 1
    funext i
    split_ifs
    · simp [RStep.erase]
    · rw [← hRo, advanceR_erase]
      rfl
  simp only [executePhaseR, executePhase, map_bind, hs, bind_map_left]
  exact bind_congr fun steps => executeRoundsR_erase Ro hRo D A blank fuel state steps

end Execution

end ThresholdLeanXmss.Dkg
