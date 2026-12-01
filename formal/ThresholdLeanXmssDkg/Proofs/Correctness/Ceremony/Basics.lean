module

public import ThresholdLeanXmssDkg.Proofs.Base.Functionalities
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutRun
public import ThresholdLeanXmssDkg.Proofs.Correctness.RecordedRun
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Final

/-!
# The facts of the old run level that the ceremony lemma uses

`CheckHop` bounds an accepted check from a start with the premises of the batch check, and
`checkHop_of_isQueryBoundP` proves it from `batchCheckSound`. `SoundAt` is an accepted sound case
at the joint start of the check of batch `k`. `executePhaseR_erase` drops the records of a recorded
phase. `KeysFresh` states that no PRSS key of a start has a cell in the hidden cache, and
`prReal_exists_finset_le` is the union bound over a finite set.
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

/-! ## The bound of a check from the soundness of the batch check -/

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The soundness of the batch check with agreeing copies, with the budget of the game. -/
def CheckHop (D : C.Coalition) (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
    (q step : ℕ) : Prop :=
  ∀ c : CheckStart hs C net.State, SoundCase prims K circuits settings runLimit D q step c →
    (Pr{let out ← checkFrom prims K D net c}[∃ i, i ∉ D.1 ∧ out.1.2 i = some ()]).toReal ≤
      batchCheckError (E := E) circuits settings runLimit C q c.counts.sum

omit [Field E] [DecidableEq E] [Algebra Bit E] in
theorem batchCheckError_le_max {q count : ℕ} (h : count ∈ batchCounts circuits settings) :
    batchCheckError (E := E) circuits settings runLimit C q count ≤
      checkErrorMax (E := E) circuits settings runLimit C q :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun count =>
    (batchCheckError (E := E) circuits settings runLimit C q count).toNNReal) h))

/-- `CheckHop` holds by `batchCheckSound`.
The budget of the check start bounds the error of the batch check by `batchCheckError`. -/
theorem checkHop_of_isQueryBoundP [SampleableType E] (D : C.Coalition)
    (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (q step : ℕ)
    (hstep : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) :
    CheckHop prims K circuits settings runLimit D net q step := by
  rintro c ⟨htuple, hwrong, hmv, hagree, hfresh, seen, expansionKeys, salts, split, hcache, hseen,
    hkeys, hsalts, hround, -⟩
  have h := batchCheckSound prims K D net step hstep c.keys c.prss c.counts c.x c.L c.tg c.st
    c.world.1 c.world.2 seen expansionKeys salts split htuple hwrong hmv hagree hfresh hcache
  have hlaw : Pr{let out ← checkFrom prims K D net c}[∃ i, i ∉ D.1 ∧ out.1.2 i = some ()] =
      Pr{let out ← batchCheckOutputs prims K D net c.keys c.prss c.counts c.x c.L c.tg c.st
          c.world.1 c.world.2}[∃ i, i ∉ D.1 ∧ out.2 i = some ()] := by
    unfold checkFrom batchCheckOutputs
    rw [StateT.run'_eq, prEvent_map]
  rw [hlaw]
  refine h.trans ?_
  unfold splitBudget at hsalts
  unfold batchCheckSoundError batchCheckError batchCheckDigestError checkErrorOf soundHashError
  have h₁ : ((halvings c.counts.sum + 2) * (seen.card + checkRounds c.counts.sum * step) : ℕ) ≤
      (halvings c.counts.sum + 2) * (2 * q + 2 * gameCoinKeys circuits settings runLimit C) :=
    Nat.mul_le_mul_left _ hseen
  have h₂ : ((halvings c.counts.sum + 2) * (seen.card + checkRounds c.counts.sum * step +
      expansionKeys.card + halvings c.counts.sum + 2) : ℕ) ≤
      (halvings c.counts.sum + 2) * (2 * q + 4 * gameCoinKeys circuits settings runLimit C +
        halvings c.counts.sum + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₃ : (C.terms.length * (salts.card + 4 * checkRounds c.counts.sum * step +
      (C.n + 1) * C.terms.length) : ℕ) ≤
      C.terms.length * (6 * q + 2 * (gameBatches settings runLimit * termHashes C) +
        (C.n + 1) * C.terms.length) :=
    Nat.mul_le_mul_left _ (by rw [mul_assoc 4]; omega)
  have h₁' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 h₁)
    (sq_nonneg (Fintype.card E : ℝ))
  have h₂' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 h₂)
    (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have h₃' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 h₃)
    (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  linarith

/-- An accepted sound case at the joint start of the check of batch `k`. -/
def SoundAt (D : C.Coalition) (q step : ℕ) {σ : Type}
    (r : Option (CheckStart hs C σ) × Option ((σ × (C.Party → Option Unit)) × StreamState hs C)) :
    Prop :=
  ∃ c out, r = (some c, some out) ∧ (∃ i, i ∉ D.1 ∧ out.1.2 i = some ()) ∧
    SoundCase prims K circuits settings runLimit D q step c

/-! ## The honest output -/

/-- An honest operator has an output. -/
def HonestOutput (D : C.Coalition) {α : Type} (outputs : C.Party → Option α) : Prop :=
  ∃ i, i ∉ D.1 ∧ (outputs i).isSome

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

section Execution

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}
  {m : Type → Type} [Monad m] {α ρ : Type}

/-- A program with its record dropped. -/
def dropRecord (program : OracleComp (PartySpec hs C E G) (Option α × ρ)) : PartyM hs C E G α :=
  OptionT.mk (Prod.fst <$> program)

/-! ## The erasure theorem -/

variable [LawfulMonad m]

theorem stepRoundR_erase (Ro : Roles hs m)
    (hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
      Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ) (state : A.State)
    (steps : C.Party → RStep hs C E G α ρ) :
    stepRound Ro D A state (fun i => (steps i).erase) =
      (fun r => (r.1, (fun i => (r.2.1 i).erase), r.2.2)) <$>
        stepRoundR Ro D A blank state steps := by
  unfold stepRound stepRoundR
  simp only [RStep.outbox_erase, RStep.delivered_erase]
  simp only [map_bind, map_pure]
  refine bind_congr fun r => ?_
  rw [sequenceFin_map_bind (g := RStep.erase) (k := fun steps' => pure (r.1, steps', r.2))]
  congr 2
  funext j
  cases hs : steps j with
  | done out record => simp [RStep.erase]
  | wait outbox resume =>
    simp only [RStep.erase]
    split_ifs
    · simp [RStep.erase]
    · rw [← advanceR_erase, hRo]
  | call input resume => simp [RStep.erase]

theorem executeRoundsR_erase (Ro : Roles hs m)
    (hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
      Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → RStep hs C E G α ρ),
    executeRounds Ro D A fuel state (fun i => (steps i).erase) =
      (fun r => (r.1, fun i => (r.2 i).output)) <$> executeRoundsR Ro D A blank fuel state steps
  | 0, state, steps => by simp [executeRounds, executeRoundsR, RStep.output_erase]
  | fuel + 1, state, steps => by
    simp only [executeRounds, executeRoundsR, RStep.isDone_erase]
    split_ifs
    · simp [RStep.output_erase]
    · rw [stepRoundR_erase Ro hRo, map_bind, bind_map_left]
      refine bind_congr fun r => ?_
      exact executeRoundsR_erase Ro hRo D A blank fuel r.1 r.2.1

theorem startStepsR_erase (Ro : Roles hs m)
    (hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
      Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (blank : ρ)
    (program : C.Party → OracleComp (PartySpec hs C E G) (Option α × ρ)) :
    startSteps Ro D (fun i => dropRecord (program i)) =
      (fun steps i => (steps i).erase) <$> startStepsR Ro D blank program := by
  unfold startSteps startStepsR
  have h : ∀ i : C.Party, (if i ∈ D.1 then pure (Step.done none)
      else Ro.honest (advance (dropRecord (program i)).run)) =
      ((if i ∈ D.1 then pure (RStep.done none blank) else Ro.honest (advanceR (program i))) >>=
        fun s => pure s.erase) := by
    intro i
    split_ifs
    · simp [RStep.erase]
    · rw [show (dropRecord (program i)).run = Prod.fst <$> program i from rfl, ← advanceR_erase,
        hRo, map_eq_bind_pure_comp]
      rfl
  simp only [h]
  rw [sequenceFin_bind_pure, map_eq_bind_pure_comp]
  rfl

/-- With the records dropped, the ghost run is `executePhase` of the programs with their records
dropped, with the same state of the adversary and the same fuel.
It holds for each roles whose honest role commutes with a map, so for `worldRoles`. -/
theorem executePhaseR_erase (Ro : Roles hs m)
    (hRo : ∀ {γ δ : Type} (g : γ → δ) (oa : OracleComp (unifSpec + hs) γ),
      Ro.honest (g <$> oa) = g <$> Ro.honest oa)
    (D : C.Coalition) (A : NetAdversary hs C E) (blank : ρ) (fuel : ℕ) (state : A.State)
    (program : C.Party → OracleComp (PartySpec hs C E G) (Option α × ρ)) :
    executePhase Ro D A fuel state (fun i => dropRecord (program i)) =
      (fun r => (r.1, fun i => (r.2 i).output)) <$>
        executePhaseR Ro D A blank fuel state program := by
  unfold executePhase executePhaseR
  rw [startStepsR_erase Ro hRo, bind_map_left, map_bind]
  exact bind_congr fun steps => executeRoundsR_erase Ro hRo D A blank fuel state steps

end Execution

/-! ## The keys of the hidden names -/

section Run

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-- Operator `i` holds `key` under the hidden-capable name `name` with the PRSS keys `prss`. -/
def NameKey (i : C.Party) (prss : PrssKeys C) (name : KeyName C) (key : Seed) : Prop :=
  (∃ T, i ∈ C.holders T ∧ name = .term T ∧ key = prss.term T) ∨
    ∃ j, ∃ h : j ≠ i, name = .pair (C.pairOf i j (Ne.symm h)) ∧ key = prss.pair j

/-- No PRSS key of a joint start under a hidden name has a stream cell in the hidden cache `hidden`
of the start of the run. -/
def KeysFresh (D : C.Coalition) (hidden : HiddenCache C) {σ : Type} (c : CheckStart hs C σ) :
    Prop :=
  ∀ i, i ∉ D.1 → ∀ name key, NameKey i (c.prss i) name key → Hidden D name →
    ∀ ρ idx position, hidden ((name, key), ρ, idx, position) = none

/-! ## A union bound over a finite set -/

theorem prReal_exists_finset_le {α : Type} (mx : ProbComp α) (t : Finset ℕ) (p : ℕ → α → Prop) :
    (Pr{let a ← mx}[∃ k ∈ t, p k a]).toReal ≤ ∑ k ∈ t, (Pr{let a ← mx}[p k a]).toReal := by
  rw [← ENNReal.toReal_sum fun k _ => prEvent_ne_top _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => prEvent_ne_top _)
    (prEvent_exists_finset_le t mx p)

end Run

/-! ## Programs that reach a round -/

section Programs

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- Local work in the local oracles before the round keeps the property. -/
theorem startsWithRound_localStep_bind {α β : Type} (oa : OracleComp (LocalSpec hs C) β)
    (f : β → PartyM (RoSpec hs C) C E G α) (h : ∀ b, StartsWithRound (f b)) :
    StartsWithRound (localStep oa >>= f) := by
  intro step hstep
  rw [advance_localStep_bind, mem_support_bind_iff] at hstep
  obtain ⟨b, -, hb⟩ := hstep
  exact h b step hb

/-- A step that the honest roles of the real game give for the local work of a program, under a
handler of `WorldSpec` with a state, is a step of the plain program.
So `StartsWithRound` holds for the steps under each such handler. -/
theorem mem_support_advance_of_handler {α σ : Type}
    (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT σ ProbComp))
    (p : PartyM (RoSpec hs C) C E G α) (s : σ) (step : Step (RoSpec hs C) C E G α)
    (hstep : step ∈ support ((simulateQ impl (worldRoles.honest (advance p.run))).run' s)) :
    step ∈ support (advance p.run) :=
  support_simulateQ_subset _ _ (support_simulateQ_run'_subset impl _ s hstep)

end Programs

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
