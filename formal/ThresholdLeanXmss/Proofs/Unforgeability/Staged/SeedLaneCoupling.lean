module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneExperiment
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.FirstLaneEagerBound

/-!
# Proofs: the hidden-guess bound from a coupling with an experiment of hidden seeds

A simulator runs the adversary with no seed. Each own hash call that names a seed is a guess.
The simulator asks for a seed only at a successful `opening` or a successful `tree`.

A coupling of the eager game with an experiment of hidden seeds gives `HiddenGuessBound`.
Two experiments serve. The lazy experiment draws a seed at its first reveal. The eager experiment
of EthLib draws the table of seeds first.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational

/-- The oracles of the adversary. -/
abbrev ASpec :=
  (unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA

/-- The index of a seed. The first index is true for the top layer. -/
abbrev SI := Bool × Fin UInt32.size

/-- What the simulator keeps of a run: the public key, the output and the trace. -/
abbrev View (α : Type) := PublicKeyA × α × List Event

/-! ## The lazy experiment -/

/-- The lazy experiment, with the reveals at the end. It keeps the output and the flag. -/
def finished {α : Type} (p : OracleComp (GuessSpec SI (BitVec 128)) α) :
    ProbComp (α × Bool) := do
  let (v, st) ← (simulateQ guessImpl p).run ⟨fun _ => none, [], false⟩
  let (_, st') ← (revealAll st.guesses).run st
  pure (v, st'.fired)

/-- **The coupling of the eager game with the lazy experiment.**

The simulator makes at most one guess for each own hash call. Its flag is the hidden guess. -/
def SeedGuessCoupling
    (sim : {α : Type} → (PublicKeyA → OracleComp ASpec α) →
      OracleComp (GuessSpec SI (BitVec 128)) (View α)) : Prop :=
  ∀ {α : Type} (main : PublicKeyA → OracleComp ASpec α),
    (∀ q, (∀ pk, IsQueryBoundP (main pk)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
      IsQueryBoundP (sim main) IsGuess q) ∧
    RelTriple (tracedRun main) (finished (sim main)) (fun r y =>
      (HiddenGuess r.1 r.2.1 r.2.2.2 ↔ y.2 = true) ∧
      (y.2 = false → r.2 = y.1))

/-- **The lazy coupling gives the hidden-guess bound.** -/
theorem hiddenGuessBound_of_seedGuessCoupling
    (sim : {α : Type} → (PublicKeyA → OracleComp ASpec α) →
      OracleComp (GuessSpec SI (BitVec 128)) (View α))
    (h : SeedGuessCoupling sim) : HiddenGuessBound := by
  intro α q main hq
  obtain ⟨hcount, hcouple⟩ := h main
  refine (prEvent_le_of_relTriple hcouple fun r y hr hguess => (hr.1.1 hguess)).trans ?_
  have hexp := prEvent_guessExperiment_le (sim main) q (hcount q hq)
  have hcard : (Fintype.card (BitVec 128) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  rw [hcard] at hexp
  refine le_of_eq_of_le ?_ hexp
  simp only [finished, bind_pure_comp]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  congr 1
  rw [prEvent_map]

/-! ## The eager experiment of EthLib -/

open XmssSecurity.FirstLaneOracleSimulation in
/-- **The coupling of the eager game with the eager experiment of EthLib.**

The experiment draws the whole table of seeds first. The simulator makes at most one guess for
each own hash call. A hidden guess gives a hit of the experiment. -/
def SeedGuessCouplingEager
    (sim : {α : Type} → (PublicKeyA → OracleComp ASpec α) → OracleComp (World SI) (View α)) :
    Prop :=
  ∀ {α : Type} (main : PublicKeyA → OracleComp ASpec α),
    (∀ q, (∀ pk, IsQueryBoundP (main pk)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
      IsQueryBoundP (sim main) IsHazardQuery q) ∧
    RelTriple (tracedRun main) (eagerExperiment (sim main)) (fun r y =>
      HiddenGuess r.1 r.2.1 r.2.2.2 → CombinedHit y.1 y.2.2)

open XmssSecurity.FirstLaneOracleSimulation in
/-- **The eager coupling gives the hidden-guess bound.** -/
theorem hiddenGuessBound_of_seedGuessCouplingEager
    (sim : {α : Type} → (PublicKeyA → OracleComp ASpec α) → OracleComp (World SI) (View α))
    (h : SeedGuessCouplingEager sim) : HiddenGuessBound := by
  intro α q main hq
  obtain ⟨hcount, hcouple⟩ := h main
  refine (prEvent_le_of_relTriple hcouple fun r y hr hguess => hr hguess).trans ?_
  have hhit := combinedHit_probability_eq_structuralExperiment q (sim main) (hcount q hq)
  have hbound := structuralExperiment_empty_true_probability_le q (sim main)
  have hconst : (q : ℝ≥0∞) / ((2 ^ XmssSecurity.digestBits : ℕ) : ℝ≥0∞) =
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow]
    rfl
  exact hhit.le.trans (hbound.trans_eq hconst)

end LeanXmssStaged
