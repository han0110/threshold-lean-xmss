module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneFull
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Reordering

/-!
# Proofs: the coarse target of the staged scheme from the bounds of its lanes

A win of the eager game is a winning opening, a guess of a seed, or a signature win with no guess.
The lane of the seeds charges the first two once. The two lanes of the signatures charge the third.
The sum `(4q + 636) / 2^128` is within the coarse target, and the lazy and the eager games agree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal

/-! ## The traced game is the eager game -/

/-- The signer of the eager game, as `SufCma.gameAfterKeys` has it. -/
abbrev eagerSignerImpl :=
  QueryImpl.ofLift (unifSpec + XmssSecurity.HashSpec)
      (StateT StateE (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA))
        (OracleComp (unifSpec + XmssSecurity.HashSpec)))) + SufCma.signingOracle schemeEager

/-- **Without its hash calls, the trace of the adversary is the log of its requests.** -/
theorem tracedImpl_erase {α : Type}
    (oa : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (st : StateE) :
    (fun z => (z.1, Event.requests z.2)) <$> ((simulateQ tracedImpl oa).run st).run =
      ((simulateQ eagerSignerImpl oa).run st).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [Event.requests]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        map_bind]
      have hlift : ∀ t : (unifSpec + XmssSecurity.HashSpec).Domain,
          ((eagerSignerImpl (.inl t)).run st).run =
            (fun a => ((a, st), ([] : QueryLog (SufCma.SigningSpec RequestA AnswerA)))) <$>
              (liftM (OracleSpec.query t) : OracleComp (unifSpec + XmssSecurity.HashSpec) _) := by
        intro t
        change ((StateT.lift (monadLift (liftM (OracleSpec.query t) :
          OracleComp (unifSpec + XmssSecurity.HashSpec) _)) : StateT StateE (WriterT _
            (OracleComp (unifSpec + XmssSecurity.HashSpec))) _).run st).run = _
        simp
      have hid : ∀ {γ : Type} (x : OracleComp (unifSpec + XmssSecurity.HashSpec)
          (γ × QueryLog (SufCma.SigningSpec RequestA AnswerA))),
          (Prod.map id fun l => l) <$> x = x :=
        fun x => by rw [show (Prod.map id fun l => l) = id from rfl, id_map]
      rcases t with (n | input) | q
      · rw [hlift]
        simp [tracedImpl, ih, hid]
      · rw [hlift]
        simp [tracedImpl, ih, hid, Event.requests]
      · simp only [tracedImpl, eagerSignerImpl, QueryImpl.add_apply_inr, SufCma.signingOracle,
          StateT.run_mk, WriterT.run_mk, bind_map_left]
        refine bind_congr fun a => ?_
        rw [← ih]
        simp [Functor.map_map, Event.requests]

/-- The eager game is the win bit of the traced game. -/
theorem game_eq_map_lane
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.game schemeEager adversary = (fun run => run.2.2.2.2) <$> (do
      let (publicKey, st) ← keyGenE
      let ((forgery, _), trace) ← ((simulateQ tracedImpl (adversary.main publicKey)).run st).run
      let won ← SufCma.checkForgery schemeEager publicKey (forgery, Event.requests trace)
      pure (st.key, publicKey, trace, forgery, won) :
        OracleComp (unifSpec + XmssSecurity.HashSpec)
          (IdealKey × PublicKeyA × List Event × SufCma.Forgery Message AnswerA × Bool)) := by
  simp only [SufCma.game, SufCma.gameAfterKeys, map_bind, map_pure, bind_pure]
  refine bind_congr fun keys => ?_
  rw [← tracedImpl_erase, bind_map_left]

/-- **The win of the traced game has the probability of a win of the eager game.** -/
theorem advantage_eq_laneRun
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    SufCma.advantage schemeEager (SufCma.randomOracleModel XmssSecurity.HashSpec) adversary =
      Pr{let run ← laneRun adversary}[run.2.2.2.2 = true] := by
  unfold SufCma.advantage laneRun
  rw [game_eq_map_lane]
  simp [SufCma.runIn]

/-! ## The win events -/

/-- A signature win of the traced game with no guess of a seed. -/
def NoGuessSignatureWin
    (run : IdealKey × PublicKeyA × List Event × SufCma.Forgery Message AnswerA × Bool) : Prop :=
  run.2.2.2.2 = true ∧ (∃ s, run.2.2.2.1.signature = .signature s) ∧
    ¬ SeedGuess run.1 run.2.1 run.2.2.1

/-- **`verifyA` rejects each `tree` and each `found`**, so the check of such a forgery fails. -/
theorem checkForgery_eq_false (publicKey : PublicKeyA)
    (y : SufCma.Forgery Message AnswerA × QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (h : (∀ s, y.1.signature ≠ .signature s) ∧ ∀ e seed, y.1.signature ≠ .opening e seed) :
    SufCma.checkForgery schemeEager publicKey y = pure false := by
  obtain ⟨⟨message, signature⟩, log⟩ := y
  cases signature with
  | signature s => exact absurd rfl (h.1 s)
  | opening e seed => exact absurd rfl (h.2 e seed)
  | tree data => simp [SufCma.checkForgery, schemeEager, schemeA, verifyA]
  | found randomizer codeword => simp [SufCma.checkForgery, schemeEager, schemeA, verifyA]

/-- **A win of the traced game is in the event of the lane of the seeds, or is a signature win
with no guess.** -/
theorem win_le_seedLane_add
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    Pr{let run ← laneRun adversary}[run.2.2.2.2 = true] ≤
      Pr{let run ← laneRun adversary}[SeedLaneEvent run] +
        Pr{let run ← laneRun adversary}[NoGuessSignatureWin run] := by
  refine (prEvent_mono_of_support _ _ _ fun run hrun hwon => ?_).trans (prEvent_or_le _ _ _)
  by_cases hguess : SeedGuess run.1 run.2.1 run.2.2.1
  · exact Or.inl (Or.inl hguess)
  by_cases hopen : ∃ e seed, run.2.2.2.1.signature = .opening e seed
  · exact Or.inl (Or.inr ⟨hwon, hopen⟩)
  by_cases hsig : ∃ s, run.2.2.2.1.signature = .signature s
  · exact Or.inr ⟨hwon, hsig, hguess⟩
  exfalso
  push Not at hopen hsig
  unfold laneRun SufCma.runIn at hrun
  simp only [SufCma.randomOracleModel, pure_bind] at hrun
  have hbody := support_simulateQ_run'_subset _ _ _ hrun
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbody
  obtain ⟨keys, -, z, -, won, hwon', rfl⟩ := hbody
  rw [checkForgery_eq_false _ _ ⟨hsig, hopen⟩, support_pure, Set.mem_singleton_iff] at hwon'
  subst hwon'
  exact Bool.false_ne_true hwon

/-! ## The arithmetic of the coarse target -/

/-- `2^-126` is four times `2^-128`. -/
theorem inv_two_pow_126 : (2 : ℝ≥0∞)⁻¹ ^ 126 = 4 * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  have h4 : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = 1 := by
    rw [← ENNReal.inv_pow]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [show (128 : ℕ) = 126 + 2 from rfl, pow_add, ← mul_assoc, mul_comm 4, mul_assoc, h4, mul_one]

/-- **The sum of the three lanes is within the coarse target**: `(4q + 636) / 2^128` is at most
`(q + slackTarget) / 2^126`. -/
theorem lanes_le_coarse (q : ℕ) :
    ((2 * q + seedLaneConstant : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        (((q + 172 + 290 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          ((q + 172 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128) ≤
      ((q : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 126 := by
  rw [← add_mul, ← add_mul, inv_two_pow_126, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hnat : 2 * q + seedLaneConstant + (q + 172 + 290 + (q + 172)) ≤ 4 * (q + slackTarget) := by
    unfold seedLaneConstant slackTarget
    omega
  have hcast := (Nat.cast_le (α := ℝ≥0∞)).mpr hnat
  push_cast at hcast ⊢
  calc _ ≤ 4 * ((q : ℝ≥0∞) + (slackTarget : ℕ)) := hcast
    _ = _ := by rw [mul_comm]

/-- With `2^127` own hash calls or more, the coarse target allows every probability. -/
theorem one_le_coarse {q : ℕ} (hq : 2 ^ 127 ≤ q) :
    1 ≤ ((q : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 126 := by
  have h2 : (2 : ℝ≥0∞) ^ 126 * (2 : ℝ≥0∞)⁻¹ ^ 126 = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc (1 : ℝ≥0∞) ≤ 2 * ((2 : ℝ≥0∞) ^ 126 * (2 : ℝ≥0∞)⁻¹ ^ 126) := by rw [h2]; norm_num
    _ = ((2 ^ 127 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 := by push_cast; ring
    _ ≤ ((q : ℝ≥0∞) + slackTarget) * (2 : ℝ≥0∞)⁻¹ ^ 126 := by
        refine mul_le_mul_left ?_ _
        exact (Nat.cast_le.mpr hq).trans le_self_add

/-! ## The named hypotheses -/

section Lanes

variable {γ : Type}
  (lanes : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA → ProbComp γ)

/-- **The alignment of the games.** `lanes` is the law of the two lanes.
One of the lanes holds there with at least the probability of a signature win with no guess. -/
def SignatureLanesAligned (first second : γ → Prop) : Prop :=
  ∀ adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA,
    Pr{let run ← laneRun adversary}[NoGuessSignatureWin run] ≤
      Pr{let z ← lanes adversary}[first z ∨ second z]

/-- **The staged first lane costs `(q + 172 + 290) / 2^128`.** The constants are the `172` calls of
the verification and the `290` probes of one forgery, as in
`cappedExactFirstLane_probability_le_of_adversaryBound`. -/
def FirstLaneBound (first : γ → Prop) : Prop :=
  ∀ q (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA),
    (∀ publicKey, IsQueryBoundP (adversary.main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
    (∀ publicKey, IsQueryBoundP (adversary.main publicKey)
      (SufCma.IsAdversaryRequest XmssSecurity.HashSpec RequestA AnswerA) maxRequestsA) →
      Pr{let z ← lanes adversary}[first z] ≤ ((q + 172 + 290 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

/-- **The staged second lane costs `(q + 172) / 2^128`**, below `2^127` own hash calls, as in
`hasSecondLaneBound_of_adversaryBound`. -/
def SecondLaneBound (second : γ → Prop) : Prop :=
  ∀ q (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA),
    (∀ publicKey, IsQueryBoundP (adversary.main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
    (∀ publicKey, IsQueryBoundP (adversary.main publicKey)
      (SufCma.IsAdversaryRequest XmssSecurity.HashSpec RequestA AnswerA) maxRequestsA) →
    q < 2 ^ 127 →
      Pr{let z ← lanes adversary}[second z] ≤ ((q + 172 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

/-- `SeedTransport` gives the alignment, from a bound of the signature wins of the full programmed
run by the two lanes. -/
theorem signatureLanesAligned_of_seedTransport {first second : γ → Prop}
    (htransport : SeedTransport)
    (hlanes : ∀ adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA
        AnswerA,
      Pr{let b ← fullProgrammedRun adversary.main checkWithForgery}[b.2 = true ∧
          ∃ s, b.1.signature = .signature s] ≤
        Pr{let z ← lanes adversary}[first z ∨ second z]) :
    SignatureLanesAligned lanes first second :=
  fun adversary => (htransport adversary).trans (hlanes adversary)

/-- **The coarse target of the staged scheme from the bounds of its lanes.**

A win is a winning opening, a guess of a seed, or a signature win with no guess. `verifyA` rejects a
`tree` and a `found`. The lane of the seeds is added once. The sum `(4q + 636) / 2^128` is within
`(q + slackTarget) / 2^126`, and `lazyEagerGamesAgree` moves the bound to `schemeA`. -/
theorem targetCoarse_of_lanes {first second : γ → Prop}
    (haligned : SignatureLanesAligned lanes first second) (hfirst : FirstLaneBound lanes first)
    (hsecond : SecondLaneBound lanes second) (hseed : SeedLaneBound) : TargetCoarse := by
  unfold TargetCoarse
  rw [← stronglyUnforgeable_eager_iff lazyEagerGamesAgree]
  intro q adversary hhash hrequests
  rw [advantage_eq_laneRun]
  by_cases hq : q < 2 ^ 127
  · calc _ ≤ _ := win_le_seedLane_add adversary
      _ ≤ ((2 * q + seedLaneConstant : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          (Pr{let z ← lanes adversary}[first z] + Pr{let z ← lanes adversary}[second z]) :=
        add_le_add (hseed q adversary hhash hrequests)
          ((haligned adversary).trans (prEvent_or_le _ _ _))
      _ ≤ _ := add_le_add le_rfl (add_le_add (hfirst q adversary hhash hrequests)
          (hsecond q adversary hhash hrequests hq))
      _ ≤ _ := lanes_le_coarse q
  · exact (prEvent_le_one _).trans (one_le_coarse (not_lt.mp hq))

end Lanes

end LeanXmssStaged
