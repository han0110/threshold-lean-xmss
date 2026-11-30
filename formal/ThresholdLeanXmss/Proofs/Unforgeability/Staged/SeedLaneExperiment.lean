module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound

/-!
# Proofs: the independent experiment of the hidden seeds

Each index has a hidden seed, drawn at its first reveal. A guess before the reveal of its index
counts. The experiment fires when a counted guess names the seed. With at most `q` guesses, it
fires with probability at most `q / |S|`, with no factor of the indices or of the reveals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal

variable {ι S : Type} [DecidableEq ι] [DecidableEq S] [SampleableType S] [Fintype S]

/-- The oracles of the experiment are coins, guesses of a seed at an index, and reveals. -/
abbrev GuessSpec (ι S : Type) := unifSpec + ((ι × S) →ₒ Unit) + (ι →ₒ S)

/-- A query of the experiment that is a guess. -/
def IsGuess : (GuessSpec ι S).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

instance : DecidablePred (IsGuess (ι := ι) (S := S)) := fun t => by
  rcases t with (n | g) | i <;> simp only [IsGuess] <;> infer_instance

/-- The state of the experiment holds the drawn seeds, the counted guesses and the flag. -/
structure GuessState (ι S : Type) where
  seeds : ι → Option S
  guesses : List (ι × S)
  fired : Bool

/-- The state after the draw of seed `v` at index `i`. It fires on a counted guess of `v`. -/
def GuessState.draw (st : GuessState ι S) (i : ι) (v : S) : GuessState ι S where
  seeds := Function.update st.seeds i (some v)
  guesses := st.guesses
  fired := st.fired || decide ((i, v) ∈ st.guesses)

/-- The reveal of index `i`. A first reveal draws its seed. -/
def reveal (i : ι) : StateT (GuessState ι S) ProbComp S := StateT.mk fun st =>
  match st.seeds i with
  | some v => pure (v, st)
  | none => (fun v => (v, st.draw i v)) <$> ($ᵗ S)

/-- The experiment. A guess counts when its index is not yet revealed. -/
def guessImpl : QueryImpl (GuessSpec ι S) (StateT (GuessState ι S) ProbComp)
  | .inl (.inl n) => StateT.lift (unifSpec.query n)
  | .inl (.inr g) => modify fun st =>
      if (st.seeds g.1).isNone then { st with guesses := g :: st.guesses } else st
  | .inr i => reveal i

/-- The reveals at the end, of the index of each guess of a list. -/
def revealAll : List (ι × S) → StateT (GuessState ι S) ProbComp Unit
  | [] => pure ()
  | g :: rest => reveal g.1 >>= fun _ => revealAll rest

/-- The counted guesses whose index is not yet revealed. -/
def openGuesses (st : GuessState ι S) : ℕ :=
  st.guesses.countP fun g => (st.seeds g.1).isNone

/-- The counted guesses at index `i`, if `i` is not yet revealed. -/
def openGuessesAt (st : GuessState ι S) (i : ι) : ℕ :=
  st.guesses.countP fun g => g.1 = i && (st.seeds g.1).isNone

/-! ## One reveal -/

omit [DecidableEq S] [SampleableType S] [Fintype S] in
theorem openGuessesAt_le (st : GuessState ι S) (i : ι) : openGuessesAt st i ≤ openGuesses st :=
  List.countP_mono_left fun g _ h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

/-- A reveal fires with probability at most the counted guesses at its index over `|S|`. -/
theorem prEvent_reveal_fired_le (st : GuessState ι S) (hst : st.fired = false) (i : ι) :
    Pr{let z ← (reveal i).run st}[z.2.fired = true] ≤
      (openGuessesAt st i : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  simp only [reveal, StateT.run_mk]
  split
  · simp [hst]
  · rename_i hnone
    rw [prEvent_map (m := ProbComp)]
    simp only [GuessState.draw, hst, Bool.false_or, decide_eq_true_eq]
    rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
    gcongr
    calc (Finset.univ.filter fun x => (i, x) ∈ st.guesses).card
        ≤ ((st.guesses.filter fun g => g.1 = i && (st.seeds g.1).isNone).map
            Prod.snd).toFinset.card :=
          Finset.card_le_card fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨(i, x), ⟨hx, rfl, by simp [hnone]⟩, rfl⟩
      _ ≤ ((st.guesses.filter fun g => g.1 = i && (st.seeds g.1).isNone).map Prod.snd).length :=
          List.toFinset_card_le _
      _ = openGuessesAt st i := by simp [openGuessesAt, List.countP_eq_length_filter]

omit [DecidableEq S] [SampleableType S] [Fintype S] in
/-- The open guesses split into those at index `i` and the others. -/
theorem openGuesses_split (st : GuessState ι S) (i : ι) :
    (st.guesses.countP fun g => !(g.1 = i : Bool) && (st.seeds g.1).isNone) + openGuessesAt st i =
      openGuesses st := by
  unfold openGuessesAt openGuesses
  induction st.guesses with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.countP_cons]
      by_cases hg : g.1 = i <;> cases h : (st.seeds g.1).isNone <;> simp [hg] <;> omega

omit [Fintype S] in
/-- After a reveal, the open guesses lose the counted guesses at its index, and a fired flag
stays. -/
theorem openGuesses_reveal (st : GuessState ι S) (i : ι) (z : S × GuessState ι S)
    (hz : z ∈ support ((reveal i).run st)) :
    openGuesses z.2 + openGuessesAt st i = openGuesses st ∧
      (st.fired = true → z.2.fired = true) := by
  simp only [reveal, StateT.run_mk] at hz
  split at hz
  · rename_i v hsome
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨?_, id⟩
    have hzero : openGuessesAt st i = 0 := List.countP_eq_zero.2 fun g _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp [hsome] at h
    simp [hzero]
  · rename_i hnone
    rw [support_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    refine ⟨?_, fun h => by simp [GuessState.draw, h]⟩
    rw [← openGuesses_split st i]
    congr 1
    unfold openGuesses
    refine List.countP_congr fun g _ => ?_
    by_cases hg : g.1 = i
    · simp [GuessState.draw, hg]
    · simp [GuessState.draw, hg]

/-! ## The reveals at the end -/

/-- **The reveals at the end fire with probability at most the open guesses over `|S|`.** -/
theorem prEvent_revealAll_fired_le (guesses : List (ι × S)) (st : GuessState ι S)
    (hst : st.fired = false) :
    Pr{let z ← (revealAll guesses).run st}[z.2.fired = true] ≤
      (openGuesses st : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  induction guesses generalizing st with
  | nil => simp [revealAll, hst]
  | cons g rest ih =>
      simp only [revealAll, StateT.run_bind]
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => z.2.fired = true) _
        (ε := ((openGuesses st - openGuessesAt st g.1 : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹)
        fun z hz hfired => ?_).trans ?_
      · obtain ⟨hcount, -⟩ := openGuesses_reveal st g.1 z hz
        refine (ih z.2 (by simpa using hfired)).trans_eq ?_
        congr 2
        omega
      · refine (add_le_add (prEvent_reveal_fired_le st hst g.1) le_rfl).trans_eq ?_
        rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (openGuessesAt_le st g.1)]

/-! ## The experiment -/

/-- **The experiment fires with probability at most `n` and the open guesses over `|S|`.**

The run starts from a state that has not fired, with at most `n` guesses. -/
theorem prEvent_guessImpl_fired_le {α : Type} (oa : OracleComp (GuessSpec ι S) α) (n : ℕ)
    (hn : IsQueryBoundP oa IsGuess n) (st : GuessState ι S) (hst : st.fired = false) :
    Pr{let w ← (simulateQ guessImpl oa).run st >>= fun z => (revealAll z.2.guesses).run z.2}[
      w.2.fired = true] ≤
      ((n + openGuesses st : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  induction oa using OracleComp.inductionOn generalizing n st with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact (prEvent_revealAll_fired_le _ st hst).trans (by gcongr; omega)
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at hn
      obtain ⟨hpos, hk⟩ := hn
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      rcases t with (m | g) | i
      · refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun z hz => ?_
        simp [guessImpl] at hz
        obtain ⟨u, rfl⟩ := hz
        exact ih u n (by simpa [IsGuess] using hk u) st hst
      · have hn : 0 < n := by simpa [IsGuess] using hpos
        refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun z hz => ?_
        simp [guessImpl] at hz
        subst hz
        have hk' := fun u => by simpa [IsGuess] using hk u
        split
        · rename_i hnone
          refine (ih () (n - 1) (hk' ()) _ (by simpa using hst)).trans ?_
          have hcount : openGuesses (⟨st.seeds, g :: st.guesses, st.fired⟩ : GuessState ι S) =
              openGuesses st + 1 := by
            simp [openGuesses, hnone]
          refine mul_le_mul_left (Nat.cast_le.2 ?_) _
          change n - 1 + openGuesses (⟨st.seeds, g :: st.guesses, st.fired⟩ : GuessState ι S) ≤ _
          omega
        · refine (ih () (n - 1) (hk' ()) _ (by simpa using hst)).trans ?_
          exact mul_le_mul_left (Nat.cast_le.2 (by change n - 1 + openGuesses st ≤ _; omega)) _
      · have hk' : ∀ u, IsQueryBoundP (k u) IsGuess n := fun u => by simpa [IsGuess] using hk u
        refine (prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _
          (fun z => z.2.fired = true) _
          (ε := ((n + (openGuesses st - openGuessesAt st i) : ℕ) : ℝ≥0∞) *
            (Fintype.card S : ℝ≥0∞)⁻¹)
          fun z hz hfired => ?_).trans ?_
        · obtain ⟨hcount, -⟩ := openGuesses_reveal st i z hz
          refine (ih z.1 n (hk' z.1) z.2 (by simpa using hfired)).trans_eq ?_
          congr 2
          omega
        · refine (add_le_add (prEvent_reveal_fired_le st hst i) le_rfl).trans_eq ?_
          rw [← add_mul, ← Nat.cast_add]
          have := openGuessesAt_le st i
          congr 2
          omega

/-- **With at most `q` guesses, the experiment fires with probability at most `q / |S|`.** -/
theorem prEvent_guessExperiment_le {α : Type} (oa : OracleComp (GuessSpec ι S) α) (q : ℕ)
    (hq : IsQueryBoundP oa IsGuess q) :
    Pr{let w ← (simulateQ guessImpl oa).run ⟨fun _ => none, [], false⟩ >>= fun z =>
        (revealAll z.2.guesses).run z.2}[w.2.fired = true] ≤
      (q : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  simpa [openGuesses] using prEvent_guessImpl_fired_le oa q hq ⟨fun _ => none, [], false⟩ rfl

end LeanXmssStaged
