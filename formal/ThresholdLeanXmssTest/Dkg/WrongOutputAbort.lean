module

public import ThresholdLeanXmssDkg.Proofs.Ceremony
public import ThresholdLeanXmssTest.Dkg.SeedStop
public import EthLib.Cryptography.Proofs.RandomOracleWithCoins

/-!
# Control of correctness: a wrong output and then a forced abort

A bad tree program gives two honest operators two different outputs, and the coalition votes
`abort` in each vote.
The vote discards the outputs, and the flag of `dkgTreeGame` still holds with probability 1,
because the test before the vote sees them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- A bad tree program.
Operator `i₀` outputs `o₁` and each other operator outputs `o₂`, at once. -/
def wrongProgram (i₀ : C.Party) (o₁ o₂ : TreeOutput) : C.Party → OperatorState C → Tree → PartyM hs
    C E RealSpec TreeOutput :=
  fun i _ _ => pure (if i = i₀ then o₁ else o₂)

/-- The adversary on the network that sends the abort frame from each corrupt operator to all
operators in each round, so each vote fails. -/
abbrev abortNet (D : C.Coalition) : NetAdversary hs C E where
  State := Unit
  start := pure ()
  round _ _ := pure ((), fun c _ => if c ∈ D.1 then some .abort else none)

/-- The adversary with `abortNet` and a forger that makes no call. -/
abbrev abortAdversary (D : C.Coalition) : Adversary hs C E := ⟨abortNet D, fun _ => pure
    idleForgery⟩

/-- Each vote against `abortNet` fails when the coalition has an operator. -/
theorem voteRound_abort (D : C.Coalition) {c : C.Party} (hc : c ∈ D.1) (state : Unit)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    ∀ x ∈ support (voteRound publicRoles D (abortNet (E := E) D) state vote), x.2 = false := by
  intro x hx
  unfold voteRound at hx
  obtain ⟨honest, -, hx⟩ := support_bind_exists hx
  simp only [publicRoles, abortNet, pure_bind] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  simp only [decision, decide_eq_false_iff_not]
  rintro ⟨v, hv, hall⟩
  have := hall c
  simp only [broadcast, hc, ite_true, Option.some.injEq] at this
  exact hv this.symm

/-- A vote that fails discards the outputs of the run. -/
theorem afterRun_discard {σ : Type} (D : C.Coalition) (s : RealState C σ) (state : σ)
    (outputs : C.Party → Option TreeOutput) (bad : Bool) (tree : Tree) :
    (afterRun D s state outputs bad false tree).operators = fun i =>
        (s.operators i).keep none tree := by
  simp [afterRun, committed]

/-- The phase of the bad program gives each honest operator its output at once. -/
theorem executePhase_wrongProgram (D : C.Coalition) (A : NetAdversary hs C E) (fuel : ℕ)
    (state : A.State)
    (i₀ : C.Party) (o₁ o₂ : TreeOutput) (operators : C.Party → OperatorState C) (tree : Tree) :
    ∀ x ∈ support (executePhase publicRoles D A (fuel + 1) state fun i =>
      wrongProgram (hs := hs) (E := E) i₀ o₁ o₂ i (operators i) tree),
      ∀ i, i ∉ D.1 → x.2 i = some (if i = i₀ then o₁ else o₂) := by
  intro x hx
  unfold executePhase at hx
  obtain ⟨steps, hsteps, hx⟩ := support_bind_exists hx
  have hstep := mem_support_sequenceFin _ steps hsteps
  have hhonest : ∀ i, i ∉ D.1 → steps i = .done (some (if i = i₀ then o₁ else o₂)) := fun i hi => by
    have := hstep i
    simp only [publicRoles, hi, ite_false, wrongProgram] at this
    exact _root_.eq_of_mem_support_pure this
  have hall : ∀ i, i ∉ D.1 → (steps i).isDone := fun i hi => by
    rw [hhonest i hi]
    trivial
  rw [executeRounds, ite_eq_left_of_eq_true _ _ (eq_true hall)] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  intro i hi
  simp [hhonest i hi, Step.output]

variable (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ) (i₀ j : C.Party) (o₁ o₂ : TreeOutput)

/-- A run of the bad program sets the flag, from each state: the test before the vote sees two
different honest outputs. -/
theorem treeRun_wrongProgram_flag (hi₀ : i₀ ∉ D.1) (hj : j ∉ D.1) (hji : j ≠ i₀) (hne : o₁ ≠ o₂)
    (tree : Tree) (s : RealState C Unit) :
    ∀ x ∈ support ((treeRun publicRoles hash circuits settings D (wrongProgram i₀ o₁ o₂) (abortNet
        (E := E) D)
      (wrongOutput hash.toHash D) tree).run s), x.2.flag = true := by
  intro x hx
  simp only [treeRun, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc] at hx
  obtain ⟨⟨st, outputs⟩, hphase, hx⟩ := support_bind_exists hx
  obtain ⟨bad, hbad, hx⟩ := support_bind_exists hx
  obtain ⟨⟨st', ok⟩, -, hx⟩ := support_bind_exists hx
  simp only [StateT.run_set] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  have hfuel : treeFuel circuits settings = (treeFuel circuits settings - 1) + 1 := by
    unfold treeFuel setupRounds; omega
  rw [hfuel] at hphase
  have hout := executePhase_wrongProgram D (abortNet D) _ _ i₀ o₁ o₂ s.operators tree _ hphase
  have hoi := hout i₀ hi₀
  have hoj := hout j hj
  simp only [ite_true, hji, ite_false] at hoi hoj
  have htrue : bad = true := wrongOutput_of_two_outputs hash.toHash D _ tree outputs i₀ j hi₀ hj
    (by simp [hoi]) (by simp [hoj]) (by rw [hoi, hoj]; simpa using hne) bad hbad
  simp [afterRun, htrue]

/-- Runs of the bad program keep the flag, and the first allowed run sets it. -/
theorem treeRuns_wrongProgram_flag (hi₀ : i₀ ∉ D.1) (hj : j ∉ D.1) (hji : j ≠ i₀) (hne : o₁ ≠ o₂)
    (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C Unit), (s.flag = true ∨ (count ≠ 0 ∧ mayRun runLimit D s tree)) →
      ∀ x ∈ support ((treeRuns publicRoles hash circuits settings D runLimit (wrongProgram i₀ o₁ o₂)
        (abortNet (E := E) D) (wrongOutput hash.toHash D) tree count).run s), x.2.flag = true
  | 0, s, h, x, hx => by
    simp only [treeRuns, StateT.run_pure] at hx
    rw [_root_.eq_of_mem_support_pure hx]
    simpa using h
  | count + 1, s, h, x, hx => by
    simp only [treeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hx
    by_cases hmay : mayRun runLimit D s tree
    · simp only [hmay, ite_true, StateT.run_bind] at hx
      obtain ⟨y, hy, hx⟩ := support_bind_exists hx
      exact treeRuns_wrongProgram_flag hi₀ hj hji hne tree count y.2
        (Or.inl (treeRun_wrongProgram_flag hash circuits settings D i₀ j o₁ o₂ hi₀ hj hji hne tree
            s y hy)) x hx
    · simp only [hmay, ite_false, StateT.run_pure] at hx
      rw [_root_.eq_of_mem_support_pure hx]
      rcases h with h | h
      · exact h
      · exact absurd h.2 hmay

/-- The signing phase with a forger that makes no call changes no state. -/
theorem signingPhase_abort (program : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec
    TreeOutput)
    (monitor : TreeMonitor hs C) (s : RealState C Unit) :
    ∀ x ∈ support ((signingPhase publicRoles hash circuits settings D runLimit program
        (abortAdversary (E := E) D)
      monitor).run s), x.2 = s := by
  intro x hx
  simp only [signingPhase, StateT.run_bind, StateT.run_get, pure_bind] at hx
  split at hx
  · simp only [StateT.run_pure] at hx
    rw [_root_.eq_of_mem_support_pure hx]
  · simp only [simulateQ_pure, StateT.run_bind, pure_bind, StateT.run_get, StateT.run_lift,
      publicRoles] at hx
    obtain ⟨b, -, hx⟩ := support_bind_exists hx
    rw [_root_.eq_of_mem_support_pure hx]

/-- A wrong output sets the flag of the game on each path, also when each vote fails
(`voteRound_abort`) and discards it (`afterRun_discard`). -/
theorem gameRun_wrongProgram_flag (hi₀ : i₀ ∉ D.1) (hj : j ∉ D.1) (hji : j ≠ i₀) (hne : o₁ ≠ o₂)
    (hrun : 0 < runLimit) :
    ∀ r ∈ support (gameRun publicRoles hash circuits settings D runLimit (wrongProgram i₀ o₁ o₂)
      (abortAdversary (E := E) D) (wrongOutput hash.toHash D)), r.2.2.flag = true := by
  intro r hr
  unfold gameRun at hr
  obtain ⟨st₀, -, hr⟩ := support_bind_exists hr
  obtain ⟨⟨st₁, keys⟩, -, hr⟩ := support_bind_exists hr
  obtain ⟨⟨st₂, ok⟩, -, hr⟩ := support_bind_exists hr
  obtain ⟨⟨win, s⟩, h₃, hr⟩ := support_bind_exists hr
  rw [_root_.eq_of_mem_support_pure hr]
  simp only [StateT.run_bind] at h₃
  obtain ⟨y, hy, h₃⟩ := support_bind_exists h₃
  have hs := signingPhase_abort hash circuits settings D runLimit _ _ y.2 _ h₃
  simp only at hs ⊢
  rw [hs]
  refine treeRuns_wrongProgram_flag hash circuits settings D runLimit i₀ j o₁ o₂ hi₀ hj hji hne
      .top runLimit
    _ (Or.inr ⟨by omega, ?_⟩) y hy
  exact ⟨by simp [seedState]; exact hrun, i₀, hi₀, by simp [seedState]⟩

/-- The control in the actual experiment.
The flag of the game with the bad program and the forced abort holds with probability 1, with
the hash oracles lazy from each table. -/
theorem prob_flag_wrongProgram [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (cache : hs.QueryCache)
    (hi₀ : i₀ ∉ D.1) (hj : j ∉ D.1) (hji : j ≠ i₀) (hne : o₁ ≠ o₂)
    (hrun : 0 < runLimit) :
    Pr{let b ← runIn (lazyFrom cache) ((·.2.2.flag) <$> gameRun publicRoles hash circuits settings D
      runLimit (wrongProgram i₀ o₁ o₂) (abortAdversary (E := E) D)
      (wrongOutput hash.toHash D))}[b = true] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb => ?_
  simp only [runIn, lazyFrom, pure_bind, StateT.run'_eq, support_map, Set.mem_image] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have hmem := EthLib.Cryptography.fst_mem_support_of_mem_support_run_romImpl hz
  simp only [support_map, Set.mem_image] at hmem
  obtain ⟨r, hr, hrz⟩ := hmem
  rw [← hrz]
  exact gameRun_wrongProgram_flag hash circuits settings D runLimit i₀ j o₁ o₂ hi₀ hj hji hne hrun
      r hr

end ThresholdLeanXmss.Dkg
