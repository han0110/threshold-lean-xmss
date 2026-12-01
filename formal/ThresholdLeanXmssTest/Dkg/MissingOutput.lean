module

public import ThresholdLeanXmssTest.Dkg.SeedStop
public import EthLib.Cryptography.Proofs.RandomOracleWithCoins

/-!
# Control of completeness: a tree program that always aborts

The honest run keeps every premise of the claim, and the tree programs abort at once.
No operator then holds a top tree, so some operator lacks an output with probability 1.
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
Each operator aborts at once. -/
def failProgram : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput := fun _ _ _
    => failure

/-- No operator holds a top tree, and the game records no opened top tree. -/
def NoTop {σ : Type} (s : RealState C σ) : Prop := ∀ i, (s.operators i).top = none ∧ s.topOutput i
    = none

/-- The phase of the bad program gives no output to any operator. -/
theorem executePhase_failProgram (D : C.Coalition) (A : NetAdversary hs C E) (fuel : ℕ)
    (state : A.State)
    (operators : C.Party → OperatorState C) (tree : Tree) :
    ∀ x ∈ support (executePhase publicRoles D A (fuel + 1) state fun i =>
      failProgram (hs := hs) (E := E) i (operators i) tree), ∀ i, x.2 i = none := by
  intro x hx
  unfold executePhase at hx
  obtain ⟨steps, hsteps, hx⟩ := support_bind_exists hx
  have hstep := mem_support_sequenceFin _ steps hsteps
  have hdone : ∀ i, steps i = .done none := fun i => by
    have := hstep i
    by_cases hi : i ∈ D.1
    · simp only [hi, ite_true] at this
      exact _root_.eq_of_mem_support_pure this
    · simp only [publicRoles, hi, ite_false, failProgram] at this
      exact _root_.eq_of_mem_support_pure this
  have hall : ∀ i, i ∉ D.1 → (steps i).isDone := fun i _ => by
    rw [hdone i]
    trivial
  rw [executeRounds, ite_eq_left_of_eq_true _ _ (eq_true hall)] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  intro i
  simp [hdone i, Step.output]

variable (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)

/-- A run of the bad program keeps `NoTop`. -/
theorem treeRun_failProgram (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree)
    (s : RealState C A.State) (h : NoTop s) :
    ∀ x ∈ support ((treeRun publicRoles hash circuits settings D failProgram A monitor tree).run
        s), NoTop x.2 := by
  intro x hx
  simp only [treeRun, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc] at hx
  obtain ⟨⟨st, outputs⟩, hphase, hx⟩ := support_bind_exists hx
  obtain ⟨bad, -, hx⟩ := support_bind_exists hx
  obtain ⟨⟨st', ok⟩, -, hx⟩ := support_bind_exists hx
  simp only [StateT.run_set] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  have hfuel : treeFuel circuits settings = (treeFuel circuits settings - 1) + 1 := by
    unfold treeFuel setupRounds; omega
  rw [hfuel] at hphase
  have hout := executePhase_failProgram D A _ _ s.operators tree _ hphase
  simp only at hout
  intro i
  cases tree <;> simp [afterRun, OperatorState.keep, recordTop, committed, hout i, h i]

/-- Runs of the bad program keep `NoTop`. -/
theorem treeRuns_failProgram (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C A.State), NoTop s →
      ∀ x ∈ support ((treeRuns publicRoles hash circuits settings D runLimit failProgram A monitor
          tree count).run s),
        NoTop x.2
  | 0, s, h, x, hx => by
    simp only [treeRuns, StateT.run_pure] at hx
    rw [_root_.eq_of_mem_support_pure hx]
    exact h
  | count + 1, s, h, x, hx => by
    simp only [treeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hx
    by_cases hmay : mayRun runLimit D s tree
    · simp only [hmay, ite_true, StateT.run_bind] at hx
      obtain ⟨y, hy, hx⟩ := support_bind_exists hx
      exact treeRuns_failProgram A monitor tree count y.2
        (treeRun_failProgram hash circuits settings D A monitor tree s h y hy) x hx
    · simp only [hmay, ite_false, StateT.run_pure] at hx
      rw [_root_.eq_of_mem_support_pure hx]
      exact h

/-- With the bad program no operator holds a top tree, on each path of the honest run, for each run
limit. -/
theorem honestDkgWith_failProgram_top [Field E] [Algebra Bit E] (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∀ r ∈ support (honestDkgWith (E := E) hash circuits settings runLimit failProgram b), ∀ i,
        (r i).2.1 = none := by
  intro r hr i
  unfold honestDkgWith at hr
  obtain ⟨⟨st₁, keys⟩, -, hr⟩ := support_bind_exists hr
  obtain ⟨⟨st₂, ok⟩, -, hr⟩ := support_bind_exists hr
  obtain ⟨⟨u, s⟩, h₃, hr⟩ := support_bind_exists hr
  rw [_root_.eq_of_mem_support_pure hr]
  simp only [StateT.run_bind] at h₃
  obtain ⟨y, hy, h₃⟩ := support_bind_exists h₃
  have hstart : NoTop (seedState noCoalition st₂ keys ok) := fun i => by simp [seedState]
  have h₁ := treeRuns_failProgram hash circuits settings noCoalition runLimit honestNet noMonitor
      .top runLimit _
    hstart y hy
  have h₂ := treeRuns_failProgram hash circuits settings noCoalition runLimit honestNet noMonitor
      (.bottom b) runLimit _
    h₁ _ h₃
  have hs : s.topOutput i = none := (h₂ i).2
  simp [hs]

/-- The control in the actual experiment.
With the bad program, and with the premises `0 < runLimit` and `0 < settings.batchSize` of the
claim, some operator lacks an output with probability 1, with the hash oracles lazy from each
table. -/
theorem prob_missing_failProgram [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]
    (cache : hs.QueryCache) (b : Fin (2 ^ LAYER_HEIGHT)) (_hrun : 0 < runLimit)
        (_hbatch : 0 < settings.batchSize) :
    Pr{let r ← runIn (lazyFrom cache)
        (honestDkgWith (E := E) hash circuits settings runLimit failProgram b)}[∃ i,
      (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun r hr => ?_
  simp only [runIn, lazyFrom, pure_bind, StateT.run'_eq, support_map, Set.mem_image] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact ⟨firstParty C, Or.inr (Or.inl (honestDkgWith_failProgram_top hash circuits settings
      runLimit b z.1
    (EthLib.Cryptography.fst_mem_support_of_mem_support_run_romImpl hz) _))⟩

end ThresholdLeanXmss.Dkg
