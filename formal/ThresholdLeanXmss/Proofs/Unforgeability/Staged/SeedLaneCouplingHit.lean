module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSim

/-!
# Proofs: a correct guess before its reveal is a hit of the eager experiment

The monitor of EthLib keeps the guesses of each index with no reveal. It tests them at the reveal
of the index and at the end. So a guess of the true seed of an index, before any reveal of that
index, is a hit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open XmssSecurity (AdaptiveRevealMonitor.State.addPending AdaptiveRevealMonitor.State.empty
    RevealProbeOracleSimulation.ActionTrace)
open XmssSecurity.FirstLaneOracleSimulation

/-- A guess of the true seed of an index, before any reveal of that index. -/
def ProbeHit (table : SI → XmssSecurity.Digest) (trace : ActionTrace SI) : Prop :=
  ∃ pre i post, trace = pre ++ .chain (.probe i (table i)) :: post ∧
    ∀ v, ObservedAction.chain (.reveal i v) ∉ pre

/-- A hit stays a hit when the trace grows. -/
theorem ProbeHit.append {table : SI → XmssSecurity.Digest} {trace : ActionTrace SI}
    (h : ProbeHit table trace)
    (rest : ActionTrace SI) : ProbeHit table (trace ++ rest) := by
  obtain ⟨pre, i, post, rfl, hpre⟩ := h
  exact ⟨pre, i, post ++ rest, by simp, hpre⟩

namespace ProbeMonitor

open XmssSecurity.RevealProbeOracleSimulation XmssSecurity.AdaptiveRevealMonitor

/-- A pending true seed at an index with no reveal makes the monitor hit. -/
theorem runObserved_of_pending (table : SI → XmssSecurity.Digest) (i : SI)
    (rest : RevealProbeOracleSimulation.ActionTrace SI) :
    ∀ st : State SI, st.revealed i = none → table i ∈ st.pending i →
      runObserved table st rest = true := by
  induction rest with
  | nil =>
      intro st _ hmem
      exact (tableHits_eq_true_iff st table).2 ⟨i, hmem⟩
  | cons a rest ih =>
      intro st hrev hmem
      cases a with
      | probe j t =>
          simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih st hrev hmem
          · refine ih _ hrev ?_
            by_cases hj : j = i
            · subst hj
              simp [State.addPending, hmem]
            · simp [State.addPending, Function.update_of_ne (Ne.symm hj), hmem]
      | reveal j v =>
          simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih st hrev hmem
          · split
            · rfl
            · rename_i hj hnot
              have hji : j ≠ i := by
                rintro rfl
                exact hnot hmem
              refine ih _ ?_ ?_
              · simp [State.install, Function.update_of_ne (Ne.symm hji), hrev]
              · simp [State.install, Function.update_of_ne (Ne.symm hji), hmem]

/-- A prefix with no reveal of `i` keeps `i` with no reveal, or the monitor already hit. -/
theorem runObserved_prefix (table : SI → XmssSecurity.Digest) (i : SI)
    (pre : RevealProbeOracleSimulation.ActionTrace SI) (hpre : ∀ v, .reveal i v ∉ pre)
    (rest : RevealProbeOracleSimulation.ActionTrace SI) :
    ∀ st : State SI, st.revealed i = none →
      runObserved table st (pre ++ rest) = true ∨
        ∃ st' : State SI, st'.revealed i = none ∧
          runObserved table st (pre ++ rest) = runObserved table st' rest := by
  induction pre with
  | nil => exact fun st hrev => .inr ⟨st, hrev, rfl⟩
  | cons a pre ih =>
      intro st hrev
      have hpre' : ∀ v, .reveal i v ∉ pre := fun v hv => hpre v (List.mem_cons_of_mem _ hv)
      cases a with
      | probe j t =>
          simp only [List.cons_append, XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih hpre' st hrev
          · exact ih hpre' _ (by simpa [State.addPending] using hrev)
      | reveal j v =>
          have hji : j ≠ i := by
            rintro rfl
            exact hpre v (List.mem_cons_self ..)
          simp only [List.cons_append, XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih hpre' st hrev
          · split
            · exact .inl rfl
            · exact ih hpre' _ (by simp [State.install, Function.update_of_ne (Ne.symm hji), hrev])

end ProbeMonitor

/-- **A guess of the true seed before its reveal is a hit of the eager experiment.** -/
theorem combinedHit_of_probeHit {table : SI → XmssSecurity.Digest} {trace : ActionTrace SI}
    (h : ProbeHit table trace) : CombinedHit table trace := by
  obtain ⟨pre, i, post, rfl, hpre⟩ := h
  refine .inr ?_
  have hchain : ActionTrace.chainActions (pre ++ .chain (.probe i (table i)) :: post) =
      ActionTrace.chainActions pre ++ .probe i (table i) :: ActionTrace.chainActions post := by
    simp [ActionTrace.chainActions]
  have hpre' : ∀ v, .reveal i v ∉ ActionTrace.chainActions pre := by
    intro v hv
    simp only [ActionTrace.chainActions, List.mem_filterMap] at hv
    obtain ⟨a, ha, hav⟩ := hv
    cases a with
    | encoding _ => simp at hav
    | chain b =>
        simp only [Option.some.injEq] at hav
        subst hav
        exact hpre v ha
  rw [hchain]
  rcases ProbeMonitor.runObserved_prefix table i _ hpre' _
    AdaptiveRevealMonitor.State.empty rfl with htrue | ⟨st, hrev, heq⟩
  · exact htrue
  · rw [heq]
    simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved, hrev]
    exact ProbeMonitor.runObserved_of_pending table i _ _ (by
      simpa [AdaptiveRevealMonitor.State.addPending] using hrev) (by
      simp [AdaptiveRevealMonitor.State.addPending])

/-- **The one-sided coupling of the eager game with the simulator, for the numerical bound.**

A hidden guess gives a correct guess before its reveal, but not the reverse. So `SeedProgramming`
and `SeedTransport` cannot use this coupling as it is. -/
def SimCoupling : Prop :=
  ∀ {α : Type} (main : PublicKeyA → OracleComp ASpec α),
    OracleComp.ProgramLogic.Relational.RelTriple (tracedRun main) (eagerExperiment (sim main))
      (fun r y => HiddenGuess r.1 r.2.1 r.2.2.2 → ProbeHit y.1 y.2.2)

/-- **The coupling with the simulator gives the hidden-guess bound.** -/
theorem hiddenGuessBound_of_simCoupling (h : SimCoupling) : HiddenGuessBound :=
  hiddenGuessBound_of_seedGuessCouplingEager sim fun main =>
    ⟨isQueryBoundP_sim main, OracleComp.ProgramLogic.Relational.relTriple_post_mono (h main)
      fun _ _ hr hguess => combinedHit_of_probeHit (hr hguess)⟩

end LeanXmssStaged
