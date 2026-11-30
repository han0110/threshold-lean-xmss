module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerInit
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStable

/-!
# Proofs: the composition of the coupling with the ledger

The run of the instrumented signer is the run of `countImpl` on one state.
Four statements compose to the coupling of the whole run with the right-hand experiment.
They are the joint start, the first state, the step and the check with ordered limits.
The count limit is `q + 172` and the hit limit is `q + 172 + forgeryProbeCount`.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.digestAt Concrete.CacheView.encodingHash Digest Encoding
    FirstLaneOracleSimulation.ActionTrace.chainActions_append
    FirstLaneOracleSimulation.ActionTrace.encodingActions_append
    FirstLaneOracleSimulation.CombinedHit.enforce_append_of_prefix
    FirstLaneOracleSimulation.eagerExperiment FirstLaneOracleSimulation.eagerTraceImpl
    FirstLaneOracleSimulation.hazardCount_append
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp HashCachesAgreeOn HashSpec
    PublicParameter RevealProbeOracleSimulation.ActionTrace
    RevealProbeOracleSimulation.TraceAgrees RevealProbeOracleSimulation.emitObservedTrace
    RevealProbeOracleSimulation.observedProbeCount TargetSum.decodeDigest relTriple_with_support)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The left run on one state -/

/-- **The run of `countImpl` is the run of the instrumented signer.** -/
theorem countImpl_run (v : View) {α : Type} (oa : OracleComp AdversarySpec α) (s : LedgerState)
    (c : QueryCache HashSpec) :
    (simulateQ (countImpl v) oa).run (s, c) =
      (fun x => (x.1.1, (x.1.2, x.2))) <$> ((simulateQ (ledgerImpl v) oa).run s).run c := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure x => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, countImpl, StateT.run_mk,
        bind_map_left, map_bind, ih]

/-- The instrumented prepared run with the check is the run of `countImpl`, then `leftFinishLedger`. -/
theorem ledgerPreparedRun_eq_count (j : StartLaw) (a : AdvD) :
    ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager) = (do
      let z ← j
      let x ← (simulateQ (countImpl z.2) (a.main z.1.1.1)).run (countStart z) >>=
        fun x => leftFinishLedger z.1.1.1 x.1 x.2
      pure ((((z.1.1, x.1.1, x.1.2), x.2.2), z.2), x.2.1.2.2)) := by
  unfold ledgerPreparedRun
  refine bind_congr fun z => ?_
  simp only [countStart, countImpl_run, leftFinishLedger, bind_assoc, bind_map_left]

/-! ## The right-hand experiment after its start -/

/-- The final probes have no reveal, so each table agrees with them. -/
theorem rightProbes_agrees (table : GlobalChainValueIndex → Digest) (r : RightStart)
    (w : RightResult × RightState) :
    RevealProbeOracleSimulation.TraceAgrees table (rightResultProbes r w) := by
  apply traceAgrees_of_all_probes
  intro action haction
  simp only [rightResultProbes, rightProbes] at haction
  split at haction
  · split at haction
    · exact signatureProbes_probe _ _ action haction
    · simp at haction
  · simp at haction

/-- The right-hand program on one table: the start, the first state, the run, then the probes. -/
theorem simulate_rightProgram (a : AdvD) (table : GlobalChainValueIndex → Digest) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (rightProgram a)).run = (do
      let r ← rightStartLaw
      let y ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (rightInitial r)).run
      let w ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (do
        let x ← (simulateQ (rightImpl r) (a.main (rightPublicKey r y.1))).run y.1
        rightFinish r (rightPublicKey r y.1) x.1 x.2)).run
      pure ((r, w.1), y.2 ++ (w.2 ++ liftGlobalChainTrace (rightResultProbes r w.1)))) := by
  have hsplit : ∀ (r : RightStart) (s : RightState), (do
      let x ← (simulateQ (rightImpl r) (a.main (rightPublicKey r s))).run s
      let z ← rightFinish r (rightPublicKey r s) x.1 x.2
      globalFirstLaneLiftRevealProbe
        (RevealProbeOracleSimulation.emitObservedTrace (rightResultProbes r z))
      pure (r, z)) = (fun z => (r, z)) <$> (do
      let z ← (do
        let x ← (simulateQ (rightImpl r) (a.main (rightPublicKey r s))).run s
        rightFinish r (rightPublicKey r s) x.1 x.2)
      let _ ← globalFirstLaneLiftRevealProbe
        (RevealProbeOracleSimulation.emitObservedTrace (rightResultProbes r z))
      pure z) := by
    intro r s
    simp only [bind_assoc, map_bind, map_pure]
  rw [rightProgram, simulateQ_bind, WriterT.run_bind',
    FirstLaneOracleSimulation.simulate_eagerTrace_liftProbComp, bind_map_left]
  refine bind_congr fun r => ?_
  dsimp only [Function.comp_def]
  rw [simulateQ_bind, WriterT.run_bind', map_bind]
  refine bind_congr fun y => ?_
  rcases y with ⟨s, t⟩
  dsimp only
  rw [hsplit, simulateQ_map, WriterT.run_map,
    simulate_eagerTrace_bind_lift_emitObservedTrace_keep table _ (rightResultProbes r)
      (rightProbes_agrees table r)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

/-- The right-hand experiment draws the public start before the table, in law. -/
theorem eagerExperiment_rightProgram (a : AdvD) :
    (do
      let p ← (do
        let r ← rightStartLaw
        let table ← independentGlobalChainValueTable
        pure (r, table))
      let y ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl p.2) (rightInitial p.1)).run
      let w ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl p.2) (do
        let x ← (simulateQ (rightImpl p.1) (a.main (rightPublicKey p.1 y.1))).run y.1
        rightFinish p.1 (rightPublicKey p.1 y.1) x.1 x.2)).run
      pure (p.2, ((p.1, w.1), y.2 ++ (w.2 ++ liftGlobalChainTrace (rightResultProbes p.1 w.1))))) =ᵈ
      FirstLaneOracleSimulation.eagerExperiment (rightProgram a) := by
  unfold FirstLaneOracleSimulation.eagerExperiment
  simp only [simulate_rightProgram, bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ## The final probes -/

/-- A trace has at most one probe for each action. -/
theorem observedProbeCount_le_length
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    RevealProbeOracleSimulation.observedProbeCount trace ≤ trace.length := by
  induction trace with
  | nil => exact le_rfl
  | cons action trace ih =>
      cases action <;> simp only [RevealProbeOracleSimulation.observedProbeCount,
        List.length_cons] <;> omega

/-- The final probes are at most `forgeryProbeCount` actions. -/
theorem rightResultProbes_length_le (r : RightStart) (w : RightResult × RightState) :
    (rightResultProbes r w).length ≤ forgeryProbeCount := by
  simp only [rightResultProbes, rightProbes]
  split
  · split
    · exact (signatureProbes_length _ _).le
    · simp
  · simp

/-- Take a winning signature with a successful decode. Its final probes are the probes of the decode
in a cache that agrees on the encoding inputs. -/
theorem rightResultProbes_of_decode (r : RightStart) (w : RightResult × RightState)
    (c : QueryCache HashSpec) (parameter : PublicParameter)
    (hparameter : r.view.secretKey.parameter = parameter)
    (hagree : HashCachesAgreeOn (GlobalSigningComparableHashInput parameter) c w.2.causal.cache)
    (s : Xmss.Signature) (e : Encoding) (hwon : w.1.2 = true)
    (hsignature : w.1.1.1.signature = .signature s)
    (hdecode : TargetSum.decodeDigest (Concrete.CacheView.encodingHash c parameter
      (toLeafIndex s.leafIndex) (toMessage w.1.1.1.message, (toSignature s).randomness)) = some e) :
    rightResultProbes r w =
      SignatureProbes ⟨toLeafIndex s.leafIndex, toMessage w.1.1.1.message, toSignature s⟩ e := by
  obtain ⟨⟨⟨y, log⟩, won⟩, st⟩ := w
  dsimp only at hwon hsignature hdecode hagree ⊢
  subst hwon hparameter
  have hhash : Concrete.CacheView.encodingHash st.causal.cache r.view.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage y.message, (toSignature s).randomness) =
      Concrete.CacheView.encodingHash c r.view.secretKey.parameter
      (toLeafIndex s.leafIndex) (toMessage y.message, (toSignature s).randomness) := by
    rw [Concrete.CacheView.encodingHash, Concrete.CacheView.encodingHash,
      Concrete.CacheView.digestAt, Concrete.CacheView.digestAt, hagree _ ⟨_, _, _, rfl⟩]
  delta rightResultProbes rightProbes
  rw [hsignature]
  dsimp only
  rw [hhash, hdecode]

/-! ## The composition -/

/-- **The coupling with the ledger follows from the joint start, the first state, the step and
the check with ordered limits.** -/
theorem rightCouplingFromSteps (j : StartLaw) : RightCouplingFromSteps j := by
  intro hj hfree hjoint hstart hstep hterminal q a hadv
  rw [ledgerPreparedRun_eq_count]
  refine relTriple_of_evalDistEq_right (eagerExperiment_rightProgram a) ?_
  refine relTriple_bind (relTriple_with_support hjoint) ?_
  rintro z ⟨r, table⟩ ⟨hmatch, hz, -⟩
  obtain ⟨hpk, hrel, hzero⟩ := hstart hj hfree z hz r table hmatch
    (rightInitialState r table, liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices))
    (by rw [simulate_eagerTrace_rightInitial]; exact (mem_support_pure_iff _ _).2 rfl)
  dsimp only
  rw [simulate_eagerTrace_rightInitial, pure_bind]
  dsimp only at hpk hrel hzero ⊢
  rw [hpk]
  refine relTriple_bind (relTriple_with_support (relTriple_rightRunLedger_of hstep (q + 172)
    (q + 172 + forgeryProbeCount) (hterminal _ _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    z.2 table z.1.1.1 z.1.1.2 r q (a.main z.1.1.1) (hadv _) (countStart z) _ _ hrel
    (by omega))) ?_
  rintro x w ⟨hpost, hx, -⟩
  apply relTriple_pure_pure
  rcases hpost with ⟨hres, hrel', hcount⟩ | hhit
  swap
  · left
    rw [← List.append_assoc]
    exact FirstLaneOracleSimulation.CombinedHit.enforce_append_of_prefix _ _ _ _ hhit
  right
  have hlog : x.1.1.2 = x.2.1.2.1 := by
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, -, hu⟩ := hx
    rw [leftFinishLedger, support_map] at hu
    obtain ⟨b, -, rfl⟩ := hu
    rfl
  have hss := hrel'.1.1
  have hmon : rightMonitored (table, ((r, w.1),
      liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices) ++
        (w.2 ++ liftGlobalChainTrace (rightResultProbes r w.1)))) =
      ⟨w.1.2.causal, (liftGlobalChainTrace (globalIndicesRevealTrace table topEndIndices) ++
        w.2).chainActions⟩ := by
    simp only [rightMonitored, FirstLaneOracleSimulation.ActionTrace.chainActions_append,
      liftGlobalChainTrace_chainActions, ← List.append_assoc, List.length_append,
      Nat.add_sub_cancel, List.take_left']
  rw [hmon]
  dsimp only
  have hlogs : w.1.1.1.2 = x.2.1.2.1 := by rw [← hres]; exact hlog
  refine ⟨⟨hss.2.1, Or.inr ⟨by rw [hres], hss.2.2.2.2.1, hlogs ▸ hss.2.2.2.2.2, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro s e hwon hsig _ hdec
    obtain ⟨-, -, -, -, hfiltered, -⟩ := hss.2.2.2.2.1
    have hparam : r.view.secretKey.parameter = z.2.secretKey.parameter := by
      rw [← hss.1.2.2.2.2.1, hmatch.2.2.1]
      exact (toDigest_ofDigest _).symm
    exact rightResultProbes_of_decode r w.1 x.2.2 z.2.secretKey.parameter hparam hfiltered.1 s e
      hwon hsig hdec
  · simp
  · have hle := observedProbeCount_le_length (rightResultProbes r w.1)
    have hlen := rightResultProbes_length_le r w.1
    rw [← List.append_assoc, FirstLaneOracleSimulation.hazardCount_append,
      liftGlobalChainTrace_hazardCount]
    omega
  · rw [← List.append_assoc, FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      encodingActions_liftGlobalChainTrace, List.append_nil]
    exact hrel'.2.2

/-- **The coupling with the ledger at the canonical start law.**

Its premises are the marked start of a run of `WarmKeys` and the encoding freedom of the start.
The step and the check with ordered limits are the other two. -/
theorem rightCouplingLedger_startLaw
    (hmarked : MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf)
    (hfree : EncodingFreeStart startLaw) (hstep : RightStepCouplingLedger)
    (hterminal : RightTerminalOrderedLedger) : RightCouplingLedger startLaw :=
  rightCouplingFromSteps startLaw starts hfree (jointStart_startLaw_of_markedStart hmarked)
    (rightStartRelLedger startLaw) hstep hterminal

end LeanXmssStaged.CappedChain
