module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTree

/-!
# Proofs: a `find` of the eager signer keeps the start of a step

A `find` draws nothing and reveals nothing.
So the monitored state and the record stay as they are.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Digest HashSpec SecretKey)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- A `find` adds no entry to the record. -/
theorem releaseEntries_append_find (l : SLog) (e : Xmss.LeafIndex) (m : Xmss.Message)
    (reply : Option AnswerA) :
    releaseEntries (l ++ [⟨.find e m, reply⟩]) = releaseEntries l := by
  simp [releaseEntries]

/-- A `find` leaves the monitored state as it is. -/
theorem signStepNext_find (table : GlobalChainValueIndex → Digest) (cache : QueryCache HashSpec)
    (secretKey : SecretKey) (e : Xmss.LeafIndex) (m : Xmss.Message) (reply : Option AnswerA)
    (s : GlobalMonitoredCausalState) :
    signStepNext table cache secretKey (.find e m) reply
      ⟨s.causal.setCache s.causal.cache, s.trace⟩ = s := by
  simp [signStepNext, signReleaseIndices, globalIndicesRevealResult, globalIndicesRevealTrace,
    GlobalCausalHashState.setCache]

/-- **A `find` of the eager signer keeps the start of a step.** -/
theorem ordinaryStepAt_find (e : Xmss.LeafIndex) (m : Xmss.Message) :
    OrdinaryStepAt (.find e m) := by
  intro v w pk initial st c l s hstart
  obtain ⟨hsource, hstable, hview, hright, hmonitor, hcovered⟩ := hstart
  have hstep := sourceStepAt_find e m v pk initial st c l hsource
  rw [schemeEager_sign_find] at hstep ⊢
  simp only [bindingDraws, simulateQ_pure, StateT.run_pure]
  refine relTriple_pure_pure ⟨rfl, rfl, ?_, (fun e' m' h => by cases h), ?_⟩
  · by_cases hb : st.bound e = some m <;> simp [OrdinaryReply, hb]
  rw [signStepNext_find]
  refine ⟨(hstep _ (by simp)).2, hstable, hview, hright, hmonitor, ?_⟩
  rw [releaseEntries_append_find]
  exact hcovered

end LeanXmssStaged.CappedChain
