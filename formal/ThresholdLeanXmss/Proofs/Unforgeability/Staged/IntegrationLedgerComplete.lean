module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerFinal
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerCoupling
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerGhostCount
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStepAgrees
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerFinish
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawEncoding
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawStructural
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawWords
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLaneRun

/-!
# Proofs: the coarse target of the staged scheme

The nine premises of `targetCoarse_startLaw` hold at the canonical start law.
So the staged scheme `schemeA` has 126 bits of strong unforgeability with the slack target.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged

/-- **The joint start of the canonical start law.** -/
theorem jointStart_startLaw' : JointStart startLaw :=
  jointStart_startLaw_of_markedStart markedStart_startLaw

/-- **The coupling with the ledger at the canonical start law.** -/
theorem rightCouplingLedger_startLaw' : RightCouplingLedger startLaw :=
  rightCouplingLedger_startLaw markedStart_startLaw encodingFreeStart_startLaw rightStepCouplingLedger
    rightTerminalOrderedLedger

/-- **The coarse target of the staged scheme.** -/
theorem targetCoarse : TargetCoarse :=
  targetCoarse_startLaw viewLaw laneRunIsStagedRun encodingFreeStart_startLaw
    cleanStructuralWarmStart_startLaw (ledgerSelectionFacts startLaw) rightCouplingLedger_startLaw'
    (guardedSelectionCount startLaw)
    (structuralCount (fun v _ oa s c => countImpl_run v oa s c) startLaw) seedLaneBound

/-- **126 bits of strong unforgeability of `schemeA`**, with the slack `2^15 + 384`. -/
theorem stronglyUnforgeableA_coarse : StronglyUnforgeableA (2 ^ 15 + 384) 126 :=
  targetCoarse

end LeanXmssStaged.CappedChain
