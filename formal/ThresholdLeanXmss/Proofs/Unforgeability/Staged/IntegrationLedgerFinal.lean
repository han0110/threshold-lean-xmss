module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerAssembly
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.StartLawSource

/-!
# Proofs: the coarse target at the canonical start law

The law of the lanes of the final theorem is the instrumented run of the canonical start law.
The joint start of that law follows from the marked start of a run of `WarmKeys` and from the
marked stable law.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- **The law of the two lanes of the final theorem.** It has no free parameter. -/
noncomputable def lanesLaw (a : AdvD) : ProbComp Instrumented := instrumentedRun startLaw a

/-- **The joint start of the canonical start law**, from the two marked statements.

The marked start of a run of `WarmKeys` is the statement for the owner of the start law. -/
theorem jointStart_startLaw
    (h : MarkedStart ((simulateQ HashSpec.romImpl WarmKeys).run ∅) viewOf)
    (hstable : markedStableLaw) : JointStart startLaw :=
  jointStart_of_marked (markedViewLaw_of_markedStart _ _ h) hstable

/-- **The coarse target of the staged scheme, at the canonical start law.**

The law of the lanes is `lanesLaw`, and its two events are `firstLane` and `secondLane`. -/
theorem targetCoarse_startLaw (hview : ViewLaw) (hlane : LaneRunIsStagedRun)
    (hfree : EncodingFreeStart startLaw) (hclean : CleanStructuralWarmStart startLaw)
    (hfacts : LedgerSelectionFacts startLaw) (hcoupling : RightCouplingLedger startLaw)
    (hselection : GuardedSelectionCount startLaw) (hstructural : StructuralCount startLaw)
    (hseed : SeedLaneBound) : TargetCoarse :=
  targetCoarse_of_ledgerHitLaw startLaw (starts_startLaw hview) (publicTransport startLaw startLaw_left)
    hlane hfree hclean (ledgerHitLaw_of_rightCouplingLedger (starts_startLaw hview) hfacts uncachedHit hcoupling)
    hselection hstructural hseed

end LeanXmssStaged.CappedChain
