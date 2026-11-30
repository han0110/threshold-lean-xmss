import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Glue
import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Hops
import ThresholdLeanXmssDkg.Proofs.Correctness.Cover.Glue
import ThresholdLeanXmssDkg.Proofs.Correctness.CutBounds
import ThresholdLeanXmssDkg.Proofs.Correctness.CutCheck.Budget
import ThresholdLeanXmssDkg.Proofs.Correctness.CutCheck.Tuples
import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Fresh
import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Interval
import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.OneKey
import ThresholdLeanXmssDkg.Proofs.Correctness.HeadCut
import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Cells
import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Parts
import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameHidden
import ThresholdLeanXmssDkg.Proofs.Correctness.Records.Keys
import ThresholdLeanXmssDkg.Proofs.Correctness.RunsUnion
import ThresholdLeanXmssDkg.Proofs.Correctness.Schedule.Joint
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCosts
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomEnds
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomFields
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Eager
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndCells
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndWorld
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts
import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopLaws

/-!
# The field `dkgCorrectness`

`dkgCorrectness` proves the field `dkgCorrectness` of `Theorems`,
`CircuitsCompute circuits prims.Th → DkgCorrectness prims K circuits settings runLimit`. `part1L_of_route`
gives it from the hops and the statements of the route. The error of `UsedHitHop` is `setupHybridError`,
and with it `part1Error` is `dkgCorrectnessError`.

`ceremonyBad_of_parts`, `provenanceTreeRun_of_parts`, `readyHopL_of_ends`,
`UsedHit.usedHitHop_of_reductions`, `ceremonySupport_of_parts` with `cutState_of_supports`, and
`topCover_of_started` and `restCover_of_started` join their parts to the statements of the route.
`UsedHit.hybridEnd_of_statements` gives `HybridEnd`. The lemmas `cutDead`, `cutMonotone`, `headFuel`,
`headCover`, `treePhaseProvenance`, `hiddenNames`, `ledgerHidden`, `ceremonyProvenance`, `ledgerSplit`,
`ledgerSalts`, `ledgerSound`, `ceremonyCounters`, `zeroCheck`, `CutBudget.ceremonyBudget`,
`CutBudget.ceremonyTupleInputs`, `freshOne`, `ceremonyInterval`, `monitorProvenance`, `ceremonyStarted`,
`ceremonyAbort`, `Joint.ceremonyCoupling`, `CeremonyRecords.ceremonyMonitor`,
`CeremonyRecords.ceremonyBatch`, `CeremonyRecords.ceremonySync`, `EchoRound.ceremonyKeysAgree`,
`CeremonyRecords.ceremonyOutputsAgree`, `shortFuel`, `soundAtEnd`, `hiddenAtEnd`,
`UsedHit.topSlotPartCosts`, `UsedHit.topLawReal`, `UsedHit.topLawFresh`, `UsedHit.bottomSlotPartCosts`,
`UsedHit.bottomLawReal`, `UsedHit.bottomLawFresh`, `UsedHit.endPointsAgree`, `keyProvenance`,
`cellsCount`, `eagerDraw`, `keyParametric`, `echoHop`, `reuseHop`, `copyHop` and `splitHop` and the hops
`flagFirstHop`, `seedsHop` and `runsUnionHop` give the parts.
-/

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec HashSig LeanXmss ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (prims : Primitives) (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The field `dkgCorrectness` of `Theorems`. -/
theorem _root_.ThresholdLeanXmssSecurity.dkgCorrectness :
    CircuitsCompute circuits prims.Th → ThresholdLeanXmss.DkgCorrectness prims K circuits settings runLimit := by
  intro compute batch runs D A q bounded
  exact part1L_of_route K circuits settings runLimit (setupHybridError runLimit C)
    (fun prims => flagFirstHop prims K circuits settings runLimit)
    (fun prims => seedsHop prims K circuits settings runLimit)
    (fun prims => RunsUnion.runsUnionHop prims K circuits settings runLimit)
    (fun prims => readyHopL_of_ends prims K circuits settings runLimit
      (soundAtEnd prims K circuits settings runLimit) (hiddenAtEnd prims K circuits settings runLimit)
      (provenanceTreeRun_of_parts prims K circuits settings (treePhaseProvenance prims K circuits settings)
        (monitorProvenance prims (C := C))))
    (echoHop K circuits settings runLimit)
    (fun prims => UsedHit.usedHitHop_of_reductions K circuits settings runLimit prims
      (UsedHit.topSlotPartCosts K circuits settings runLimit prims)
      (UsedHit.topLawReal K circuits settings runLimit prims) (UsedHit.topLawFresh K circuits settings runLimit prims)
      (UsedHit.bottomSlotPartCosts K circuits settings runLimit prims)
      (UsedHit.bottomLawReal K circuits settings runLimit prims)
      (UsedHit.bottomLawFresh K circuits settings runLimit prims)
      (UsedHit.endPointsAgree K circuits settings runLimit prims)
      (UsedHit.hybridEnd_of_statements prims K circuits settings runLimit
        (eagerDraw K circuits settings runLimit prims)
        (keyProvenance prims K circuits settings runLimit) (keyParametric K circuits settings runLimit)
        (cellsCount prims K circuits settings runLimit)))
    (reuseHop K circuits settings runLimit) (copyHop K circuits settings runLimit)
    (splitHop K circuits settings runLimit)
    (fun prims => ceremonyBad_of_parts prims K circuits settings runLimit
      (CeremonyRecords.ceremonyMonitor prims K circuits settings)
      (CeremonyRecords.ceremonyBatch prims K circuits settings) (ceremonyAbort prims K circuits settings)
      (freshOne prims K circuits settings) (hiddenNames (C := C))
      (CeremonyRecords.ceremonySync prims K circuits settings) (ceremonyInterval prims K circuits settings)
      (Joint.ceremonyCoupling prims K circuits settings) (EchoRound.ceremonyKeysAgree prims K circuits settings)
      (CutBudget.ceremonyBudget prims K circuits settings runLimit)
      (zeroCheck (C := C) (E := E)) (shortFuel prims K circuits settings) (CutBudget.ceremonyTupleInputs prims K circuits settings))
    (fun prims => topCover_of_started prims K circuits settings (ceremonyStarted prims K circuits settings))
    (headFuel circuits settings)
    (fun prims => headCover prims K circuits settings)
    (cutState_of_supports K circuits settings fun prims => ceremonySupport_of_parts prims K circuits settings
      (ceremonyCounters prims K circuits settings)
      (CeremonyRecords.ceremonyOutputsAgree prims K circuits settings)
      (ledgerSplit prims K circuits settings) (ledgerSound prims K circuits settings)
      (ledgerSalts prims K circuits settings) (ledgerHidden prims K circuits settings)
      (ceremonyProvenance prims K circuits settings))
    (fun prims => cutDead prims K circuits settings)
    (fun prims => cutMonotone prims K circuits settings)
    (fun prims => restCover_of_started prims K circuits settings (ceremonyStarted prims K circuits settings))
    batch runs prims compute D A q bounded

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
