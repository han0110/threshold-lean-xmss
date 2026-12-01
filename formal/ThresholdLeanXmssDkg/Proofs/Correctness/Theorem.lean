module

public import ThresholdLeanXmssDkg.Proofs.Correctness
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Hops
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutBounds
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutCheck.Budget
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutCheck.Tuples
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Fresh
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Interval
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.OneKey
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.Walk
public import ThresholdLeanXmssDkg.Proofs.Correctness.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.HeadCut
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Cells
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Parts
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Sound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameHidden
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameSound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.Records.Keys
public import ThresholdLeanXmssDkg.Proofs.Correctness.RunsUnion
public import ThresholdLeanXmssDkg.Proofs.Correctness.Schedule.Abort
public import ThresholdLeanXmssDkg.Proofs.Correctness.Schedule.Joint
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCosts
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomEnds
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomFields
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Eager
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndCells
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndProvenance
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndWorld
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Param
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopLaws
public import ThresholdLeanXmssDkg.Proofs.Transport
public import ThresholdLeanXmssDkg.Proofs.World.HiddenStreams

/-!
# The correctness of the DKG from the hops

`part1L_of_route` gives `Part1With` from the hops and the statements of the route.
The claim on the typed oracle follows from it by the bridges of the world.
The claim on the byte oracle follows from it by `dkgCorrectness_of_typed`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- `Part1With` with `setupHybridError` from the hops, given the tuple inputs of each ceremony. -/
theorem part1With_of_tupleInputs
    (inputs : ∀ prims : Primitives (DkgSpec C) C, CeremonyTupleInputs prims K circuits settings) :
    Part1With (hs := DkgSpec C) K circuits settings runLimit (CircuitsAgree circuits)
      (part1Error (E := E) circuits settings runLimit C (setupHybridError runLimit C)) :=
  part1L_of_route K circuits settings runLimit (CircuitsAgree circuits)
      (setupHybridError runLimit C)
    (fun prims => flagFirstHop prims K circuits settings runLimit)
    (fun prims => seedsHop prims K circuits settings runLimit)
    (fun prims => RunsUnion.runsUnionHop prims K circuits settings runLimit)
    (fun prims => readyHopL_of_ends prims K circuits settings runLimit
      (soundAtEnd prims K circuits settings runLimit)
          (hiddenAtEnd prims K circuits settings runLimit)
      (provenanceTreeRun_of_parts prims K circuits settings
        (treePhaseProvenance prims K circuits settings) (monitorProvenance prims (C := C))))
    (echoHop K circuits settings runLimit)
    (fun prims => UsedHit.usedHitHop_of_reductions prims K circuits settings runLimit
      (UsedHit.topSlotPartCosts prims K circuits settings runLimit)
      (UsedHit.topLawReal prims K circuits settings runLimit)
      (UsedHit.topLawFresh prims K circuits settings runLimit)
      (UsedHit.bottomSlotPartCosts prims K circuits settings runLimit)
      (UsedHit.bottomLawReal prims K circuits settings runLimit)
      (UsedHit.bottomLawFresh prims K circuits settings runLimit)
      (UsedHit.endPointsAgree prims K circuits settings runLimit)
      (UsedHit.hybridEnd_of_statements prims K circuits settings runLimit
        (eagerDraw prims K circuits settings runLimit)
            (keyProvenance prims K circuits settings runLimit)
        (keyParametric prims K circuits settings runLimit)
            (cellsCount prims K circuits settings runLimit)))
    (reuseHop K circuits settings runLimit) (copyHop K circuits settings runLimit)
    (splitHop K circuits settings runLimit)
    (fun prims => ceremonyBad_of_parts prims K circuits settings runLimit
      (CeremonyRecords.ceremonyMonitor prims K circuits settings)
      (CeremonyRecords.ceremonyBatch prims K circuits settings)
          (ceremonyAbort prims K circuits settings)
      (freshOne prims K circuits settings) (hiddenNames (C := C))
      (CeremonyRecords.ceremonySync prims K circuits settings)
      (ceremonyInterval prims K circuits settings)
      (Joint.ceremonyCoupling prims K circuits settings)
      (EchoRound.ceremonyKeysAgree prims K circuits settings)
      (CutBudget.ceremonyBudget prims K circuits settings runLimit)
      (zeroCheck (C := C) (E := E)) (shortFuel prims K circuits settings) (inputs prims))
    (fun prims => topCover_of_started prims K circuits settings
        (ceremonyStarted prims K circuits settings))
    (headFuel circuits settings)
    (fun prims => headCover prims K circuits settings)
    (cutState_of_supports K circuits settings fun prims => ceremonySupport_of_parts prims K circuits
      settings (ceremonyCounters prims K circuits settings)
      (CeremonyRecords.ceremonyOutputsAgree prims K circuits settings)
      (ledgerSplit prims K circuits settings) (ledgerSound prims K circuits settings)
      (ledgerSalts prims K circuits settings) (ledgerHidden prims K circuits settings)
      (ceremonyProvenance prims K circuits settings))
    (fun prims => cutDead prims K circuits settings)
    (fun prims => cutMonotone prims K circuits settings)
    (fun prims => restCover_of_started prims K circuits settings
        (ceremonyStarted prims K circuits settings))

/-- The correctness claim on the typed oracle, given the tuple inputs of each ceremony. -/
theorem typedCorrectnessStatement_of_tupleInputs
    (inputs : ∀ prims : Primitives (DkgSpec C) C, CeremonyTupleInputs prims K circuits settings) :
    TypedCorrectnessStatement aes Th K circuits settings runLimit := by
  intro hc _ batch runs D A q hq
  have h := part1With_of_tupleInputs K circuits settings runLimit inputs batch runs
    (Primitives.typed Th aes) (circuitsAgree_typed circuits Th aes hc) D A q
    ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).2 hq)
  rw [← Primitives.accepts_dkgTreeGame, worldStreamAdvantage,
    prfAdvantage_hiddenPrgReduction_dkgTreeGame] at h
  refine h.trans_eq ?_
  simp only [part1Error, setupHybridError, dkgCorrectnessError]
  rfl

/-- The correctness claim on the byte oracle, given the tuple inputs of each ceremony. -/
theorem dkgCorrectnessStatement_of_tupleInputs
    (inputs : ∀ prims : Primitives (DkgSpec C) C, CeremonyTupleInputs prims K circuits settings) :
    DkgCorrectnessStatement aes Th K circuits settings runLimit :=
  dkgCorrectness_of_typed (Th := Th) (htyped :=
    typedCorrectnessStatement_of_tupleInputs aes Th K circuits settings runLimit inputs)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmssSecurity.DkgCorrectnessProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The correctness of the DKG on the byte oracle of EthLib from the table of `Th`. -/
theorem dkgCorrectness : DkgCorrectnessStatement aes Th K circuits settings runLimit :=
  dkgCorrectnessStatement_of_tupleInputs aes Th K circuits settings runLimit fun prims =>
    CutBudget.ceremonyTupleInputs prims K circuits settings

end ThresholdLeanXmss.Dkg
