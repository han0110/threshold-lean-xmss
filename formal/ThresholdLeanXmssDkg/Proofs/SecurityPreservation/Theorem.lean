module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Clash
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Mismatch
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Claim
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Claim
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Claim
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.BadBound
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.HopsGlue
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.SearchBound
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Start
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.RestCount
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.SeedGen
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Monitor.UsedHit
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.CostClauses
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom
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
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Outputs
public import ThresholdLeanXmssDkg.Proofs.Transport.Forger
public import ThresholdLeanXmssDkg.Proofs.World.HiddenStreams

/-!
# The security preservation of the DKG from the hops

`dkgSecurityPreservation_of_shared` gives the win clause in the world of the typed primitives from
the hops. The cost clauses come from `CostClauses.lean`. The claim on the byte oracle follows by
`dkgSecurityPreservation_of_typed`. Its premise is the hop `TypedSharedStep`.
`accepts_dkgGame_le_of_sharedStep` gives the same win bound at the joint budget from `SharedStep`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The hop `SharedHit` at the error `privacyHitError`. -/
theorem sharedHit {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (prims : Primitives hs C) (hinj : SeedSteps.PrfKeyInjective prims) :
    SharedHit prims K circuits settings runLimit (privacyHitError settings runLimit C) := by
  intro D A q bounded
  exact (sharedHit_of_parts prims K circuits settings runLimit
      (hitSeed prims K circuits settings runLimit hinj)
    (hitSalt prims K circuits settings runLimit) (hitClash prims K circuits settings runLimit)
    (hitMismatch prims K circuits settings runLimit) D A q bounded).trans
      (hitError_eq settings runLimit C q).le

/-- The win clause in the world of the typed primitives for the budget `Bounded`, from the lifted
hop at that budget. -/
theorem typedWinBound (Bounded : Adversary (DkgSpec C) C E → ℕ → Prop)
    (hashBounded : ∀ A q, Bounded A q → DkgTsigHashBounded circuits settings runLimit A q)
    (step : SharedStepLifted (Primitives.typed (C := C) Th aes) K circuits settings runLimit Bounded
        Th (privacyStepError settings runLimit C)) :
    WinBoundWith (Primitives.typed (C := C) Th aes) K circuits settings runLimit Bounded
      (typedWorld aes) Th (dkgError (E := E) circuits settings runLimit C) :=
  dkgSecurityPreservation_of_shared (Primitives.typed Th aes) K circuits settings runLimit Bounded
      hashBounded (typedWorld aes) Th
    (privacyHitError settings runLimit C) (privacyStepError settings runLimit C)
    (fun D A => monitorErase (Primitives.typed Th aes) K circuits settings runLimit D A.liftStreams)
    (UsedHit.usedHitHop_of_reductions (Primitives.typed Th aes) K circuits settings runLimit
      (UsedHit.topSlotPartCosts (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.topLawReal (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.topLawFresh (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.bottomSlotPartCosts (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.bottomLawReal (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.bottomLawFresh (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.endPointsAgree (Primitives.typed Th aes) K circuits settings runLimit)
      (UsedHit.hybridEnd_of_statements (Primitives.typed Th aes) K circuits settings runLimit
        (eagerDraw (Primitives.typed Th aes) K circuits settings runLimit)
        (keyProvenance (Primitives.typed Th aes) K circuits settings runLimit)
        (keyParametric (Primitives.typed Th aes) K circuits settings runLimit)
        (cellsCount (Primitives.typed Th aes) K circuits settings runLimit)))
    (sharedStart (Primitives.typed Th aes) K circuits settings runLimit)
    (sharedBadBound (Primitives.typed Th aes) K circuits settings runLimit Th)
    (sharedRefDealer (Primitives.typed Th aes) K circuits settings runLimit Th)
    (sharedSeedBound (Primitives.typed Th aes) K circuits settings runLimit)
    (sharedSeedReal (Primitives.typed Th aes) K circuits settings runLimit)
    (sharedSeedIdeal (Primitives.typed Th aes) K circuits settings runLimit)
    (sharedSearch (Primitives.typed Th aes) K circuits settings runLimit
        (dealerSearchBound_typed Th aes))
    (sharedHit K circuits settings runLimit (Primitives.typed Th aes)
        (prfKeyInjective_typed Th aes)) step
    (sharedEnd (Primitives.typed Th aes) K circuits settings runLimit)
    (tableHop K circuits settings runLimit Th aes) (fun _ _ => le_refl _)
    (fun h hg => tsigAt_lanes_typed Th aes h hg)

/-- The security preservation claim on the typed oracle, from the hop `TypedSharedStep`. -/
theorem typedSecurityPreservation :
    TypedSecurityPreservationStatement aes Th K circuits settings runLimit
      (TypedSharedStep K circuits settings runLimit aes Th) := by
  intro hc
  refine securityPreservation_of K circuits settings runLimit aes Th (typedWorld aes)
      (typedCache Th) _
    (typedWorld_jointCostPreserved K circuits settings runLimit aes)
    (typedWorld_hashCost K circuits settings runLimit aes) fun _ hb D A step q hq => ?_
  have h := typedWinBound aes Th K circuits settings runLimit _ (fun _ _ h => h)
    step.sharedStepLifted hc hb D A q
    ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).2 hq)
  rw [← Primitives.accepts_dkgGame, worldStreamAdvantage,
    prfAdvantage_hiddenPrgReduction_dkgTsigGame] at h
  exact h

/-- The win clause on the typed oracle for each adversary of joint budget `q`, from the hop
`SharedStep` at the joint budget. -/
theorem accepts_typedDkgGame_le_of_sharedStep
    (step : SharedStep (Primitives.typed (C := C) Th aes) K circuits settings runLimit Th
      (privacyStepError settings runLimit C))
    (hc : CircuitsCompute C circuits Th) (hb : 0 < settings.batchSize) (D : C.Coalition)
    (A : Adversary (DkgSpec C) C E) (q : ℕ) (hq : JointBounded circuits settings runLimit A q) :
    accepts (typedCache Th) (dkgGame (typedWorld aes).hash circuits settings D runLimit K A) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal +
        dkgError (E := E) circuits settings runLimit C q +
        streamAdvantage aes (typedWorld aes).hash (typedCache Th) D
          fun h => dkgGame h circuits settings D runLimit K A.liftStreams := by
  have h := typedWinBound aes Th K circuits settings runLimit _
    (fun A q h => (dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A q).2
      h.hashBounded) step.sharedStepLifted hc hb D A q hq
  rw [← Primitives.accepts_dkgGame, worldStreamAdvantage,
    prfAdvantage_hiddenPrgReduction_dkgTsigGame] at h
  exact h

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The security preservation of the DKG on the byte oracle of EthLib from the table of `Th`, with
the hop `TypedSharedStep` as its premise. -/
theorem dkgSecurityPreservation :
    DkgSecurityPreservationStatement aes Th K circuits settings runLimit
      (TypedSharedStep K circuits settings runLimit aes Th) :=
  dkgSecurityPreservation_of_typed Th _
    (typedSecurityPreservation aes Th K circuits settings runLimit)

/-- The win clause of `dkgSecurityPreservation` for each adversary of joint budget `q`, from the hop
`SharedStep` at the joint budget. -/
theorem accepts_dkgGame_le_of_sharedStep
    (step : SharedStep (Primitives.typed (C := C) Th aes) K circuits settings runLimit Th
      (privacyStepError settings runLimit C))
    (hc : CircuitsCompute C circuits Th) (hn : C.n ≤ 32) (hb : 0 < settings.batchSize)
    (D : C.Coalition) (A : Adversary HashSpec C E) (q : ℕ)
    (hq : JointBounded circuits settings runLimit A q) :
    accepts (thCache Th) (dkgGame (byteWorld aes).hash circuits settings D runLimit K A) ≤
      (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (byteWorld aes) D K circuits settings runLimit A)).toReal +
        dkgError (E := E) circuits settings runLimit C q +
        streamAdvantage aes (byteWorld aes).hash (thCache Th) D
          fun h => dkgGame h circuits settings D runLimit K A.liftStreams := by
  have h := accepts_typedDkgGame_le_of_sharedStep aes Th K circuits settings runLimit step hc hb D
    A.toTyped q (hq.toTyped circuits settings runLimit)
  have hred : reductionIn (byteWorld aes) D K circuits settings runLimit A =
      reductionIn (typedWorld aes) D K circuits settings runLimit A.toTyped :=
    forgerRoutes (by omega) D A
  obtain ⟨hplain, hstream⟩ := gameRoutes gameLanesCongr (by omega) D A
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl] at h
  rw [hplain, accepts_route, ← hred] at h
  unfold streamAdvantage at h ⊢
  beta_reduce at h ⊢
  rw [hstream, prgReduction_routeStreams] at h
  exact h

end ThresholdLeanXmss.Dkg
