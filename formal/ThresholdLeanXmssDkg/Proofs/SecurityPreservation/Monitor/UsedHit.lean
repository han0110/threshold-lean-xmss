module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Monitor.Commute
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Monitor.Erase

/-!
# The monitor does not change the stream-key event

`dkgTsigGame` and `dkgTreeGame` are two projections of `dkgTsigRun`, with no monitor and with the
monitor `wrongOutput prims.hash.toHash D`. The monitor commutes and keeps `privateView`, so
`UsedHit` has one probability in both games. `monitorErase` is the inequality that the hops of
`dkgSecurityPreservation` use.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem monitorCommutes_joint (D : C.Coalition) : MonitorCommutes prims
    (jointKeyWorld prims D false) :=
  fun t t' ht ht' => jointKeyWorld_monitorCommute prims D t t' ht ht'

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem monitorKeeps_joint (D : C.Coalition) :
    MonitorKeeps prims (jointKeyWorld prims D false) (privateView prims) :=
  fun t ht s => jointKeyWorld_monitorView prims D t ht s

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- A map of the result keeps the final state. -/
theorem usedHitProb_map {α : Type} (D : C.Coalition) (f g : α → Bool)
    (P : OracleComp (WorldSpec (RoSpec hs C)) α) :
    usedHitProb prims D (f <$> P) = usedHitProb prims D (g <$> P) := by
  unfold usedHitProb
  simp only [simulateQ_map, StateT.run_map, prEvent_map]

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- `UsedHit` reads `privateView` only. -/
theorem usedHitProb_view (D : C.Coalition) (P : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    usedHitProb prims D P = (Pr{let z ← (fun r => (r.1, privateView prims r.2)) <$>
        (simulateQ (jointKeyWorld prims D false) (P >>= pure)).run keyJointInitial}[
          ∃ s, privateView prims s = z.2 ∧ UsedHit prims D s]).toReal := by
  unfold usedHitProb
  rw [bind_pure, prEvent_map]
  congr 3
  funext r
  exact propext ⟨fun h => ⟨r.2, rfl, h⟩, fun ⟨s, hs, h⟩ => (usedHit_iff_view prims D hs).1 h⟩

omit [Fintype E] [DecidableEq E] in
/-- The two games give `UsedHit` one probability. -/
theorem usedHitProb_monitor_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    usedHitProb prims D (dkgTsigGame prims.hash circuits settings D runLimit K A) =
      usedHitProb prims D (World.dkgTreeGame prims.hash circuits settings D runLimit K A) := by
  have h := dkgTsigRun_obsEq prims K circuits settings runLimit D (monitorCommutes_joint prims D)
    (monitorKeeps_joint prims D) (freeMonitor_noMonitor prims) (freeMonitor_wrongOutput prims D) A
    Bool pure (fun _ => noCall_pure _ _) keyJointInitial
  unfold World.dkgTreeGame
  rw [usedHitProb_map (α := Bool × Bool × RealState C A.net.State) prims D (fun x => x.2.2.flag)
    Prod.fst]
  unfold dkgTsigGame
  rw [usedHitProb_view, usedHitProb_view]
  exact congrArg ENNReal.toReal (h.prEvent_eq _)

omit [Fintype E] [DecidableEq E] in
/-- The stream-key event of `dkgTsigGame` is at most as likely as the one of `dkgTreeGame`. -/
theorem monitorErase : ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E),
    usedHitProb prims D (dkgTsigGame prims.hash circuits settings D runLimit K A) ≤
      usedHitProb prims D (World.dkgTreeGame prims.hash circuits settings D runLimit K A) :=
  fun D A => (usedHitProb_monitor_eq prims K circuits settings runLimit D A).le

end ThresholdLeanXmssSecurity.DkgSecurityProof
