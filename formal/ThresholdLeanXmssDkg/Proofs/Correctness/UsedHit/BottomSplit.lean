module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.PhaseSplitQ
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.JointSetup
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCut
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCosts

/-!
# The split of a bottom run at the end of its head

`bottomHeadSplit` proves `BottomHeadSplit`. The program of each operator is the head and then the
tail, and each honest head takes the rounds of the first ceremony. The first free work of each
tail is the start of its PRSS setup, whose calls commute with each free call of `jointKeyWorld`.
So the phase splits.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- `BottomHeadSplit`. -/
theorem bottomHeadSplit : BottomHeadSplit prims K circuits settings := by
  intro D net st fresh operators b w parameter hpar
  have hF := headRounds_add_le circuits settings parameter b
  have hfuel : CheckTiming.firstRounds circuits settings parameter (.bottom b) +
      (treeFuel circuits settings - CheckTiming.firstRounds circuits settings parameter
        (.bottom b)) = treeFuel circuits settings := by omega
  have key := executePhase_bind_worldQ (impl := jointKeyWorld prims D false)
    (Q := SetupLocal prims) D
    ({ toNetAdversary := net, answer := fun _ l => l.elim } :
      HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) noFunctionality
    (fun t t' ht => jointKeyWorld_setupCommute prims D t t' ht)
    (CheckTiming.firstRounds circuits settings parameter (.bottom b))
    (treeFuel circuits settings - CheckTiming.firstRounds circuits settings parameter (.bottom b))
    st
    (fun i => headWith prims K circuits settings D (fresh 0) i (operators i) b)
    (fun i => tailWith prims K circuits settings D (fresh 1) i (operators i) b)
    (fun i x => advance_headWith_tail prims i (operators i) _)
    (fun i hi => timed_headWith prims K circuits settings parameter D (fresh 0) i (operators i) b
      (hpar i hi))
  simp only [hybridExecutePhase_real] at key
  rw [hfuel] at key
  have hprog : (fun i => slotProgram prims K circuits settings D fresh i (operators i)
      (.bottom b)) =
      fun i => headWith prims K circuits settings D (fresh 0) i (operators i) b >>=
        tailWith prims K circuits settings D (fresh 1) i (operators i) b :=
    funext fun i => slotProgram_bottom_cut prims K circuits settings D fresh i (operators i) b
  rw [hprog]
  exact key w

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
