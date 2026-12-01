module

public import ThresholdLeanXmssDkg.Proofs.Completeness.TreeFacts
public import ThresholdLeanXmssDkg.Proofs.Transport

/-!
# The completeness of the DKG from the hops

The claim on the typed oracle follows from the hops of the tree runs, `seedGenHop` and
`dealerAbort`, by the bridges of the world.
The claim on the byte oracle follows from it by `dkgCompleteness_of_typed`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

omit [DecidableEq E] in
/-- The completeness claim on the typed oracle from the hops of the tree runs. -/
theorem typedCompletenessStatement_of_hops (topRuns : TopRunsHop K circuits settings runLimit)
    (bottomRuns : BottomRunsHop K circuits settings runLimit) :
    TypedCompletenessStatement aes Th K circuits settings runLimit := by
  intro hcompute _ batch runs b
  obtain ⟨habort, hdist⟩ := dkgCompleteness_of_hops K circuits settings runLimit topRuns
    bottomRuns seedGenHop dealerAbort batch runs Th aes hcompute b
  have hh := (Primitives.typed (C := C) Th aes).fst_map_runWorld_honestDkg circuits settings
    runLimit K b
  have hd := (Primitives.typed (C := C) Th aes).fst_map_runWorld_dealerDkg b
  refine ⟨?_, ?_⟩
  · have e := prEvent_map ((Primitives.typed (C := C) Th aes).runWorld
      (World.honestDkg (Primitives.typed (C := C) Th aes).hash circuits settings runLimit K b))
      (fun r => r.1) (fun r : SetupOutputs C => ∃ i, (r i).1 = none ∨ (r i).2.1 = none ∨
        (r i).2.2 = none)
    rw [hh] at e
    exact (congrArg ENNReal.toReal e).trans_le habort
  · rw [hh, hd] at hdist
    exact hdist

omit [DecidableEq E] in
/-- The completeness claim on the byte oracle from the hops of the tree runs. -/
theorem dkgCompletenessStatement_of_hops (topRuns : TopRunsHop K circuits settings runLimit)
    (bottomRuns : BottomRunsHop K circuits settings runLimit) :
    DkgCompletenessStatement aes Th K circuits settings runLimit :=
  dkgCompleteness_of_typed (Th := Th) (htyped :=
    typedCompletenessStatement_of_hops aes Th K circuits settings runLimit
    topRuns bottomRuns)

omit [DecidableEq E] in
/-- The completeness claim on the byte oracle from the two facts of the tree runs: the bound of
the joint run of a tree, and an abort or the clear output in each honest run of a tree. -/
theorem dkgCompletenessStatement_of_trees
    (hjoint : ∀ (Th : HashInput → HashOutput) (aes : Aes),
      JointTreeBound (Primitives.typed (C := C) Th aes) K circuits settings)
    (hbound : ∀ (Th : HashInput → HashOutput) (aes : Aes), CircuitsCompute C circuits Th →
      RealTreeAbortBound (Primitives.typed (C := C) Th aes) K circuits settings) :
    DkgCompletenessStatement aes Th K circuits settings runLimit :=
  dkgCompletenessStatement_of_hops aes Th K circuits settings runLimit
    (topRunsHop_of_joint K circuits settings runLimit hjoint)
    (bottomRunsHop_of K circuits settings runLimit hjoint fun Th aes hc =>
      realTreeAbortOrCorrect_of_bound _ K circuits settings (fun _ _ => Sum.inl_ne_inr)
        (hbound Th aes hc))

end ThresholdLeanXmssSecurity.DkgCompletenessProof

namespace ThresholdLeanXmss.Dkg

open ThresholdLeanXmssSecurity.DkgCompletenessProof

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The completeness of the DKG on the byte oracle of EthLib from the table of `Th`. -/
theorem dkgCompleteness : DkgCompletenessStatement aes Th K circuits settings runLimit :=
  dkgCompletenessStatement_of_trees aes Th K circuits settings runLimit
    (fun _ _ => jointTreeBound _ K circuits settings)
    (fun Th aes hc => realTreeAbortBound_typed K circuits settings Th aes hc)

end ThresholdLeanXmss.Dkg
