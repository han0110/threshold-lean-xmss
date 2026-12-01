module

public import ThresholdLeanXmssDkg.Proofs.World.Bridge

/-!
# The adversary of the world under a handler

A handler of the world runs a step of the adversary on its counted copy of the local oracles.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg

noncomputable section

namespace ThresholdLeanXmssSecurity.SeedHitProof

variable {ι : Type} {hs : OracleSpec ι}

/-- A handler of the world runs a step of the adversary on the counted local oracles. -/
theorem simulateQ_adversary_split {σ α : Type} (W : QueryImpl (WorldSpec hs) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + hs) α) :
    simulateQ W (worldRoles.adversary oa) =
      simulateQ ((fun t => W (.inl (.inl t))) : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
        oa := by
  refine Eq.trans ?_ ((simulateQ_counted (fun t => W (.inl t)) (fun t => W (.inr t))
    (ofLocal oa)).trans ?_)
  · congr 1
    funext t
    rcases t with t | t <;> rfl
  · refine Eq.trans ?_ (simulateQ_ofLocal (fun t => W (.inl (.inl t)))
      (fun t => W (.inl (.inr t))) oa)
    congr 1
    funext t
    rcases t with t | t <;> rfl

end ThresholdLeanXmssSecurity.SeedHitProof
