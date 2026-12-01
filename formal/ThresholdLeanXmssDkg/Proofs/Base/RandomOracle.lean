module

public import ThresholdLeanXmssDkg.Proofs.Base.Reductions

/-!
# Proofs: the count of an execution

The bound on the counted queries of a run in the world.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec

/-- Every execution makes at most `q` counted queries. In an ideal run these are the calls of the
simulator, which runs the adversary, its programming queries, and the calls of the distinguisher. -/
def HasHashQueryBound {α : Type} (run : ProbComp (α × ℕ)) (q : ℕ) : Prop :=
  ∀ r ∈ support run, r.2 ≤ q

end ThresholdLeanXmss.Dkg
