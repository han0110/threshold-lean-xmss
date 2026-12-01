module

public import ThresholdLeanXmssDkg.Proofs.World.Bridge

/-! # Query budgets with unit cost on a predicate -/

@[expose] public section

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg

namespace ThresholdLeanXmssSecurity.SigningStronglyUnforgeable

/-- A count by a predicate is a cost of one for each counted query. -/
theorem isQueryBoundP_iff_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ) :
    IsQueryBoundP oa p n ↔ QueryCostAtMost oa (fun t => if p t then 1 else 0) n :=
  (queryCostAtMost_ite_iff oa p n).symm

end ThresholdLeanXmssSecurity.SigningStronglyUnforgeable
