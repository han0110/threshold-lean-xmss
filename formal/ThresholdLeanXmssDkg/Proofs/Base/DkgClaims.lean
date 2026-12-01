module

public import ThresholdLeanXmssDkg.Proofs.Base.SecureComputation

/-!
# The distinguisher, the valid inputs and the claims of the dealer

The distinguisher with its query bound, and the valid inputs of a check and of a batch.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section SecureComputation

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- A distinguisher reads the joint output of the adversary and the honest operators (GL05 and
Canetti 2000). Its oracle access is the random-oracle form of this model. -/
abbrev Distinguisher (hs : OracleSpec ι) (C : Committee) (σ O : Type) :=
  σ × (C.Party → Option O) → OracleComp (LocalSpec hs C) Bool

/-- A `q`-query adversary with its distinguisher, in the sense of BR93. For every answer of the
oracles, the start makes at most `start` counted calls, each round at most `step`, and the
distinguisher at most `final`, and a run of `fuel` steps stays within `q`. -/
def IsQueryBounded {O : Type} (A : NetAdversary (RoSpec hs C) C E)
    (Z : Distinguisher hs C A.State O) (fuel q : ℕ) : Prop :=
  ∃ start step final : ℕ, start + fuel * step + final ≤ q ∧
    IsQueryBoundP A.start prims.Counted start ∧
    (∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) ∧
    (∀ r, IsQueryBoundP (Z r) prims.Counted final)

/-- An execution followed by the distinguisher on the counted copy. -/
def distinguish {σ O : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) (σ × (C.Party → Option O)))
    (Z : Distinguisher hs C σ O) : OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  oa >>= fun r => (worldRoles (hs := RoSpec hs C)).adversary (Z r)

end SecureComputation

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E)

/-- The honest views of the tuples have the lengths `counts` and one mode for each tuple. For each
term, if its honest holders agree on the values of it that a corrupt operator fills, then they agree
on all its copies. So a term with no corrupt holder always agrees, and a term with a split copy has
a split value that a corrupt operator filled. -/
def TupleInputs (counts : List ℕ) (D : C.Coalition) (x : C.Party → List (Tuple C)) : Prop :=
  (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) ∧
  (∀ i j, i ∉ D.1 → j ∉ D.1 → (x i).map (·.mode) = (x j).map (·.mode)) ∧
  ∀ T, ConsistentAt D (fun i T => (x i).map fun τ => vector τ.count fun g =>
      if ∃ j ∈ D.1, filler K τ.mode T g = some j then τ.z T g else 0) T →
    ConsistentAt D (fun i T => (x i).map fun τ => (vector τ.count (τ.x T), vector τ.count (τ.y T),
      vector τ.count (τ.z T))) T

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The inputs of a batch have one sharing for each job. The terms of a job have one width at each
honest holder and are empty elsewhere. Every holder of each term agrees on it, the corrupt holders
included, as the inputs of a ceremony come from the seeds that the seed generation echo compares. -/
def MainInputs (jobs : List Circuit) (D : C.Coalition) (x : C.Party → List (C.Term → List Bit)) :
    Prop :=
  ∃ widths : List ℕ, widths.length = jobs.length ∧
    (∀ i, i ∉ D.1 → (x i).length = jobs.length ∧ ∀ k < jobs.length, ∀ T,
      ((((x i)[k]?).getD fun _ => []) T).length = if i ∈ C.holders T then widths.getD k 0 else 0) ∧
    ∀ k : ℕ, Consistent noCoalition fun i T => (((x i)[k]?).getD fun _ => []) T

end ThresholdLeanXmss.Dkg
