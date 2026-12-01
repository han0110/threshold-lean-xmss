module

public import ThresholdLeanXmssDkg.Proofs.Reduction
public import ThresholdLeanXmssDkg.Proofs.Bounds

/-!
# Proofs: the joint budget of hash calls and round-2 requests

One budget `q` charges each hash call and each round-2 request together.
An adversary with a joint budget `q` gives a forger with a joint budget `q + dkgOverhead`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- A query of the forger of the real game that the joint budget charges.

It is a hash call or a round-2 request. -/
def IsForgeCharged (hs : OracleSpec ι) (C : Committee) (σ : Type) :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inl (.inr _) => True
  | .inr (.inl (.round2 ..)) => True
  | _ => False

/-- A query of a forger of the signing game that the joint budget charges. -/
def IsAdversaryCharged (hs : OracleSpec ι) (C : Committee) :
    ((unifSpec + hs) + Tsig.OperatorSpec C).Domain → Prop
  | .inl (.inr _) => True
  | .inr (.round2 ..) => True
  | _ => False

instance {σ : Type} : DecidablePred (IsForgeCharged hs C σ) := by
  rintro ((_ | _) | ((_ | _ | _ | _) | _)) <;> simp only [IsForgeCharged] <;> infer_instance

instance : DecidablePred (IsAdversaryCharged hs C) := by
  rintro ((_ | _) | (_ | _ | _ | _)) <;> simp only [IsAdversaryCharged] <;> infer_instance

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The joint budget `q` of an adversary.

The bounds on the hash calls of its start and of each round and on the charged queries of its
forger hold on every path, and their worst-case sum is at most `q`. -/
def JointBounded (A : Adversary hs C E) (q : ℕ) : Prop :=
  ∃ start step forge : ℕ, start + gameRounds circuits settings runLimit * step + forge ≤ q ∧
    IsQueryBoundP A.net.start (IsNetHash hs) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step) ∧
    (∀ out, IsQueryBoundP (A.forge out) (IsForgeCharged hs C A.net.State) forge)

/-- A translation of adversaries of another game keeps the joint budget.

`OtherBounded` is the budget of that game, and each of its adversaries maps to `translate` of
it. -/
def TranslationKeepsBudget {OtherAdversary : Type} (OtherBounded : OtherAdversary → ℕ → Prop)
    (translate : OtherAdversary → Adversary hs C E) : Prop :=
  ∀ A q, OtherBounded A q → JointBounded circuits settings runLimit (translate A) q

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (K : Constants C E)

/-- The joint cost of the forger of world `w`, on each path.
For `A` of joint budget `q`, the forger makes at most `q + dkgOverhead` charged queries.
A leanVM adversary maps to `A` round for round, an `H` call to a hash call, a request to itself,
and a `PRG` call on `key` to a hash call on `streamKeyInput key` and one AES-128 call. -/
def JointCostPreserved (w : ForgerWorld hs C) : Prop :=
  C.n ≤ 32 → 0 < settings.batchSize →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), JointBounded circuits settings runLimit A q
        →
      ∀ out, IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
        (IsAdversaryCharged HashSpec C) (q + dkgOverhead runLimit C)

end ThresholdLeanXmss.Dkg
