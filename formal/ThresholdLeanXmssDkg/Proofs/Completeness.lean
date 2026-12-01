module

public import ThresholdLeanXmssDkg.Proofs.Bounds
public import VCVio.EvalDist.MeasureTVDist.Basic

/-!
# Proofs: completeness of the DKG

The honest run with no corrupt operator, against the dealer of the signing side.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The outputs of the honest run of bottom tree `b` with the hash oracles lazy from `cache`. -/
def honestOutputs (hash : Hash C (OracleComp (unifSpec + hs))) (cache : hs.QueryCache) (b : Fin
    (2 ^ LAYER_HEIGHT)) :
    ProbComp (SetupOutputs C) :=
  runIn (lazyFrom cache) (honestDkg (E := E) hash circuits settings runLimit K b)

/-- The outputs of the dealer and its bottom tree `b` with the hash oracles lazy from `cache`. -/
def dealerOutputs (hash : Hash C (OracleComp (unifSpec + hs))) (cache : hs.QueryCache) (b : Fin
    (2 ^ LAYER_HEIGHT)) :
    ProbComp (SetupOutputs C) :=
  runIn (lazyFrom cache) (dealerDkg hash.toHash b)

/-- Completeness of the DKG for at most 32 operators.
In the honest run, an operator lacks its keys, the top tree or bottom tree `b` with probability at
most `dkgAbortError`.
The outputs are within `dkgCompletenessError` of the dealer outputs in statistical distance. -/
def Completeness (hash : Hash C (OracleComp (unifSpec + hs))) (cache : hs.QueryCache) : Prop :=
  C.n ≤ 32 → 0 < settings.batchSize → 0 < runLimit →
    ∀ b : Fin (2 ^ LAYER_HEIGHT),
      (Pr{let r ← honestOutputs (E := E) K circuits settings runLimit hash cache b}[∃ i,
          (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none]).toReal ≤
          dkgAbortError (E := E) circuits settings C b ∧
        letI : MeasurableSpace (SetupOutputs C) := ⊤
        measureTVDist (honestOutputs (E := E) K circuits settings runLimit hash cache b)
            (dealerOutputs hash cache b) ≤
          dkgCompletenessError (E := E) circuits settings C b

/-- The statement of `dkgCompleteness`, on the byte oracle of EthLib from the table of `Th`. -/
def DkgCompletenessStatement : Prop :=
  CircuitsCompute C circuits Th → Completeness (E := E) K circuits settings runLimit
      (romHash C aes) (thCache Th)

/-- The same claim with the setup hashes on the typed oracle. -/
def TypedCompletenessStatement : Prop :=
  CircuitsCompute C circuits Th → Completeness (E := E) K circuits settings runLimit
      (typedHash C aes) (typedCache Th)

end ThresholdLeanXmss.Dkg
