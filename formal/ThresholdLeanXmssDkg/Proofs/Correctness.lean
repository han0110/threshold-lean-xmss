module

public import ThresholdLeanXmssDkg.Proofs.Bounds
public import ThresholdLeanXmssDkg.Proofs.Streams

/-!
# Proofs: correctness of the DKG with unanimous abort

The tests see the seeds and the tree outputs before their vote, and the kept outputs after it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

variable {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- Correctness of the DKG with unanimous abort, for at most 32 operators, with the hash calls
`hash` and the hash oracles lazy from `cache`.
Inconsistent honest seeds or a wrong honest tree output before its vote, or a split after a
vote, occur with probability at most `dkgCorrectnessError` plus the PRF advantage. -/
def Correctness (hash : Hash C (OracleComp (unifSpec + hs))) (cache : hs.QueryCache) : Prop :=
  C.n ≤ 32 → 0 < settings.batchSize → 0 < runLimit →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), HashBounded circuits settings runLimit A q →
      accepts cache (dkgTreeGame hash circuits settings D runLimit K A) ≤
        dkgCorrectnessError (E := E) circuits settings runLimit C q +
          streamAdvantage aes hash cache D fun h => dkgTreeGame h circuits settings D runLimit K
              A.liftStreams

/-- The statement of `dkgCorrectness`, on the byte oracle of EthLib from the table of `Th`. -/
def DkgCorrectnessStatement : Prop :=
  CircuitsCompute C circuits Th → Correctness aes K circuits settings runLimit (romHash C aes)
      (thCache Th)

/-- The same claim with the setup hashes on the typed oracle. -/
def TypedCorrectnessStatement : Prop :=
  CircuitsCompute C circuits Th → Correctness aes K circuits settings runLimit (typedHash C aes)
      (typedCache Th)

end ThresholdLeanXmss.Dkg
