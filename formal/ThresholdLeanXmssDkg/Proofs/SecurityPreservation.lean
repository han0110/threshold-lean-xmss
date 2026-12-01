module

public import ThresholdLeanXmssDkg.Proofs.JointCost

/-!
# Proofs: security preservation of the DKG

The claim of Gurkan and others, Definition 8, for the static coalition `D`, with the named
forger `dkgReduction`, in the random-oracle model on bytes from the table of `Th`.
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

/-- Security preservation of the DKG (Gurkan and others, Definition 8) for a static coalition.
The forger of world `w` keeps the joint budget, `q + dkgOverhead` hashes and `r + (t - 1)` requests.
Under `step`, the win of `A` in `dkgGame` exceeds the win of the forger in `Tsig.game` by at most
`dkgError` plus the PRF advantage. -/
def SecurityPreservation (w : ForgerWorld hs C) (cache : hs.QueryCache) (step : Prop) : Prop :=
  JointCostPreserved circuits settings runLimit K w ∧
  (C.n ≤ 32 → 0 < settings.batchSize →
    ∀ (D : C.Coalition) (A : Adversary hs C E),
      (∀ q, HashBounded circuits settings runLimit A q →
        ∀ out, IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
          (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead runLimit C)) ∧
      (∀ r, RequestBounded A r →
        ∀ out, IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
          (Tsig.IsAdversaryRequest HashSpec C) (r + (C.t - 1))) ∧
      (step → ∀ q, HashBounded circuits settings runLimit A q →
        accepts cache (dkgGame w.hash circuits settings D runLimit K A) ≤
          (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
              (reductionIn w D K circuits settings runLimit A)).toReal +
            dkgError (E := E) circuits settings runLimit C q +
            streamAdvantage aes w.hash cache D
              fun h => dkgGame h circuits settings D runLimit K A.liftStreams))

/-- The statement of the theorem `dkgSecurityPreservation`, with the named forger `dkgReduction`.

It is on the byte oracle of EthLib from the table of `Th`.
The win bound has the hop `SharedStep` at its fixed error `privacyStepError` as its premise. -/
def DkgSecurityPreservationStatement (SharedStep : (Tree → ℕ → ℝ) → Prop) : Prop :=
  CircuitsCompute C circuits Th →
    SecurityPreservation aes Th K circuits settings runLimit (byteWorld aes) (thCache Th)
      (SharedStep (privacyStepError settings runLimit C))

/-- The same claim with the setup hashes on the typed oracle, and the forger `typedReduction`. -/
def TypedSecurityPreservationStatement (SharedStep : (Tree → ℕ → ℝ) → Prop) : Prop :=
  CircuitsCompute C circuits Th →
    SecurityPreservation aes Th K circuits settings runLimit (typedWorld aes) (typedCache Th)
      (SharedStep (privacyStepError settings runLimit C))

end ThresholdLeanXmss.Dkg
