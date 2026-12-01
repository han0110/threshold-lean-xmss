module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Accepts
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Move

/-!
# `TableHop` from the rest after the move of the dealer

`DealerFirstForger` states that `dealerFirstGame` wins at most as often as `forgerWorldGame`, for a
positive run limit. Both games sample the keys of the dealer and compute its top tree first.
`tableHop_of_dealerFirstForger` gives `TableHop` from it. At the run limit 0 `dealtGame` never wins.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- At the run limit 0 `dealtGame` never wins. -/
theorem streamAccepts_dealtGame_zero [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (prims : Primitives hs C) (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    streamAccepts prims D (dealtGame prims K circuits settings 0 m D A) = 0 := by
  have e : dealtGame prims K circuits settings 0 m D A = (fun _ => false) <$>
      (worldSeedGen prims D A.net >>= fun r =>
        voteRound worldRoles D A.net r.1 fun i => ((r.2.2.2.2 i).map fun _ => r.2.2.2.1 i).map
          fun k => prims.hash.voteSeed k.publicParam) := by
    unfold dealtGame dealtRun secRest
    simp only [map_bind]
    refine bind_congr fun r => ?_
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      pure_bind, bind_assoc, map_bind]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun v => ?_
    have hf : List.find? (fun _ : C.Party => false) C.parties = none := by
      simp [List.find?_eq_none]
    simp [secRuns, secSigning, topHolder, startState, votedStart, hf]
  rw [e]
  unfold streamAccepts
  rw [ENNReal.toReal_eq_zero_iff]
  left
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_
  rw [simulateQ_map, StateT.run_map, support_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  simp

variable (Th : HashInput → HashOutput) (aes : Aes)

/-- `dealerFirstGame` wins at most as often as `forgerWorldGame` in the typed world, for a positive
run limit. -/
def DealerFirstForger : Prop :=
  0 < runLimit → ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
    streamAccepts (Primitives.typed Th aes) D
        (dealerFirstGame (Primitives.typed Th aes) K circuits settings runLimit D A.liftStreams) ≤
      streamAccepts (Primitives.typed Th aes) D
        (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A)

/-- `DealerFirst` from `DealerFirstForger`. -/
theorem dealerFirst_of_forger (h : DealerFirstForger K circuits settings runLimit Th aes) :
    DealerFirst Th aes K circuits settings runLimit := fun D A => by
  rcases Nat.eq_zero_or_pos runLimit with h0 | hrun
  · subst h0
    rw [streamAccepts_dealtGame_zero]
    exact ENNReal.toReal_nonneg
  · rw [dealerFirst_eq (Primitives.typed Th aes) K circuits settings runLimit hrun D A.liftStreams]
    exact h hrun D A

/-- The table hop of the typed world from `DealerFirstForger`. -/
theorem tableHop_of_dealerFirstForger (h : DealerFirstForger K circuits settings runLimit Th aes) :
    ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
      streamAccepts (Primitives.typed Th aes) D (dealtGame (Primitives.typed Th aes) K circuits
          settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal :=
  tableHop_of_dealerFirst Th aes K circuits settings runLimit
    (dealerFirst_of_forger K circuits settings runLimit Th aes h)

end ThresholdLeanXmssSecurity.DkgSecurityProof
