module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Main
public import ThresholdLeanXmssDkg.Proofs.Mpc.BuildingBlocks

/-!
# The rounds of a batch that end

`liftComp_mapM_local` moves `liftComp` through `List.mapM`, and `ThresholdLeanXmssSecurity.exists_honest` gives an
honest operator.
A run of rounds in which every honest step is done stays as it is (`stages_executeRounds_done`,
`executeRounds_allDone`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]

theorem liftComp_mapM_local {α β : Type} (f : α → OracleComp (RoSpec hs C) β) :
    ∀ L : List α, liftComp (L.mapM f) (LocalSpec hs C) = L.mapM fun a => liftComp (f a)
        (LocalSpec hs C)
  | [] => by simp
  | a :: L => by
    simp only [List.mapM_cons, liftComp_bind, liftComp_pure]
    refine bind_congr fun b => ?_
    rw [← liftComp_mapM_local f L]

end ThresholdLeanXmssSecurity

end

noncomputable section

open OracleComp OracleSpec ThresholdLeanXmss

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]

theorem stages_sequenceFin_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} {n : ℕ}
    (f : Fin n → m β) (g : Fin n → β) (h : ∀ i, f i = pure (g i)) : OverPermutation.sequenceFin f =
        pure g := by
  rw [show f = fun i => pure (g i) from funext h]
  exact sequenceFin_pure g

section Abort

variable {E' Ia I O L R α : Type} (D : C.Coalition) (A : HybridAdversary (RoSpec hs C) C E' L R)
    (F : Functionality (RoSpec hs C) C I O L R)

theorem stages_executeRounds_done (fuel : ℕ) (st : A.State) (steps : C.Party → Step
    (RoSpec hs C) C E' (CallSpec I O) α)
    (h : ∀ i, steps i = .done none) :
    hybridExecuteRounds ThresholdLeanXmss.Dkg.publicRoles D A F fuel st steps = pure (st, fun _ => none) := by
  cases fuel with
  | zero => simp [hybridExecuteRounds, h, Step.output]
  | succ fuel =>
    rw [hybridExecuteRounds, ite_eq_left (fun i _ => by simp [h, Step.isDone])]
    simp [h, Step.output]

/-- Rounds from steps that are all done return their outputs, for each pair of roles. -/
theorem executeRounds_allDone {m : Type → Type} [Monad m] (Ro : Roles (RoSpec hs C) m) (fuel : ℕ)
    (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E' (CallSpec I O) α) (h : ∀ i, (steps i).isDone) :
    hybridExecuteRounds Ro D A F fuel st steps = pure (st, fun i => (steps i).output) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [hybridExecuteRounds, ite_eq_left (fun i _ => h i)]

theorem stages_executeRounds_allDone (fuel : ℕ) (st : A.State) (steps : C.Party → Step
    (RoSpec hs C) C E' (CallSpec I O) α)
    (h : ∀ i, (steps i).isDone) :
    hybridExecuteRounds ThresholdLeanXmss.Dkg.publicRoles D A F fuel st steps = pure (st, fun i => (steps i).output) :=
  executeRounds_allDone D A F ThresholdLeanXmss.Dkg.publicRoles fuel st steps h

end Abort

end ThresholdLeanXmssSecurity

end
