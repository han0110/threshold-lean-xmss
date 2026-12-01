module

public import ThresholdLeanXmssDkg.Proofs.Base.RandomOracle

/-!
# Proofs: the counted calls of a local computation

The calls of a local computation that the budget counts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

attribute [local instance] Classical.propDecidable

/-- The calls of a local computation that the budget counts, namely the random-oracle inputs of `H`
and `PRG`. -/
def Primitives.Counted (prims : Primitives hs C) : (LocalSpec hs C).Domain → Prop
  | .inr (.inl t) => (prims.fixed t).isNone
  | .inr (.inr _) => True
  | .inl _ => False

/-- The ideal execution of `F` with the simulator `Sim`.
The functionality runs on the free copy. -/
def idealExecution {κ : Type} {S : OracleSpec κ} {I O L R σ : Type}
    (lift : ∀ {β : Type}, OracleComp S β → OracleComp (WorldSpec (RoSpec hs C)) β)
    (D : C.Coalition) (F : Functionality (RoSpec hs C) C I O L R) (Sim : Simulator S L R σ)
    (x : C.Party → I) : OracleComp (WorldSpec (RoSpec hs C)) (σ × (C.Party → Option O)) := do
  let state ← lift Sim.start
  let impl : QueryImpl (LocalSpec hs C + (L →ₒ R))
      (StateT Sim.State (OracleComp (WorldSpec (RoSpec hs C)))) :=
    QueryImpl.add ((fun (t : (LocalSpec hs C).Domain) =>
      (StateT.lift (free (hs := RoSpec hs C) (OracleComp.lift (OracleSpec.query t))) :
        StateT Sim.State _ _)) :
        QueryImpl (LocalSpec hs C) (StateT Sim.State (OracleComp (WorldSpec (RoSpec hs C)))))
    ((fun (l : L) => (StateT.mk fun st => do
      let (st, r) ← lift (Sim.answer st l)
      pure (r, st) : StateT Sim.State (OracleComp (WorldSpec (RoSpec hs C))) R)) :
        QueryImpl (L →ₒ R) (StateT Sim.State (OracleComp (WorldSpec (RoSpec hs C)))))
  let (outputs, state) ←
    (simulateQ impl (F.run D fun i => if i ∈ D.1 then none else some (x i))).run state
  pure (← lift (Sim.output state), outputs)

end ThresholdLeanXmss.Dkg
