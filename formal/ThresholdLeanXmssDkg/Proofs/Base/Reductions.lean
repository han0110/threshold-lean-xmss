module

public import ThresholdLeanXmssDkg.Proofs.Base.Functionalities

/-!
# Proofs: the observed adversary

The log of the `H` calls of the adversary and the programming query of a simulator. The
execution lemmas of the proofs use them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-- The log of the `H` calls of the adversary, each with its answer. -/
abbrev CallLog (hs : OracleSpec ι) := List ((t : ι) × hs.Range t)

/-- A step of the adversary on the counted copy, with the log of its `H` calls. The simulator reads
each call of `A`, as with the local random oracle of CDG+18, Section 3 and Fig. 2(a). It is not the
`Observe` query of CDG+18, Fig. 10, which gives only the illegitimate calls to a global oracle. -/
def observe {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    OracleComp (WorldSpec (RoSpec hs C)) (α × CallLog hs) :=
  let impl : QueryImpl (LocalSpec hs C) (WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C)))) :=
    fun t => match t with
    | .inr (.inl q) => do
        let y ← liftM (worldRoles.adversary (OracleComp.lift (OracleSpec.query
          (spec := LocalSpec hs C) (.inr (.inl q)))))
        tell [⟨q, y⟩]
        pure y
    | t => liftM (worldRoles.adversary (OracleComp.lift (OracleSpec.query t)))
  (simulateQ impl oa).run

/-- The adversary under observation and the emulated honest operators on the free copy. -/
def observedRoles : Roles (RoSpec hs C) (WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C)))) :=
  ⟨fun oa => WriterT.mk (observe oa), fun oa => liftM (free oa)⟩

/-- A programming query of `H` on the counted copy. -/
def program (q : ι) (value : hs.Range q) : OracleComp (WorldSpec (RoSpec hs C)) Bool :=
  counted (OracleComp.lift (OracleSpec.query (spec := SimulatorSpec (RoSpec hs C))
    (.inr ⟨.inl q, value⟩)))

end ThresholdLeanXmss.Dkg
