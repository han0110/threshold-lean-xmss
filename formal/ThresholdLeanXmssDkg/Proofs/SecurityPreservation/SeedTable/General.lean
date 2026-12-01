module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Games
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Split
public import ThresholdLeanXmssDkg.Proofs.Mpc.PhaseSplit
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenSecurity

/-!
# The two ends of the seed generation claim, general over the rest

A rest is a program of the world with one more query, a read of the stream state.
The read gives the blind view of the state, with no cell of the class of the seed generation.
`SeedRealGeneral` and `SeedIdealGeneral` compare a rest on `tableWorld` with the same rest in
`streamWorld`, for a rest with no programming query.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The world with a read of the blind view -/

/-- The world with one read of the stream state. -/
abbrev PeekSpec (hs : OracleSpec ι) (C : Committee) :=
  WorldSpec (RoSpec hs C) + (Unit →ₒ StreamState hs C)

/-- A programming query of the world in `PeekSpec`. -/
def PeekProgramQuery : (PeekSpec hs C).Domain → Prop
  | .inl t => WorldProgramQuery t
  | .inr _ => False

/-- The cache with no cell of the class of the seed generation. -/
def eraseSeedGen (prims : Primitives hs C) (cache : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun q => if IsSeedGenCell prims q then none else cache q

/-- The stream state with no cell of the class of the seed generation. -/
def blind (prims : Primitives hs C) (w : StreamState hs C) : StreamState hs C :=
  (eraseSeedGen prims w.1, w.2)

/-- A handler of the world with the read of the blind view of its state. -/
def withPeek (prims : Primitives hs C) {W : Type} {M : Type → Type} [Monad M]
    (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C) :
    QueryImpl (PeekSpec hs C) (StateT W M) :=
  impl + ((fun _ => (fun w => blind prims (view w)) <$> get :
    QueryImpl (Unit →ₒ StreamState hs C) (StateT W M)))

/-- A handler of the world in a program with reads. Each query of the world is followed by a read,
and the state keeps the last read. -/
def peekHandler :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (StreamState hs C) (OracleComp (PeekSpec hs C))) :=
  fun t => StateT.mk fun _ => do
    let r ← OracleComp.lift (OracleSpec.query (spec := PeekSpec hs C) (.inl t))
    let w ← OracleComp.lift (OracleSpec.query (spec := PeekSpec hs C) (.inr ()))
    pure (r, w)

/-- A computation of the world on a state that is a read, as a program with reads. -/
def programOf {α : Type} (R : StateT (StreamState hs C) (OracleComp (PeekSpec hs C)) α) :
    OracleComp (PeekSpec hs C) α := do
  let w ← OracleComp.lift (OracleSpec.query (spec := PeekSpec hs C) (.inr ()))
  R.run' w

theorem allQueries_map {ι : Type} {spec : OracleSpec ι} {P : ι → Prop} {α β : Type} (f : α → β)
    {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P) : AllQueriesSatisfy (f <$> oa) P := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

/-- Two continuations with one probability of their events on each possible output of a draw give
one probability after the draw. -/
theorem prEvent_bind_congr_support {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] = Pr{let y ← g a}[q y]) :
    Pr{let y ← mx >>= f}[p y] = Pr{let y ← mx >>= g}[q y] :=
  le_antisymm (prEvent_bind_mono_of_forall_le_of_support mx f g p q fun a ha => (h a ha).le)
    (prEvent_bind_mono_of_forall_le_of_support mx g f q p fun a ha => (h a ha).ge)

/-! ## The general statements -/

/-- The real end of the seed generation claim, general over the rest. -/
def SeedRealGeneral (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (β : Type)
    (rest : net.State → (C.Party → Option (Tsig.Keys C)) → OracleComp (PeekSpec hs C) β),
    (∀ state keys, AllQueriesSatisfy (rest state keys) fun t => ¬ PeekProgramQuery t) →
    (simulateQ prims.worldAnswer (realExecution D (tableNet prims net) setupRounds
        (fun i (_ : Unit) =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
        (fun _ => ()) >>= fun r =>
          worldRoles.adversary ((simulateQ (withPeek prims (tableWorld prims D) id)
            (rest r.1.1 r.2)).run' (r.1.2, ∅)))).run' ∅ =ᵈ
      ((simulateQ (streamWorld prims D) (realExecution D net setupRounds
        (fun i (_ : Unit) =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
        (fun _ => ()))).run (∅, ∅) >>= fun r =>
          (simulateQ (withPeek prims (streamWorld prims D) id) (rest r.1.1 r.1.2)).run' r.2)

/-- The ideal end of the seed generation claim, general over the rest. An honest operator gets the
keys of the dealer when its emulated operator ends with keys. -/
def SeedIdealGeneral (prims : Primitives hs C) : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (β : Type)
    (rest : net.State → (C.Party → Option (Tsig.Keys C)) → OracleComp (PeekSpec hs C) β),
    (∀ state keys, AllQueriesSatisfy (rest state keys) fun t => ¬ PeekProgramQuery t) →
    (simulateQ prims.worldAnswer (idealExecution (fun oa => oa) D FseedGen
        (seedGenSimulator prims D (tableNet prims net)) (fun _ => ()) >>= fun r =>
          worldRoles.adversary ((simulateQ (withPeek prims (tableWorld prims D) id)
            (rest r.1.1 r.2)).run' (r.1.2, ∅)))).run' ∅ =ᵈ
      ((simulateQ (streamWorld prims D) (worldSeedGen prims D net)).run (∅, ∅) >>= fun r =>
          (simulateQ (withPeek prims (streamWorld prims D) id)
            (rest r.1.1 fun i => (r.1.2.2.2.2 i).map fun _ => r.1.2.2.2.1 i)).run' r.2)

end ThresholdLeanXmssSecurity.DkgSecurityProof
