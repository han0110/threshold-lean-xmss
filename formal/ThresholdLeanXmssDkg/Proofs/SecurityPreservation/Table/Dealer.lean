module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Steps
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.SetupFrame
public import ThresholdLeanXmssDkg.Proofs.Mpc.PhaseSplit

/-!
# The dealer commutes with the world

A `WorldSafe` query commutes in `streamWorld` with each query that programs no cell off the setup
cells (`commutes_worldSafe`). So a computation of the dealer commutes with each such computation
(`worldRun_safe_swap`), as lazy sampling.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-- Two simulations commute when each call of the first satisfies `P`, each call of the second
satisfies `P'`, and two such calls commute. -/
theorem commutes_simulateQ_PQ {κ σ : Type} {spec : OracleSpec κ}
    (I : QueryImpl spec (StateT σ ProbComp)) (P P' : κ → Prop)
    (hI : ∀ t t', P t → P' t' → Commutes (I t) (I t')) {α β : Type} (oa : OracleComp spec α)
    (hoa : AllQueriesSatisfy oa P) (ob : OracleComp spec β) (hob : AllQueriesSatisfy ob P') :
    Commutes (simulateQ I oa) (simulateQ I ob) := by
  have hquery : ∀ t, P t → ∀ {β : Type} (ob : OracleComp spec β), AllQueriesSatisfy ob P' →
      Commutes (I t) (simulateQ I ob) := by
    intro t ht β ob hob
    induction ob using OracleComp.inductionOn with
    | pure b => rw [simulateQ_pure]; exact commutes_pure (I t) b
    | query_bind t' k ih =>
        rw [allQueriesSatisfy_query_bind_iff] at hob
        rw [simulateQ_bind, simulateQ_query]
        exact ((hI t t' ht hob.1).map_right _).bind_right fun u => ih u (hob.2 u)
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact (commutes_pure (simulateQ I ob) a).symm
  | query_bind t k ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hoa
      rw [simulateQ_bind, simulateQ_query]
      exact ((hquery t hoa.1 ob hob).map_left _).bind_left fun u => ih u (hoa.2 u)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- A query of `H` and a programming query of another cell commute. -/
theorem commutes_hash_program {c c' : ι} (hne : c ≠ c') (value : hs.Range c') :
    Commutes (prims.hashAnswer c) (Dkg.programAnswer prims.fixed ⟨c', value⟩) := fun s => by
  simp only [Primitives.hashAnswer, Dkg.hashAnswer]
  rcases hf : prims.fixed c with _ | u
  · simp only [randomOracle.apply_eq, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc]
    by_cases hp : (prims.fixed c').isSome ∨ (s c').isSome
    · rcases hs : s c with _ | u
      · simp [hp, hs, StateT.run_bind, StateT.run_modifyGet,
          QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)]
      · simp [hp, hs]
    · rcases hs : s c with _ | u
      · simp [hp, hs, StateT.run_bind, StateT.run_modifyGet, StateT.run_set,
          QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)]
        simp only [QueryCache.cacheQuery_comm s hne, EvalDistEq.refl]
      · simp [hp, hs, StateT.run_set, QueryCache.cacheQuery_of_ne _ _ hne]
  · exact (commutes_pure _ _).symm s

/-- A query that programs no cell off the setup cells. -/
def NoOuterProgram : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inr ⟨.inl c, _⟩) => isSetupCell prims c = true
  | _ => True

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of `PRG` is a `SetupOnly` call. -/
theorem setupOnly_prg (x : PrgInput C) : SetupOnly prims (.inr (.inr x)) := by
  simp only [SetupOnly, DkgCorrectnessProof.Partitioned.isPrivate, isSetupCell, decide_eq_true_eq]
  exact ⟨_, rfl⟩

/-- A local query off the setup domains commutes in `streamWorld` with each query that programs no
cell off the setup cells. -/
theorem commutes_localSafe (D : C.Coalition) {t : (LocalSpec hs C).Domain}
    (ht : ¬ SetupOnly prims t) {t' : (WorldSpec (RoSpec hs C)).Domain}
    (ht' : NoOuterProgram prims t') :
    Commutes (onHash (C := C) (prims.localAnswer t)) (streamWorld prims D t') := by
  have hatom : StreamAtom (onHash (C := C) (prims.localAnswer t)) :=
    Or.inl ⟨_, isAtom_localAnswer prims t, rfl⟩
  rcases t' with (t' | ⟨c' | x', value⟩) | t'
  · exact commutes_of_streamAtom hatom (Or.inl ⟨_, isAtom_localAnswer prims t', rfl⟩)
  · change Commutes _ (onHash (Dkg.programAnswer prims.fixed ⟨c', value⟩))
    refine commutes_onHash ?_
    rcases t with n | c | y
    · exact ThresholdLeanXmssSecurity.commutes_private_stateT _ _
    · have hc : isSetupCell prims c = false := by
        simpa [SetupOnly, DkgCorrectnessProof.Partitioned.isPrivate] using ht
      have hne : c ≠ c' := fun e => by
        have h' : isSetupCell prims c' = true := ht'
        rw [← e, hc] at h'
        exact absurd h' (by simp)
      exact commutes_hash_program prims hne value
    · exact (ht (setupOnly_prg prims y)).elim
  · change Commutes _ (onHash (pure false))
    exact commutes_onHash (commutes_pure _ _)
  · exact commutes_of_streamAtom hatom (streamAtom_free prims D t')

/-- A `WorldSafe` query commutes in `streamWorld` with each query that programs no cell off the
setup cells. -/
theorem commutes_worldSafe (D : C.Coalition) {t t' : (WorldSpec (RoSpec hs C)).Domain}
    (ht : WorldSafe prims t) (ht' : NoOuterProgram prims t') :
    Commutes (streamWorld prims D t) (streamWorld prims D t') := by
  rcases t with (t | x) | (n | c | y)
  · exact commutes_localSafe prims D ht ht'
  · exact ht.elim
  · exact commutes_localSafe prims D (t := .inl n) ht ht'
  · exact commutes_localSafe prims D (t := .inr (.inl c)) ht ht'
  · exact (ht (setupOnly_prg prims y)).elim

/-- Lazy sampling with programming. A computation with only `WorldSafe` queries commutes in
`streamWorld` with a computation that programs no cell off the setup cells. -/
theorem worldRun_safe_swap (D : C.Coalition) {α β γ : Type}
    {x : OracleComp (WorldSpec (RoSpec hs C)) α} (hx : AllQueriesSatisfy x (WorldSafe prims))
    {y : OracleComp (WorldSpec (RoSpec hs C)) β} (hy : AllQueriesSatisfy y (NoOuterProgram prims))
    (k : α → β → OracleComp (WorldSpec (RoSpec hs C)) γ) :
    WorldRun (streamWorld prims D) (do let a ← x; let b ← y; k a b)
      (do let b ← y; let a ← x; k a b) := by
  intro s
  simp only [simulateQ_bind]
  exact (commutes_simulateQ_PQ (streamWorld prims D) (WorldSafe prims) (NoOuterProgram prims)
    (fun _ _ ht ht' => commutes_worldSafe prims D ht ht') x hx y hy).bind _ s

end ThresholdLeanXmssSecurity.DkgSecurityProof
