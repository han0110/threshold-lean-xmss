module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.General
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.SetupEmulation

/-!
# The real end of the seed generation claim

`seedRealGeneral` proves `SeedRealGeneral`.
The real seed generation with `tableNet` is the one with `net`, with the table merged into the
cache.
A rest with no programming query on `tableWorld` is the same rest in `streamWorld` on the merged
cache, so it gives the same blind view.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open SeedPartition SeedEmulation
open ThresholdLeanXmssSecurity.DkgCorrectnessProof (StreamState)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned (isPrivate)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## A run along a map of states -/

/-- A map of states that each allowed query respects is respected by each program with only allowed
queries. -/
theorem run_simulateQ_stateMap {ι : Type} {spec : OracleSpec ι} {σ τ : Type}
    (impl₁ : QueryImpl spec (StateT σ ProbComp)) (impl₂ : QueryImpl spec (StateT τ ProbComp))
        (f : σ → τ)
    (P : ι → Prop) (h : ∀ t, P t → ∀ s, (impl₂ t).run (f s) = (fun z => (z.1, f z.2)) <$>
        (impl₁ t).run s)
    {α : Type} (oa : OracleComp spec α) (hoa : AllQueriesSatisfy oa P) (s : σ) :
    (simulateQ impl₂ oa).run (f s) = (fun z => (z.1, f z.2)) <$> (simulateQ impl₁ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self]
    rw [h t hoa.1 s, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ (hoa.2 _) z.2

/-! ## One local call with the private table -/

/-- One local call on the merged cache is the call under the private table over the local oracles on
the outer cache. -/
theorem local_coupling (Q : ι → Bool) (prims : Primitives hs C) (u : (LocalSpec hs C).Domain)
    (S T : hs.QueryCache) :
    (prims.localAnswer u).run (merge Q S T) =
      (fun z => (z.1.1, merge Q z.2 z.1.2)) <$> (simulateQ (prims.localAnswer)
          ((DkgCorrectnessProof.Partitioned.tableLocal prims Q u).run T)).run S := by
  by_cases hu : isPrivate prims Q u = true
  · have e : (DkgCorrectnessProof.Partitioned.tableLocal prims Q u).run T = liftComp
      ((prims.localAnswer u).run T)
      (LocalSpec hs C) := by
      simp [DkgCorrectnessProof.Partitioned.tableLocal, hu]
    rw [e, simulateQ_local_sample_seedGensecurity, StateT.run_lift, localAnswer_right Q prims u hu
        S T, map_bind]
    simp only [pure_bind, map_eq_bind_pure_comp]
    rfl
  · have hf : isPrivate prims Q u = false := by simpa using hu
    have e : (DkgCorrectnessProof.Partitioned.tableLocal prims Q u).run T =
        OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) u) >>= fun a => pure (a, T) := by
      simp only [DkgCorrectnessProof.Partitioned.tableLocal, hf, Bool.false_eq_true, ite_false]
      rw [StateT.run_monadLift, monadLift_self]
    rw [e, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, localAnswer_left Q prims u hf S T]
    simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
        Function.comp_def, pure_bind]

/-! ## The rest on the private table -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The blind view does not see the class cells. -/
theorem blind_merge (S T : hs.QueryCache) (H : HiddenCache C) :
    blind prims (merge (seedGenOutside prims) S T, H) = blind prims (T, H) := by
  refine Prod.ext ?_ rfl
  refine QueryCache.ext fun q => ?_
  by_cases hq : IsSeedGenCell prims q
  · simp [blind, eraseSeedGen, hq]
  · simp [blind, eraseSeedGen, merge, seedGenOutside, hq]

/-- The handler of a rest on the private table over the local oracles of the world. -/
abbrev tableRun (prims : Primitives hs C) (D : C.Coalition) :
    QueryImpl (PeekSpec hs C) (StateT (StreamState hs C × hs.QueryCache) ProbComp) :=
  fuse (withPeek prims (tableWorld prims D) id) (prims.localAnswer)

/-- The merged state of a rest on the private table. -/
def mergedState (prims : Primitives hs C) (w : StreamState hs C × hs.QueryCache) :
    StreamState hs C :=
    (merge (seedGenOutside prims) w.2 w.1.1, w.1.2)

theorem local_step (prims : Primitives hs C) (u : (LocalSpec hs C).Domain) (S T : hs.QueryCache)
    (H : HiddenCache C) :
    (onHash (prims.localAnswer u)).run (merge (seedGenOutside prims) S T, H) =
      (fun z => (z.1, merge (seedGenOutside prims) z.2.2 z.2.1.1, z.2.1.2)) <$> (fun r =>
          (r.1.1, r.1.2, r.2)) <$>
        (simulateQ (prims.localAnswer)
          ((fun r => (r.1, r.2, H)) <$> (DkgCorrectnessProof.Partitioned.tableLocal prims
              (seedGenOutside prims) u).run T)).run
              S := by
  simp only [onHash, StateT.run_mk, local_coupling, simulateQ_map, StateT.run_map, Functor.map_map]

theorem tableRun_step (prims : Primitives hs C) (D : C.Coalition) (t : (PeekSpec hs C).Domain)
    (ht : ¬ PeekProgramQuery t)
    (w : StreamState hs C × hs.QueryCache) :
    (withPeek prims (streamWorld prims D) id t).run (mergedState prims w) =
      (fun z => (z.1, mergedState prims z.2)) <$> (tableRun prims D t).run w := by
  obtain ⟨⟨T, H⟩, S⟩ := w
  rcases t with ((((n | q | x) | p) | (n | q | x)) | u)
  all_goals simp only [withPeek, tableRun, fuse, tableWorld, streamWorld, mergedState,
      StateT.run_mk,
    QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, tableLocal_eq]
  · exact local_step prims (.inl n) S T H
  · exact local_step prims (.inr (.inl q)) S T H
  · exact local_step prims (.inr (.inr x)) S T H
  · exact (ht trivial).elim
  · exact local_step prims (.inl n) S T H
  · exact local_step prims (.inr (.inl q)) S T H
  · split_ifs with hx
    · simp only [StateT.run_mk, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure,
        StateT.run_bind,
        StateT.run_pure, simulateQ_local_sample_seedGensecurity, StateT.run_lift, bind_assoc,
            pure_bind,
        Function.comp_def]
    · simp only [StateT.run_mk]
      exact local_step prims (.inr (.inr x)) S T H
  · simp [blind_merge]

/-- A rest with no programming query on the private table, run on the counted copy of the world, is
the same rest in `streamWorld` on the merged cache. -/
theorem rest_split (prims : Primitives hs C) (D : C.Coalition) {β : Type} (rest : OracleComp
    (PeekSpec hs C) β)
    (hrest : AllQueriesSatisfy rest fun t => ¬ PeekProgramQuery t) (S T : hs.QueryCache)
        (H : HiddenCache C) :
    (simulateQ (withPeek prims (streamWorld prims D) id) rest).run (merge
        (seedGenOutside prims) S T, H) =
      (fun z => (z.1.1, (merge (seedGenOutside prims) z.2 z.1.2.1, z.1.2.2))) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary
          ((simulateQ (withPeek prims (tableWorld prims D) id) rest).run (T, H)))).run S := by
  rw [SeedHitProof.simulateQ_adversary_split]
  have e : ((fun t => prims.worldAnswer (.inl (.inl t))) : QueryImpl (LocalSpec hs C)
      (StateT hs.QueryCache ProbComp)) =
      prims.localAnswer := rfl
  rw [e, run_simulateQ_fuse, Functor.map_map]
  exact run_simulateQ_stateMap (tableRun prims D) _ (mergedState prims) _
      (tableRun_step prims D) rest hrest ((T, H), S)

/-! ## The real end -/

theorem seedRealGeneral (prims : Primitives hs C) [Field E] [Algebra Bit E] : SeedRealGeneral
    (C := C) (E := E) prims := by
  intro D net β rest hrest
  have hR := realExecution_coupling prims D net ∅ ∅
  rw [merge_empty] at hR
  rw [hR, bind_map_left]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [rest_split prims D _ (hrest _ _), Functor.map_map, adversary_map, simulateQ_map,
      StateT.run_map]
  rfl

end ThresholdLeanXmssSecurity.DkgSecurityProof
