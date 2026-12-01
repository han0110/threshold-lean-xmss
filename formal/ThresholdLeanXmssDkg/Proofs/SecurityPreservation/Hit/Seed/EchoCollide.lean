module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoLocal

/-!
# Two cells of the lazy random oracle with equal values

`collidePot a b c` is `1` for equal seeds at the cells `a` and `b` of `c`, `0` for different
seeds, and `1 / 2^256` when a cell has no value. Each atom of the lazy random oracle keeps it in
expectation. So after a run of `compLocal` from a cache with no value at `a ≠ b`, the two cells
are equal with probability at most `1 / 2^256`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

variable (prims : Primitives hs C)

/-- The potential of a collision of the seeds at the cells of `a` and `b`. -/
def collidePot (a b : SetupQuery C) (c : hs.QueryCache) : ℝ≥0∞ :=
  match seedAt prims c a, seedAt prims c b with
  | some u, some v => if u = v then 1 else 0
  | _, _ => (Fintype.card Seed : ℝ≥0∞)⁻¹

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem collidePot_comm (a b : SetupQuery C) (c : hs.QueryCache) :
    collidePot prims a b c = collidePot prims b a c := by
  unfold collidePot
  rcases seedAt prims c a with _ | u <;> rcases seedAt prims c b with _ | v
  · rfl
  · rfl
  · rfl
  · by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem collidePot_of_eq (a b : SetupQuery C) {c c' : hs.QueryCache}
    (ha : c' (prims.setupCell a) = c (prims.setupCell a))
    (hb : c' (prims.setupCell b) = c (prims.setupCell b)) :
    collidePot prims a b c' = collidePot prims a b c := by
  unfold collidePot seedAt
  rw [ha, hb]

/-- A fresh value at the cell of `a` keeps the potential in expectation. -/
theorem wp_fresh_collidePot (a b : SetupQuery C) (hab : a ≠ b) (c : hs.QueryCache)
    (ha : c (prims.setupCell a) = none) :
    wp ($ᵗ hs.Range (prims.setupCell a))
      (fun u => collidePot prims a b (c.cacheQuery (prims.setupCell a) u)) ≤
        collidePot prims a b c := by
  have hne : prims.setupCell b ≠ prims.setupCell a := prims.setupCell_injective.ne (Ne.symm hab)
  have e : ∀ u, collidePot prims a b (c.cacheQuery (prims.setupCell a) u) =
      match seedAt prims c b with
      | some v => if prims.setupEquiv a u = v then 1 else 0
      | none => (Fintype.card Seed : ℝ≥0∞)⁻¹ := fun u => by
    unfold collidePot
    have h1 : seedAt prims (c.cacheQuery (prims.setupCell a) u) a = some
        (prims.setupEquiv a u) := by
      simp [seedAt, QueryCache.cacheQuery_self]
    have h2 : seedAt prims (c.cacheQuery (prims.setupCell a) u) b = seedAt prims c b := by
      simp only [seedAt, QueryCache.cacheQuery_of_ne _ _ hne]
    rw [h1, h2]
    generalize seedAt prims c b = o
    cases o <;> rfl
  have hc : collidePot prims a b c = (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
    have hn : seedAt prims c a = none := by simp only [seedAt, ha, Option.map_none]
    unfold collidePot
    rw [hn]
  simp only [e, hc]
  rcases seedAt prims c b with _ | v
  · exact (wp_const _ _).le
  · rw [← prEvent_eq_wp_indicator,
      SampleableType.prEvent_uniformSample_equiv (prims.setupEquiv a) (· = v),
      SampleableType.prEvent_uniformSample_eq_singleton]

/-- A call of the lazy random oracle keeps the potential in expectation. -/
theorem wp_randomOracle_collidePot (a b : SetupQuery C) (hab : a ≠ b) (x : ι) (c : hs.QueryCache) :
    wp ((hs.randomOracle x).run c) (fun z => collidePot prims a b z.2) ≤ collidePot prims a b c :=
        by
  rcases hx : c x with _ | v
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hx]
    simp only [wp_map]
    by_cases hxa : x = prims.setupCell a
    · subst hxa
      exact wp_fresh_collidePot prims a b hab c hx
    by_cases hxb : x = prims.setupCell b
    · subst hxb
      simp only [collidePot_comm prims a b]
      exact wp_fresh_collidePot prims b a (Ne.symm hab) c hx
    · refine (wp_mono _ fun u => le_of_eq ?_).trans_eq (wp_const _ _)
      exact collidePot_of_eq prims a b (QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxa))
        (QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxb))
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hx, wp_pure]

/-- An atom of the lazy random oracle keeps the potential in expectation. -/
theorem wp_isAtom_collidePot (a b : SetupQuery C) (hab : a ≠ b) {α : Type}
    {m : StateT hs.QueryCache ProbComp α} (hm : IsAtom m) (c : hs.QueryCache) :
    wp (m.run c) (fun z => collidePot prims a b z.2) ≤ collidePot prims a b c := by
  rcases hm with ⟨p, rfl⟩ | ⟨x, f, rfl⟩
  · rw [StateT.run_lift, wp_bind]
    simp only [wp_pure]
    exact (wp_const _ _).le
  · rw [StateT.run_map, wp_map]
    exact wp_randomOracle_collidePot prims a b hab x c

variable (D : C.Coalition) (parts : C.Party → Parts C) (seed : C.Term → Seed)

/-- After a run of `compLocal` from a cache with no value at the cell of `a`, with `a ≠ b`, the
seeds at the cells of `a` and `b` are one value with probability at most `1 / 2^256`. -/
theorem prEvent_collide_le {α : Type} (X : OracleComp (LocalSpec hs C) α) (a b : SetupQuery C)
    (hab : a ≠ b) (c : hs.QueryCache) (ha : c (prims.setupCell a) = none) :
    Pr{let z ← (simulateQ (compLocal prims D parts seed) X).run c}[
      seedAt prims z.2 a ≠ none ∧ seedAt prims z.2 a = seedAt prims z.2 b] ≤
      (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  rw [prEvent_eq_wp_indicator]
  have hc : collidePot prims a b c = (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
    have hn : seedAt prims c a = none := by simp only [seedAt, ha, Option.map_none]
    unfold collidePot
    rw [hn]
  refine le_trans (wp_mono _ fun z => ?_) ((wp_simulateQ_le (compLocal prims D parts seed)
    (fun _ => True) (collidePot prims a b)
    (fun t _ w => wp_isAtom_collidePot prims a b hab (isAtom_compLocal prims D parts seed t) w) X
    (allQueriesSatisfy_of_forall (fun _ => trivial) X) c).trans_eq hc)
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h1
    unfold collidePot
    rw [hu, ← h2, hu]
    simp
  · exact zero_le

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
