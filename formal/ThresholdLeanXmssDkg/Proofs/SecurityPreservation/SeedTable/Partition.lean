module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Games
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Partition
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenSecurity
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedHit

/-!
# A private table for a set of cells

A cell predicate `Q` on the inputs of `H` splits the cache of the world. `tableLocal Q prims`
answers each call at a cell with `Q` from its own lazy table and forwards each other call. A world
computation with only `WorldSafe Q` queries touches only the outer cache, and a computation on the
counted copy equals its run with the private table merged into the cache.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedPartition

open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned (isPrivate)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (Q : ι → Bool) (prims : Primitives hs C)

/-- A query of the world that is no private call, no programming query of a cell with `Q` and no
free call of `PRG`. -/
def WorldSafe : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => isPrivate prims Q t = false
  | .inl (.inr x) => ∀ t, x.1 = .inl t → Q t = false
  | .inr (.inr (.inr _)) => False
  | .inr t => isPrivate prims Q t = false

/-- The cache with the cells with `Q` from `p` and the other cells from `s`. -/
def merge (s p : hs.QueryCache) : hs.QueryCache := QueryCache.ofFn fun q => if Q q then p q else s q

/-! ## The frame -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem merge_read_left {q : ι} (hq : Q q = false) (s p : hs.QueryCache) : merge Q s p q = s
    q := by
  simp [merge, hq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem merge_read_right {q : ι} (hq : Q q = true) (s p : hs.QueryCache) : merge Q s p q = p
    q := by
  simp [merge, hq]

omit [∀ t, SampleableType (hs.Range t)] in
theorem merge_write_left {q : ι} (hq : Q q = false) (s p : hs.QueryCache) (v : hs.Range q) :
    merge Q (s.cacheQuery q v) p = (merge Q s p).cacheQuery q v := by
  refine QueryCache.ext fun q' => ?_
  by_cases h : q' = q
  · subst h; simp [merge, hq]
  · by_cases h' : Q q' <;> simp [merge, h', QueryCache.cacheQuery_of_ne, h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem merge_write_right {q : ι} (hq : Q q = true) (s p : hs.QueryCache) (v : hs.Range q) :
    merge Q s (p.cacheQuery q v) = (merge Q s p).cacheQuery q v := by
  refine QueryCache.ext fun q' => ?_
  by_cases h : q' = q
  · subst h; simp [merge, hq]
  · by_cases h' : Q q' <;> simp [merge, h', QueryCache.cacheQuery_of_ne, h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem merge_empty : merge Q (∅ : hs.QueryCache) ∅ = ∅ := by
  refine QueryCache.ext fun q => ?_
  simp [merge]

/-- A local call that is not private reads and writes only the cells of `s`. -/
theorem localAnswer_left (prims : Primitives hs C) (t : (LocalSpec hs C).Domain)
    (ht : isPrivate prims Q t = false)
    (s p : hs.QueryCache) :
    (prims.localAnswer t).run (merge Q s p) =
      (fun z => (z.1, merge Q z.2 p)) <$> (prims.localAnswer t).run s := by
  rcases t with n | q | x
  · change (unifFwdImpl hs n).run (merge Q s p) =
      (fun z => (z.1, merge Q z.2 p)) <$> (unifFwdImpl hs n).run s
    simp [unifFwdImpl]
  · exact DkgCorrectnessProof.UsedHit.hashAnswer_map prims q (merge Q · p) s
      (merge_read_left Q ht s p)
      (merge_write_left Q ht s p)
  · change (prims.prgAnswer x).run (merge Q s p) = (fun z => (z.1, merge Q z.2 p)) <$>
      (prims.prgAnswer x).run s
    simp only [Primitives.prgAnswer, StateT.run_bind,
      DkgCorrectnessProof.UsedHit.hashAnswer_map prims _ (merge Q · p) s (merge_read_left Q ht s p)
        (merge_write_left Q ht s p),
      bind_map_left, map_bind, StateT.run_pure, map_pure]

/-- A private call reads and writes only the cells of `p`. -/
theorem localAnswer_right (prims : Primitives hs C) (t : (LocalSpec hs C).Domain)
    (ht : isPrivate prims Q t = true)
    (s p : hs.QueryCache) :
    (prims.localAnswer t).run (merge Q s p) =
      (fun z => (z.1, merge Q s z.2)) <$> (prims.localAnswer t).run p := by
  rcases t with n | q | x
  · exact absurd ht (by simp [isPrivate])
  · exact DkgCorrectnessProof.UsedHit.hashAnswer_map prims q (merge Q s ·) p
      (merge_read_right Q ht s p)
      (merge_write_right Q ht s p)
  · change (prims.prgAnswer x).run (merge Q s p) = (fun z => (z.1, merge Q s z.2)) <$>
      (prims.prgAnswer x).run p
    simp only [Primitives.prgAnswer, StateT.run_bind,
      DkgCorrectnessProof.UsedHit.hashAnswer_map prims _ (merge Q s ·) p (merge_read_right Q ht s p)
        (merge_write_right Q ht s p),
      bind_map_left, map_bind, StateT.run_pure, map_pure]

omit [∀ t, SampleableType (hs.Range t)] in
/-- A programming query of a cell outside `Q` reads and writes only the cells of `s`. -/
theorem programAnswer_left (x : (ProgramSpec (RoSpec hs C)).Domain)
    (hx : ∀ t, x.1 = .inl t → Q t = false) (s p : hs.QueryCache) :
    (prims.programAnswer x).run (merge Q s p) = (fun z => (z.1, merge Q z.2 p)) <$>
        (prims.programAnswer x).run s := by
  rcases x with ⟨t | y, u⟩
  swap
  · simp [Primitives.programAnswer]
  have hr : (merge Q s p).toFn t = s.toFn t := merge_read_left Q (hx t rfl) s p
  simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
    pure_bind]
  split_ifs with h1 h2 h2
  · simp
  · rw [hr] at h1
    exact absurd h1 h2
  · rw [hr] at h1
    exact absurd h2 h1
  · simp [merge_write_left Q (hx t rfl)]

/-- A step of `streamWorld` on a safe query from the merged cache is the step of the world on `s`,
and it keeps the cache of the hidden streams. -/
theorem streamWorld_frame (prims : Primitives hs C) (D : C.Coalition) (t : (WorldSpec
    (RoSpec hs C)).Domain) (ht : WorldSafe Q prims t)
    (s p : hs.QueryCache) (H : HiddenCache C) :
    (streamWorld prims D t).run (merge Q s p, H) =
      (fun z => (z.1, (merge Q z.2 p, H))) <$> (prims.worldAnswer t).run s := by
  rcases t with (t | x) | (n | q | x)
  · change (fun r => (r.1, (r.2, H))) <$> (prims.localAnswer t).run (merge Q s p) = _
    rw [localAnswer_left Q prims t ht s p, Functor.map_map]
    rfl
  · change (fun r => (r.1, (r.2, H))) <$> (prims.programAnswer x).run (merge Q s p) = _
    rw [programAnswer_left Q prims x ht s p, Functor.map_map]
    rfl
  · change (fun r => (r.1, (r.2, H))) <$> (prims.localAnswer (.inl n)).run (merge Q s p) = _
    rw [localAnswer_left Q prims (.inl n) ht s p, Functor.map_map]
    rfl
  · change (fun r => (r.1, (r.2, H))) <$> (prims.localAnswer (.inr (.inl q))).run (merge Q s p) = _
    rw [localAnswer_left Q prims (.inr (.inl q)) ht s p, Functor.map_map]
    rfl
  · exact ht.elim

/-- A world computation with only `WorldSafe Q` queries reads and writes only the cells of `s`. -/
theorem simulate_frame (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : AllQueriesSatisfy oa (WorldSafe Q prims)) (s p : hs.QueryCache) (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) oa).run (merge Q s p, H) =
      (fun z => (z.1, (merge Q z.2 p, H))) <$> (simulateQ (prims.worldAnswer) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self]
    rw [streamWorld_frame Q prims D t h.1 s p H, bind_map_left, map_bind]
    exact bind_congr fun z => ih _ (h.2 _) z.2

/-! ## One computation on the counted copy -/

/-- The run of one computation on the counted copy equals its run with the private table, with the
table merged into the cache. -/
theorem adversary_coupling (prims : Primitives hs C) (D : C.Coalition) {α : Type} (b : OracleComp
    (LocalSpec hs C) α)
    (s p : hs.QueryCache) (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) (worldRoles.adversary b)).run (merge Q s p, H) =
      (fun z => (z.1.1, (merge Q z.2 z.1.2, H))) <$>
        (simulateQ (prims.worldAnswer) (worldRoles.adversary ((simulateQ
            (DkgCorrectnessProof.Partitioned.tableLocal prims Q) b).run p))).run s := by
  rw [SeedHitProof.simulateQ_adversary_split, SeedHitProof.simulateQ_adversary_split]
  induction b using OracleComp.inductionOn generalizing s p with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases ht : isPrivate prims Q t = true
    · have e : (DkgCorrectnessProof.Partitioned.tableLocal prims Q t).run p = liftComp
        ((prims.localAnswer t).run p) (LocalSpec hs C) := by
        simp [DkgCorrectnessProof.Partitioned.tableLocal, ht]
      rw [e]
      change (fun r => (r.1, (r.2, H))) <$> (prims.localAnswer t).run (merge Q s p) >>= _ = _
      rw [localAnswer_right Q prims t ht s p, Functor.map_map, bind_map_left]
      change _ = _ <$> ((simulateQ (prims.localAnswer) (liftComp ((prims.localAnswer t).run p)
          (LocalSpec hs C))).run s
        >>= _)
      rw [simulateQ_local_sample_seedGensecurity, StateT.run_lift, bind_assoc, map_bind]
      simp only [pure_bind]
      exact bind_congr fun z => ih z.1 s z.2
    · have hf : isPrivate prims Q t = false := by simpa using ht
      have e : (DkgCorrectnessProof.Partitioned.tableLocal prims Q t).run p =
          OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun a => pure
              (a, p) := by
        simp only [DkgCorrectnessProof.Partitioned.tableLocal, hf, Bool.false_eq_true, ite_false]
        rw [StateT.run_monadLift, monadLift_self]
      rw [e, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc, map_bind]
      rw [streamWorld_frame Q prims D (.inl (.inl t)) hf s p H, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2 p

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedPartition
