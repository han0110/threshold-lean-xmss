module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Compare
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# The step to the comparison game up to a touch of a hidden cell

A touch is a counted call of `H` or a programming call at the cell of `hiddenInput parts T` of a
hidden term `T`. `flagWorld` is `loggedWorld` with a flag that records each touch.
`flagWorld` is `interWorld` on uniform seeds, and `interWorld` is dominated by `compWorld` until a
touch.
`SeedTouch` bounds a touch by `compCloseError C q`, and with `CompHit` it gives `HitSeed`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## Hidden cells -/

section Cells

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

/-- The cell of the derive input of a hidden term. -/
def HiddenCell (q : ι) : Prop := ∃ T, ¬ KnownTo D.1 T ∧ q = prims.setupCell (hiddenInput parts T)

omit [∀ t, SampleableType (hs.Range t)] in
theorem hiddenTermOf_some {q : ι} {T : C.Term} (h : hiddenTermOf prims D parts q = some T) :
    ¬ KnownTo D.1 T ∧ q = prims.setupCell (hiddenInput parts T) := by
  unfold hiddenTermOf at h
  split_ifs at h with hq
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hq

omit [∀ t, SampleableType (hs.Range t)] in
theorem hiddenTermOf_none {q : ι} (h : hiddenTermOf prims D parts q = none) :
    ¬ HiddenCell prims D parts q := by
  unfold hiddenTermOf at h
  split_ifs at h with hq
  exact hq

omit [∀ t, SampleableType (hs.Range t)] in
theorem hiddenCell_of_some {q : ι} {T : C.Term} (h : hiddenTermOf prims D parts q = some T) :
    HiddenCell prims D parts q :=
  ⟨T, hiddenTermOf_some prims D parts h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_streamKey (k : Seed) : ¬ HiddenCell prims D parts (prims.streamCell k) :=
  fun ⟨_, _, h⟩ => by
    have := prims.setupCell_injective h
    simp [hiddenInput] at this

/-- The value of a hidden cell that gives the seed `seed T` of its hidden term `T`. -/
def hiddenValue (seed : C.Term → Seed) {q : ι} {T : C.Term}
    (h : hiddenTermOf prims D parts q = some T) : hs.Range q :=
  cast (congrArg hs.Range (hiddenTermOf_cell prims h).symm)
    ((prims.setupEquiv (hiddenInput parts T)).symm (seed T))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem setupEquiv_cast_symm {L L' : SetupQuery C} (e : L' = L)
    (h : hs.Range (prims.setupCell L') = hs.Range (prims.setupCell L)) (x : Seed) :
    prims.setupEquiv L (cast h ((prims.setupEquiv L').symm x)) = x := by
  subst e
  simp

/-- The cache with no hidden cell. -/
def eraseHidden (c : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun q => if HiddenCell prims D parts q then none else c q

/-- The world state with no hidden cell. -/
def eraseLog (w : LogState hs C) : LogState hs C := ((eraseHidden prims D parts w.1.1, w.1.2), w.2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem eraseHidden_apply {c : hs.QueryCache} {q : ι} (hq : ¬ HiddenCell prims D parts q) :
    eraseHidden prims D parts c q = c q := by
  simp [eraseHidden, QueryCache.ofFn_apply, hq]

omit [∀ t, SampleableType (hs.Range t)] in
theorem eraseHidden_cacheQuery {c : hs.QueryCache} {q : ι} (hq : ¬ HiddenCell prims D parts q)
    (v : hs.Range q) :
    eraseHidden prims D parts (c.cacheQuery q v) =
      (eraseHidden prims D parts c).cacheQuery q v := by
  refine QueryCache.ext fun q' => ?_
  by_cases h : q' = q
  · subst h
    simp [eraseHidden, QueryCache.ofFn_apply, hq]
  · by_cases h' : HiddenCell prims D parts q'
    · simp [eraseHidden, QueryCache.ofFn_apply, h', h]
    · simp [eraseHidden, QueryCache.ofFn_apply, h', h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem eraseHidden_cacheQuery_hidden {c : hs.QueryCache} {q : ι} (hq : HiddenCell prims D parts q)
    (v : hs.Range q) :
    eraseHidden prims D parts (c.cacheQuery q v) = eraseHidden prims D parts c := by
  refine QueryCache.ext fun q' => ?_
  by_cases h' : HiddenCell prims D parts q'
  · simp [eraseHidden, QueryCache.ofFn_apply, h']
  · have h : q' ≠ q := fun e => h' (e ▸ hq)
    simp [eraseHidden, QueryCache.ofFn_apply, h', h]

/-- A counted call of `H` or a programming call at a hidden cell. -/
def Touch : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl (.inr (.inl q))) => HiddenCell prims D parts q
  | .inl (.inr ⟨.inl q, _⟩) => HiddenCell prims D parts q
  | _ => False

/-- A free call of `H` at a hidden cell. -/
def FreeHidden : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr (.inr (.inl q)) => HiddenCell prims D parts q
  | _ => False

end Cells

/-! ## The calls that ask no hidden cell -/

section Commute

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

theorem randomOracle_erase {q : ι} (hq : ¬ HiddenCell prims D parts q) (c : hs.QueryCache) :
    (hs.randomOracle q).run (eraseHidden prims D parts c) =
      (fun z => (z.1, eraseHidden prims D parts z.2)) <$> (hs.randomOracle q).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, eraseHidden_apply prims D parts hq]
  rcases c q with _ | u
  · simp only [map_bind, map_pure, eraseHidden_cacheQuery prims D parts hq]
  · simp

theorem randomOracle_keep {q : ι} (hq : ¬ HiddenCell prims D parts q) (c : hs.QueryCache) :
    ∀ z ∈ support ((hs.randomOracle q).run c), ∀ q', HiddenCell prims D parts q' →
      z.2 q' = c q' := by
  intro z hz q' hq'
  rw [randomOracle.run_eq] at hz
  have hne : q' ≠ q := fun e => hq (e ▸ hq')
  rcases hc : c q with _ | u <;> rw [hc] at hz
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ hne
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

theorem hashAnswer_erase {q : ι} (hq : ¬ HiddenCell prims D parts q) (c : hs.QueryCache) :
    (prims.hashAnswer q).run (eraseHidden prims D parts c) =
      (fun z => (z.1, eraseHidden prims D parts z.2)) <$> (prims.hashAnswer q).run c := by
  by_cases hf : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hf
    rw [hashAnswer_of_isFixed prims hu]
    simp
  · rw [hashAnswer_of_not_isFixed prims hf]
    exact randomOracle_erase prims D parts hq c

theorem hashAnswer_keep {q : ι} (hq : ¬ HiddenCell prims D parts q) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer q).run c), ∀ q', HiddenCell prims D parts q' →
      z.2 q' = c q' := by
  by_cases hf : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hf
    rw [hashAnswer_of_isFixed prims hu]
    intro z hz q' _
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  · rw [hashAnswer_of_not_isFixed prims hf]
    exact randomOracle_keep prims D parts hq c

/-- A local call that asks no hidden cell. -/
def LocalOff : (LocalSpec hs C).Domain → Prop
  | .inr (.inl q) => ¬ HiddenCell prims D parts q
  | _ => True

theorem localAnswer_erase (t : (LocalSpec hs C).Domain) (ht : LocalOff prims D parts t)
    (c : hs.QueryCache) :
    (prims.localAnswer t).run (eraseHidden prims D parts c) =
      (fun z => (z.1, eraseHidden prims D parts z.2)) <$> (prims.localAnswer t).run c := by
  rcases t with n | q | x
  · simp [Primitives.localAnswer, unifFwdImpl]
  · exact hashAnswer_erase prims D parts ht c
  · change (prims.prgAnswer x).run _ = _ <$> (prims.prgAnswer x).run _
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure]
    rw [hashAnswer_erase prims D parts (not_hiddenCell_streamKey prims D parts x.1.2)]
    simp only [bind_map_left, map_bind, map_pure]

theorem localAnswer_keep (t : (LocalSpec hs C).Domain) (ht : LocalOff prims D parts t)
    (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.localAnswer t).run c), ∀ q', HiddenCell prims D parts q' →
      z.2 q' = c q' := by
  rcases t with n | q | x
  · intro z hz q' _
    simp only [Primitives.localAnswer, QueryImpl.add_apply_inl, unifFwdImpl,
      QueryImpl.liftTarget_apply, StateT.run_monadLift, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · exact hashAnswer_keep prims D parts ht c
  · change ∀ z ∈ support ((prims.prgAnswer x).run c), _
    intro z hz q' hq'
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hashAnswer_keep prims D parts (not_hiddenCell_streamKey prims D parts x.1.2) c y hy q' hq'

/-- A call of the world that asks no hidden cell. -/
def WorldOff (t : (WorldSpec (RoSpec hs C)).Domain) : Prop :=
  ¬ Touch prims D parts t ∧ ¬ FreeHidden prims D parts t

theorem loggedWorld_erase (t : (WorldSpec (RoSpec hs C)).Domain) (ht : WorldOff prims D parts t)
    (w : LogState hs C) :
    (loggedWorld prims D t).run (eraseLog prims D parts w) =
      (fun z => (z.1, eraseLog prims D parts z.2)) <$> (loggedWorld prims D t).run w := by
  obtain ⟨⟨c, h⟩, log⟩ := w
  obtain ⟨ht₁, ht₂⟩ := ht
  have hloc : ∀ u : (LocalSpec hs C).Domain, LocalOff prims D parts u →
      (onHash (C := C) (prims.localAnswer u)).run (eraseHidden prims D parts c, h) =
        (fun z => (z.1, (eraseHidden prims D parts z.2.1, z.2.2))) <$>
          (onHash (C := C) (prims.localAnswer u)).run (c, h) :=
    fun u hu => by
      simp only [onHash, StateT.run_mk, localAnswer_erase prims D parts u hu c, Functor.map_map]
  simp only [loggedWorld, eraseLog, StateT.run_mk, Functor.map_map]
  rcases t with ((n | q | x) | ⟨q | x, u⟩) | (n | q | x)
  · simp only [streamWorld]; erw [hloc (.inl n) trivial]; simp only [Functor.map_map]; rfl
  · simp only [streamWorld]; erw [hloc (.inr (.inl q)) ht₁]; simp only [Functor.map_map]; rfl
  · simp only [streamWorld]; erw [hloc (.inr (.inr x)) trivial]; simp only [Functor.map_map]; rfl
  · simp only [streamWorld, onHash, StateT.run_mk, Functor.map_map]
    change (fun r => _) <$> (Dkg.programAnswer prims.fixed ⟨q, u⟩).run
      (eraseHidden prims D parts c) = _ <$> (Dkg.programAnswer prims.fixed ⟨q, u⟩).run c
    have hp : ¬ HiddenCell prims D parts q := ht₁
    unfold Dkg.programAnswer
    simp only [StateT.run_bind, StateT.run_get, pure_bind, eraseHidden_apply prims D parts hp]
    split_ifs
    · simp
    · simp [eraseHidden_cacheQuery prims D parts hp]
  · simp [streamWorld, onHash, Primitives.programAnswer]
  · simp only [streamWorld]; rw [hloc (.inl n) trivial]; simp [Functor.map_map]
  · simp only [streamWorld]; rw [hloc (.inr (.inl q)) ht₂]; simp [Functor.map_map]
  · simp only [streamWorld]
    split_ifs
    · simp [Functor.map_map]
    · rw [hloc (.inr (.inr x)) trivial]; simp [Functor.map_map]

theorem loggedWorld_keep (t : (WorldSpec (RoSpec hs C)).Domain) (ht : WorldOff prims D parts t)
    (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w), ∀ q, HiddenCell prims D parts q →
      z.2.1.1 q = w.1.1 q := by
  obtain ⟨⟨c, h⟩, log⟩ := w
  obtain ⟨ht₁, ht₂⟩ := ht
  have hloc : ∀ u : (LocalSpec hs C).Domain, LocalOff prims D parts u →
      ∀ z ∈ support ((onHash (C := C) (prims.localAnswer u)).run (c, h)), ∀ q,
        HiddenCell prims D parts q → z.2.1 q = c q :=
    fun u hu z hz q hq => by
      simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact localAnswer_keep prims D parts u hu c y hy q hq
  intro z hz q hq
  simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases t with ((n | q' | x) | ⟨q' | x, u⟩) | (n | q' | x)
  · exact hloc (.inl n) trivial y hy q hq
  · exact hloc (.inr (.inl q')) ht₁ y hy q hq
  · exact hloc (.inr (.inr x)) trivial y hy q hq
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    change y' ∈ support ((Dkg.programAnswer prims.fixed ⟨q', u⟩).run c) at hy'
    have hp : ¬ HiddenCell prims D parts q' := ht₁
    have hne : q ≠ q' := fun e => hp (e ▸ hq)
    unfold Dkg.programAnswer at hy'
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy'
    split_ifs at hy'
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy'
      subst hy'
      rfl
    · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hy'
      subst hy'
      exact QueryCache.cacheQuery_of_ne _ _ hne
  · change y ∈ support ((fun r => (r.1, r.2, h)) <$>
      (prims.programAnswer ⟨.inr x, u⟩).run c) at hy
    simp only [Primitives.programAnswer, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    rfl
  · exact hloc (.inl n) trivial y hy q hq
  · exact hloc (.inr (.inl q')) ht₂ y hy q hq
  · simp only [streamWorld] at hy
    split_ifs at hy
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hy
      obtain ⟨y', -, rfl⟩ := hy
      rfl
    · exact hloc (.inr (.inr x)) trivial y hy q hq

end Commute

/-! ## The flagged world and the world with the seeds -/

section Worlds

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

/-- `loggedWorld` with a flag that records each touch of a hidden cell. -/
def flagWorld : QueryImpl (WorldSpec (RoSpec hs C)) (StateT (LogState hs C × Bool) ProbComp) :=
  fun t => StateT.mk fun s =>
    (fun r => (r.1, (r.2, s.2 || decide (Touch prims D parts t)))) <$>
      (loggedWorld prims D t).run s.1

/-- `flagWorld` where a free call of `H` at an empty hidden cell writes the seed `seed T` of the
hidden term `T` of the cell. -/
def interWorld (seed : C.Term → Seed) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (LogState hs C × Bool) ProbComp) :=
  fun t => match t with
  | .inr (.inr (.inl q)) =>
      match h : hiddenTermOf prims D parts q with
      | some _ => StateT.mk fun s => match s.1.1.1 q with
          | some v => pure (v, s)
          | none => pure (hiddenValue prims D parts seed h,
              (((s.1.1.1.cacheQuery q (hiddenValue prims D parts seed h), s.1.1.2), s.1.2), s.2))
      | none => flagWorld prims D parts (.inr (.inr (.inl q)))
  | t => flagWorld prims D parts t

theorem flagWorld_run (t : (WorldSpec (RoSpec hs C)).Domain) (s : LogState hs C × Bool) :
    (flagWorld prims D parts t).run s =
      (fun r => (r.1, (r.2, s.2 || decide (Touch prims D parts t)))) <$>
        (loggedWorld prims D t).run s.1 := rfl

/-- The flag changes no law of the result and of the world state. -/
theorem flagWorld_proj {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (s : LogState hs C × Bool) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (flagWorld prims D parts) oa).run s =
      (simulateQ (loggedWorld prims D) oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, map_bind, OracleQuery.input_query,
      OracleQuery.cont_query, liftM, monadLift_self, flagWorld_run, bind_map_left]
    exact bind_congr fun r => ih _ (r.2, _)

/-- The free call of `H` at a hidden cell in `flagWorld`. -/
theorem flagWorld_freeHidden {q : ι} (hq : HiddenCell prims D parts q) (s : LogState hs C × Bool) :
    (flagWorld prims D parts (.inr (.inr (.inl q)))).run s =
      match s.1.1.1 q with
      | some v => pure (v, s)
      | none => ($ᵗ hs.Range q) >>= fun u =>
          pure (u, (((s.1.1.1.cacheQuery q u, s.1.1.2), s.1.2), s.2)) := by
  obtain ⟨⟨⟨c, h⟩, log⟩, b⟩ := s
  obtain ⟨T, -, rfl⟩ := hq
  have hf : ¬ IsFixed prims (prims.setupCell (hiddenInput parts T)) := by
    simp [IsFixed, prims.fixed_setupCell]
  have hd : decide (Touch prims D parts
      (.inr (.inr (.inl (prims.setupCell (hiddenInput parts T)))))) = false :=
    decide_eq_false id
  simp only [flagWorld_run, hd, Bool.or_false, loggedWorld, streamWorld, onHash, StateT.run_mk,
    Functor.map_map]
  change (fun r => _) <$> (prims.hashAnswer (prims.setupCell (hiddenInput parts T))).run c = _
  rw [hashAnswer_of_not_isFixed prims hf, randomOracle.run_eq]
  rcases c (prims.setupCell (hiddenInput parts T)) with _ | v
  · simp [countedCells]
  · simp [countedCells]

theorem interWorld_of_ne (seed : C.Term → Seed) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ∀ q, t = .inr (.inr (.inl q)) → hiddenTermOf prims D parts q = none) :
    interWorld prims D parts seed t = flagWorld prims D parts t := by
  rcases t with ((n | q | x) | p) | (n | q | x)
  all_goals try rfl
  simp only [interWorld]
  split
  · next T h => rw [ht q rfl] at h; cases h
  · rfl

theorem interWorld_some (seed : C.Term → Seed) {q : ι} {T : C.Term}
    (hT : hiddenTermOf prims D parts q = some T) (s : LogState hs C × Bool) :
    (interWorld prims D parts seed (.inr (.inr (.inl q)))).run s =
      match s.1.1.1 q with
      | some v => pure (v, s)
      | none => pure (hiddenValue prims D parts seed hT,
          (((s.1.1.1.cacheQuery q (hiddenValue prims D parts seed hT), s.1.1.2), s.1.2), s.2)) := by
  simp only [interWorld]
  split
  · next T' h =>
    obtain rfl : T' = T := Option.some.inj (h.symm.trans hT)
    rfl
  · next h => rw [hT] at h; cases h

/-- Each step of `interWorld` grows the cache. -/
theorem interWorld_mono (seed : C.Term → Seed) (t : (WorldSpec (RoSpec hs C)).Domain)
    (s : LogState hs C × Bool) :
    ∀ z ∈ support ((interWorld prims D parts seed t).run s), s.1.1.1 ≤ z.2.1.1.1 := by
  intro z hz
  by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
  · obtain ⟨q, T, rfl, hT⟩ := ht
    rw [interWorld_some prims D parts seed hT] at hz
    rcases hc : s.1.1.1 q with _ | v <;> rw [hc] at hz <;>
      simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz
    · rw [QueryCache.le_def]
      intro q' u hu
      have hne : q' ≠ q := fun e => by subst e; rw [hc] at hu; cases hu
      simpa [QueryCache.cacheQuery_of_ne _ _ hne] using hu
    · exact le_rfl
  · rw [interWorld_of_ne prims D parts seed t fun q e => by
      rcases hq : hiddenTermOf prims D parts q with _ | T
      · rfl
      · exact absurd ⟨q, T, e, hq⟩ ht] at hz
    rw [flagWorld_run] at hz
    simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hy
    exact streamWorld_mono prims D t s.1.1 y' hy'

end Worlds

/-! ## The seeds drawn first -/

section Lazy

/-- One coordinate of a uniform function, drawn again, keeps the law of the function. -/
theorem wp_uniform_update {κ : Type} [Fintype κ] [DecidableEq κ] [SampleableType (κ → Seed)]
    (j : κ) (f : (κ → Seed) → ℝ≥0∞) :
    wp ($ᵗ (κ → Seed)) f =
      wp ($ᵗ Seed) (fun u => wp ($ᵗ (κ → Seed)) (fun g => f (Function.update g j u))) := by
  have h := evalDistEq_uniformSample_bind_update (R := Seed) j
    (fun g => (pure (f g) : ProbComp ℝ≥0∞))
  have e₁ : wp ($ᵗ (κ → Seed)) f = wp (do let g ← $ᵗ (κ → Seed); pure (f g)) id := by simp
  have e₂ : wp ($ᵗ Seed) (fun u => wp ($ᵗ (κ → Seed)) (fun g => f (Function.update g j u))) =
      wp (do let u ← $ᵗ Seed; let g ← $ᵗ (κ → Seed); pure (f (Function.update g j u))) id := by
    simp
  rw [e₁, e₂]
  refine wp_congr_evalDist_map _ ?_
  simp only [id_map]
  exact h.symm.evalDist_eq

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

omit [DecidableEq ι] in
/-- A uniform answer at a setup cell is the decoded image of a uniform seed. -/
theorem wp_uniform_setupCell (L : SetupQuery C) (G : hs.Range (prims.setupCell L) → ℝ≥0∞) :
    wp ($ᵗ hs.Range (prims.setupCell L)) G =
      wp ($ᵗ Seed) (fun u => G ((prims.setupEquiv L).symm u)) := by
  have e : wp ($ᵗ Seed) (fun u => G ((prims.setupEquiv L).symm u)) =
      wp (prims.setupEquiv L <$> ($ᵗ hs.Range (prims.setupCell L)))
        (fun u => G ((prims.setupEquiv L).symm u)) :=
    wp_congr_evalDist_map _
      (((prims.setupEquiv_uniform L).symm.map fun u => G ((prims.setupEquiv L).symm u)).evalDist_eq)
  rw [e, wp_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

/-- A step of `interWorld` reads no seed of a term whose cell has a value. -/
theorem interWorld_update (seed : C.Term → Seed) (T : C.Term) (w : Seed)
    (t : (WorldSpec (RoSpec hs C)).Domain) (s : LogState hs C × Bool)
    (hs : (s.1.1.1 (prims.setupCell (hiddenInput parts T))).isSome) :
    (interWorld prims D parts (Function.update seed T w) t).run s =
      (interWorld prims D parts seed t).run s := by
  by_cases ht : ∃ q T', t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T'
  · obtain ⟨q, T', rfl, hT'⟩ := ht
    rw [interWorld_some prims D parts _ hT', interWorld_some prims D parts _ hT']
    by_cases hTT : T' = T
    · subst hTT
      have hq := hiddenTermOf_cell prims hT'
      subst hq
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
      simp only [hv]
    · simp only [hiddenValue, Function.update_of_ne hTT]
  · have hne : ∀ q, t = .inr (.inr (.inl q)) → hiddenTermOf prims D parts q = none := fun q e => by
      rcases hq : hiddenTermOf prims D parts q with _ | T'
      · rfl
      · exact absurd ⟨q, T', e, hq⟩ ht
    rw [interWorld_of_ne prims D parts _ t hne, interWorld_of_ne prims D parts _ t hne]

theorem wp_interWorld_update (seed : C.Term → Seed) (T : C.Term) (w : Seed) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) : ∀ (s : LogState hs C × Bool),
      (s.1.1.1 (prims.setupCell (hiddenInput parts T))).isSome →
      ∀ F : α × (LogState hs C × Bool) → ℝ≥0∞,
      wp ((simulateQ (interWorld prims D parts (Function.update seed T w)) oa).run s) F =
        wp ((simulateQ (interWorld prims D parts seed) oa).run s) F := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _ F; simp
  | query_bind t k ih =>
    intro s hs F
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, StateT.run_bind, wp_bind]
    rw [interWorld_update prims D parts seed T w t s hs]
    refine wp_congr_of_support _ fun z hz => ih z.1 z.2 ?_ F
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    rw [QueryCache.le_def.1 (interWorld_mono prims D parts seed t s z hz) hv]
    rfl

/-- `flagWorld` is `interWorld` on uniform seeds. Each seed is read at most once, at the first free
call of its cell. -/
theorem wp_flagWorld_eq {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ (s : LogState hs C × Bool) (F : α × (LogState hs C × Bool) → ℝ≥0∞),
    wp ((simulateQ (flagWorld prims D parts) oa).run s) F =
      wp ($ᵗ (C.Term → Seed)) fun seed =>
        wp ((simulateQ (interWorld prims D parts seed) oa).run s) F := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s F; simp
  | query_bind t k ih =>
    intro s F
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, StateT.run_bind, wp_bind]
    simp only [ih]
    by_cases hC : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T ∧
        s.1.1.1 q = none
    · obtain ⟨q, T, rfl, hT, hc⟩ := hC
      have hq := hiddenTermOf_cell prims hT
      subst hq
      rw [flagWorld_freeHidden prims D parts (hiddenCell_of_some prims D parts hT)]
      simp only [interWorld_some prims D parts _ hT, hc, wp_bind, wp_pure]
      rw [wp_uniform_setupCell prims (hiddenInput parts T)]
      refine Eq.trans ?_ (wp_uniform_update T (fun seed =>
        wp ((simulateQ (interWorld prims D parts seed)
          (k (hiddenValue prims D parts seed hT))).run
            (((s.1.1.1.cacheQuery _ (hiddenValue prims D parts seed hT), s.1.1.2), s.1.2), s.2))
              F)).symm
      refine congrArg _ (funext fun u => congrArg _ (funext fun g => ?_))
      have hv : hiddenValue prims D parts (Function.update g T u) hT =
          (prims.setupEquiv (hiddenInput parts T)).symm u := by
        simp [hiddenValue]
      rw [hv]
      refine (wp_interWorld_update prims D parts g T u _ _ ?_ F).symm
      simp
    · have e : ∀ seed, (interWorld prims D parts seed t).run s =
          (flagWorld prims D parts t).run s :=
        fun seed => by
          by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
          · obtain ⟨q, T, rfl, hT⟩ := ht
            obtain ⟨v, hv⟩ : ∃ v, s.1.1.1 q = some v := by
              rcases hc : s.1.1.1 q with _ | v
              · exact absurd ⟨q, T, rfl, hT, hc⟩ hC
              · exact ⟨v, rfl⟩
            rw [interWorld_some prims D parts _ hT,
              flagWorld_freeHidden prims D parts (hiddenCell_of_some prims D parts hT)]
            simp only [hv]
          · rw [interWorld_of_ne prims D parts _ t fun q e => by
              rcases hq : hiddenTermOf prims D parts q with _ | T
              · rfl
              · exact absurd ⟨q, T, e, hq⟩ ht]
      simp only [e]
      exact (DkgSecurityProof.wp_swap _ _ _).symm

end Lazy

/-! ## The world with the seeds against the comparison world -/

section Dominated

/-- An event of a point mass is at most an event of another point mass that it implies. -/
theorem prEvent_pure_le_pure {α β : Type} (a : α) (b : β) (P : α → Prop) (Q : β → Prop)
    (h : P a → Q b) :
    Pr{let z ← (pure a : ProbComp α)}[P z] ≤ Pr{let z ← (pure b : ProbComp β)}[Q z] := by
  by_cases ha : P a
  · simp [ha, h ha]
  · simp [ha]

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
  (seed : C.Term → Seed)

/-- The state of the comparison world, namely the world state with no hidden cell. -/
def toComp (s : LogState hs C × Bool) : LogState hs C := eraseLog prims D parts s.1

/-- With no touch, each hidden cell is empty or holds the seed of its hidden term. -/
def SeedInv (s : LogState hs C × Bool) : Prop :=
  s.2 = false → ∀ q T (hT : hiddenTermOf prims D parts q = some T),
    s.1.1.1 q = none ∨ s.1.1.1 q = some (hiddenValue prims D parts seed hT)

/-- The flag is up. -/
def Raised (s : LogState hs C × Bool) : Prop := s.2 = true

theorem compWorld_of_ne (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ∀ q, t = .inr (.inr (.inl q)) → hiddenTermOf prims D parts q = none) :
    compWorld prims D parts seed t = loggedWorld prims D t := by
  rcases t with ((n | q | x) | p) | (n | q | x)
  all_goals try rfl
  simp only [compWorld]
  split
  · next T h => rw [ht q rfl] at h; cases h
  · rfl

theorem compWorld_some {q : ι} {T : C.Term} (hT : hiddenTermOf prims D parts q = some T) :
    compWorld prims D parts seed (.inr (.inr (.inl q))) =
      pure (hiddenValue prims D parts seed hT) := by
  simp only [compWorld]
  split
  · next T' h =>
    obtain rfl : T' = T := Option.some.inj (h.symm.trans hT)
    rfl
  · next h => rw [hT] at h; cases h

omit [∀ t, SampleableType (hs.Range t)] in
theorem not_freeHidden_of_ne {t : (WorldSpec (RoSpec hs C)).Domain}
    (ht : ∀ q, t = .inr (.inr (.inl q)) → hiddenTermOf prims D parts q = none) :
    ¬ FreeHidden prims D parts t := by
  rcases t with ((n | q | x) | p) | (n | q | x)
  all_goals try exact id
  exact hiddenTermOf_none prims D parts (ht q rfl)

omit [∀ t, SampleableType (hs.Range t)] in
theorem ne_of_not_some {t : (WorldSpec (RoSpec hs C)).Domain}
    (ht : ¬ ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T) :
    ∀ q, t = .inr (.inr (.inl q)) → hiddenTermOf prims D parts q = none := fun q e => by
  rcases hq : hiddenTermOf prims D parts q with _ | T
  · rfl
  · exact absurd ⟨q, T, e, hq⟩ ht

theorem interWorld_preservesInv :
    QueryImpl.PreservesInv (interWorld prims D parts seed) (SeedInv prims D parts seed) := by
  intro t s hs z hz
  by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
  · obtain ⟨q, T, rfl, hT⟩ := ht
    rw [interWorld_some prims D parts seed hT] at hz
    rcases hc : s.1.1.1 q with _ | v <;> rw [hc] at hz <;>
      simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz
    · intro hb q' T' hT'
      by_cases hq : q' = q
      · subst hq
        obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
        right
        simp
      · simp only [QueryCache.cacheQuery_of_ne _ _ hq]
        exact hs hb q' T' hT'
    · exact hs
  · have hne := ne_of_not_some prims D parts ht
    rw [interWorld_of_ne prims D parts seed t hne, flagWorld_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    intro hb q' T' hT'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    have hk := loggedWorld_keep prims D parts t ⟨hb.2, not_freeHidden_of_ne prims D parts hne⟩ s.1
      r hr q' (hiddenCell_of_some prims D parts hT')
    rw [hk]
    exact hs hb.1 q' T' hT'

theorem interWorld_preservesRaised :
    QueryImpl.PreservesInv (interWorld prims D parts seed) Raised := by
  intro t s hs z hz
  by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
  · obtain ⟨q, T, rfl, hT⟩ := ht
    rw [interWorld_some prims D parts seed hT] at hz
    rcases hc : s.1.1.1 q with _ | v <;> rw [hc] at hz <;>
      simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hs
  · rw [interWorld_of_ne prims D parts seed t (ne_of_not_some prims D parts ht), flagWorld_run]
      at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    simp [Raised, show s.2 = true from hs]

theorem interWorld_dominated : QueryImpl.DominatedUntilBad (interWorld prims D parts seed)
    (compWorld prims D parts seed) (toComp prims D parts) (SeedInv prims D parts seed) Raised := by
  intro t s hs hb Q
  have hb' : s.2 = false := by simpa [Raised] using hb
  by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
  · obtain ⟨q, T, rfl, hT⟩ := ht
    rw [interWorld_some prims D parts seed hT, compWorld_some prims D parts seed hT]
    rcases hs hb' q T hT with hc | hc
    · simp only [hc, StateT.run_pure]
      refine prEvent_pure_le_pure _ _ _ _ fun h => ?_
      have e : toComp prims D parts
          (((s.1.1.1.cacheQuery q (hiddenValue prims D parts seed hT), s.1.1.2), s.1.2), s.2) =
            toComp prims D parts s := by
        simp only [toComp, eraseLog,
          eraseHidden_cacheQuery_hidden prims D parts (hiddenCell_of_some prims D parts hT)]
      simpa [e] using h.1
    · simp only [hc, StateT.run_pure]
      exact prEvent_pure_le_pure _ _ _ _ fun h => h.1
  · have hne := ne_of_not_some prims D parts ht
    rw [interWorld_of_ne prims D parts seed t hne, compWorld_of_ne prims D parts seed t hne,
      flagWorld_run]
    by_cases hT : Touch prims D parts t
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ?_) bot_le
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      simp [Raised, hT]
    · have he := loggedWorld_erase prims D parts t ⟨hT, not_freeHidden_of_ne prims D parts hne⟩ s.1
      change Pr{let z ← _}[_] ≤
        Pr{let z ← (loggedWorld prims D t).run (eraseLog prims D parts s.1)}[Q z]
      rw [he, prEvent_map, prEvent_map]
      exact prEvent_mono _ _ _ fun z h => h.1

end Dominated

/-! ## The bound on one suffix -/

section Suffix

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

/-- A counted call asks a PRF cell under the value of a hidden cell. -/
def CellAt (st : LogState hs C) : Prop :=
  ∃ q ∈ st.2, ∃ (T : C.Term) (v : Seed) (x : Tsig.Point), ¬ KnownTo D.1 T ∧
    seedAt prims st.1.1 (hiddenInput parts T) = some v ∧ q = prims.prfCell v x

/-- A counted call asks a PRF cell under the seed of a hidden term. -/
def CompAt (seed : C.Term → Seed) (st : LogState hs C) : Prop :=
  ∃ q ∈ st.2, ∃ (T : C.Term) (x : Tsig.Point), ¬ KnownTo D.1 T ∧ q = prims.prfCell (seed T) x

/-- A hidden cell has a value. -/
def startFlag (w : LogState hs C) : Bool :=
  decide (∃ q, HiddenCell prims D parts q ∧ (w.1.1 q).isSome)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem eraseLog_of_startFlag {w : LogState hs C} (h : startFlag prims D parts w = false) :
    eraseLog prims D parts w = w := by
  obtain ⟨⟨c, hc⟩, log⟩ := w
  have h' : ∀ q, HiddenCell prims D parts q → c q = none := fun q hq => by
    by_contra hne
    simp only [startFlag, decide_eq_false_iff_not, not_exists, not_and] at h
    exact h q hq (Option.ne_none_iff_isSome.1 hne)
  refine Prod.ext (Prod.ext (QueryCache.ext fun q => ?_) rfl) rfl
  by_cases hq : HiddenCell prims D parts q
  · simp [eraseLog, eraseHidden, QueryCache.ofFn_apply, hq, h' q hq]
  · simp [eraseLog, eraseHidden, QueryCache.ofFn_apply, hq]

omit [∀ t, SampleableType (hs.Range t)] in
theorem seedInv_start (seed : C.Term → Seed) (w : LogState hs C) :
    SeedInv prims D parts seed (w, startFlag prims D parts w) := by
  intro hb q T hT
  left
  by_contra hne
  simp only [startFlag, decide_eq_false_iff_not, not_exists, not_and] at hb
  exact hb q (hiddenCell_of_some prims D parts hT) (Option.ne_none_iff_isSome.1 hne)

omit [∀ t, SampleableType (hs.Range t)] in
/-- Off a touch, a value of a hidden cell is the seed of a hidden term. -/
theorem compAt_of_cellAt (seed : C.Term → Seed) (s : LogState hs C × Bool)
    (hinv : SeedInv prims D parts seed s) (hb : s.2 = false) (h : CellAt prims D parts s.1) :
    CompAt prims D seed (toComp prims D parts s) := by
  obtain ⟨q, hq, T, v, x, hT, hv, rfl⟩ := h
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, hiddenTermOf prims D parts
      (prims.setupCell (hiddenInput parts T)) = some T₀ := by
    unfold hiddenTermOf
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd ⟨T, hT, rfl⟩ h
  have hcell := hiddenTermOf_cell prims hT₀
  rcases hinv hb _ T₀ hT₀ with hc | hc
  · simp [seedAt, hc] at hv
  · simp only [seedAt, hc, Option.map_some, Option.some.injEq] at hv
    rw [hiddenValue, setupEquiv_cast_symm prims (prims.setupCell_injective hcell).symm] at hv
    subst hv
    exact ⟨_, hq, T₀, x, (hiddenTermOf_some prims D parts hT₀).1, rfl⟩

/-- The hit under a hidden cell in `loggedWorld` is at most the mean hit under the seeds in
`compWorld` and the probability of a touch. -/
theorem cellAt_le {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (w : LogState hs C) :
    Pr{let z ← (simulateQ (loggedWorld prims D) oa).run w}[CellAt prims D parts z.2] ≤
      wp ($ᵗ (C.Term → Seed)) (fun seed =>
        Pr{let z ← (simulateQ (compWorld prims D parts seed) oa).run w}[CompAt prims D seed z.2]) +
      Pr{let z ← ((simulateQ (flagWorld prims D parts) oa).run
        (w, startFlag prims D parts w))}[z.2.2 = true] := by
  rw [← flagWorld_proj prims D parts oa (w, startFlag prims D parts w), prEvent_map]
  refine (prEvent_mono _ _ (fun z => (CellAt prims D parts z.2.1 ∧ z.2.2 = false) ∨ z.2.2 = true)
    fun z h => ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl))
  · cases hb : z.2.2
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr rfl
  rw [prEvent_eq_wp_indicator, wp_flagWorld_eq]
  refine wp_mono _ fun seed => ?_
  rw [← prEvent_eq_wp_indicator]
  cases hw : startFlag prims D parts w
  · have hinv := seedInv_start prims D parts seed w
    rw [hw] at hinv
    refine (prEvent_mono_of_support _ _
      (fun z => CompAt prims D seed (toComp prims D parts z.2) ∧ ¬ Raised z.2)
      fun z hz h => ⟨compAt_of_cellAt prims D parts seed z.2
        (simulateQ_run_preservesInv _ _ (interWorld_preservesInv prims D parts seed) oa _ hinv z hz)
          h.2 h.1, by simp [Raised, h.2]⟩).trans ?_
    have hd := (interWorld_dominated prims D parts seed).prEvent_simulateQ_run_map_and_not_bad_le
      (interWorld_preservesInv prims D parts seed) (interWorld_preservesRaised prims D parts seed)
        oa _ hinv (fun z => CompAt prims D seed z.2)
    have e : toComp prims D parts (w, false) = w := eraseLog_of_startFlag prims D parts hw
    rw [e] at hd
    exact hd
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    have hr := simulateQ_run_preservesInv _ _ (interWorld_preservesRaised prims D parts seed) oa _
      (show Raised (w, true) from rfl) z hz
    simp [Raised, h.2] at hr

end Suffix

/-! ## The touch of a hidden cell and the glue to `SeedClose` -/

section Glue

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The game with the keys of the dealer and no emulated run, with the touch flag on the suffix.
The flag starts up when a hidden cell has a value at the end of the prefix. -/
def touchRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    ProbComp (PrefixOut hs C A.net.State × (RunOut C × (LogState hs C × Bool))) := do
  let x ← (simulateQ (loggedWorld prims D) (dealtPrefix A)).run ((∅, ∅), [])
  let z ← (simulateQ (flagWorld prims D x.1.2.2)
    (dealtSuffix prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1)).run
      (x.2, startFlag prims D x.1.2.2 x.2)
  pure (x.1, z)

/-- The touch of a hidden cell has at most the probability `compCloseError C q`. -/
def SeedTouch : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    (Pr{let r ← touchRun prims K circuits settings runLimit D A.liftStreams}[
      r.2.2.2 = true]).toReal ≤ compCloseError C q

omit [Fintype E] [DecidableEq E] in
theorem cellHit_le_compHit (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Pr{let z ← (simulateQ (loggedWorld prims D)
      (dealtPartsRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A)).run
        ((∅, ∅), [])}[CellHitOf prims D z] ≤
      Pr{let r ← compRun prims K circuits settings runLimit D A}[CompHitOf prims D r] +
        Pr{let r ← touchRun prims K circuits settings runLimit D A}[r.2.2.2 = true] := by
  rw [dealtPartsRun_split]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  unfold compRun touchRun
  simp only [DkgSecurityProof.prEvent_bind_wp]
  rw [← wp_add]
  refine wp_mono _ fun x => ?_
  have hc := cellAt_le prims D x.1.2.2
    (dealtSuffix prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1) x.2
  simp only [prEvent_eq_wp_indicator] at hc
  simp only [prEvent_pure]
  exact hc

omit [Fintype E] [DecidableEq E] in
/-- `SeedTouch` gives `SeedClose`. -/
theorem seedClose_of_touch (touch : SeedTouch prims K circuits settings runLimit) :
    SeedClose prims K circuits settings runLimit := by
  intro D A q bounded
  have h := cellHit_le_compHit prims K circuits settings runLimit D A.liftStreams
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) h
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at h₁
  have h₂ := touch D A q bounded
  linarith

omit [Fintype E] [DecidableEq E] in
/-- `SeedTouch` and `CompHit` give `HitSeed`. -/
theorem hitSeed_of_touch (touch : SeedTouch prims K circuits settings runLimit)
    (hit : CompHit prims K circuits settings runLimit) :
    HitSeed prims K circuits settings runLimit :=
  hitSeed_of_compare prims K circuits settings runLimit
    (seedClose_of_touch prims K circuits settings runLimit touch) hit

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
