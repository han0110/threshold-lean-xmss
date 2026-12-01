module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Game
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Final
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Outputs

/-!
# The stream world only grows

A run in `streamWorld` only adds cells to its two caches (`streamWorld_le`, `simulateQ_le`), and
`Keeps` is the form of a step that keeps a property of the world.
Two reads of one stream cell agree in `streamWorld`.
`headCounts` gives the counts of the head of a check, and `batchLabel` and `jobLabel` give the
label that one full batch adds.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

/-! ## The hash cache of `streamWorld` -/

section World

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mem_support_onHash {α : Type} (m : StateT hs.QueryCache ProbComp α)
    (s : hs.QueryCache × HiddenCache C)
    (y : α × (hs.QueryCache × HiddenCache C)) (hy : y ∈ support ((onHash m).run s)) :
    ∃ r ∈ support (m.run s.1), y = (r.1, (r.2, s.2)) := by
  simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact ⟨r, hr, rfl⟩

end World

section WorldQuery

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- A local query of an honest operator in `streamWorld` grows the hash cache.
Its answer is an answer with `H` fixed to each good `h` that agrees with the new cache. -/
theorem streamWorld_local {E ι : Type} {G : OracleSpec ι} (q : (LocalSpec hs C).Domain)
    (s : hs.QueryCache × HiddenCache C) (y : (LocalSpec hs C).Range q ×
        (hs.QueryCache × HiddenCache C))
    (hy : y ∈ support ((streamWorld prims D (.inr q)).run s)) :
    s.1 ≤ y.2.1 ∧ ∀ h, Good prims h → Agrees h y.2.1 →
      y.1 ∈ support (fixHash (E := E) (G := G) h (Sum.inl (Sum.inl q))) := by
  rcases q with n | q | x
  · obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ s y hy
    exact ⟨grows_localAnswer prims _ s.1 r hr, fun _ _ _ => by simp [fixHash]⟩
  · obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ s y hy
    obtain ⟨hle, -, hd⟩ := hashAnswer_support (prims := prims) q s.1 r hr
    exact ⟨hle, fun h hg ha => by simp [fixHash, hd h hg ha]⟩
  · by_cases hx : Hidden D x.1.1
    · simp only [streamWorld, hx, ↓reduceIte, StateT.run_mk, support_map, Set.mem_image] at hy
      obtain ⟨r, -, rfl⟩ := hy
      exact ⟨le_rfl, fun _ _ _ => by simp [fixHash]⟩
    · simp only [streamWorld, hx, ↓reduceIte] at hy
      obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ s y hy
      exact ⟨grows_localAnswer prims _ s.1 r hr, fun _ _ _ => by simp [fixHash]⟩

/-- Each query in `streamWorld` grows the hash cache. -/
theorem streamWorld_mono (t : (WorldSpec (RoSpec hs C)).Domain) (s : hs.QueryCache × HiddenCache C)
    (y : (WorldSpec (RoSpec hs C)).Range t × (hs.QueryCache × HiddenCache C)) (hy : y ∈ support
        ((streamWorld prims D t).run s)) :
    s.1 ≤ y.2.1 :=
  (streamWorld_step_le prims D t s y hy).1

/-- Each run in `streamWorld` grows the hash cache. -/
theorem streamWorld_run_mono {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    ∀ s z, z ∈ support ((simulateQ (streamWorld prims D) oa).run s) → s.1 ≤ z.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (streamWorld_mono prims D t s y hy).trans (ih y.1 y.2 z hz)

end WorldQuery

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C) (D : C.Coalition)

/-- Each computation of a sequence in `streamWorld` gives a value with a property that a larger
cache keeps.
Then the sequence gives each value with the property at the end cache. -/
theorem sequenceFin_streamWorld {β : Type} :
    ∀ {n : ℕ} (Q : Fin n → β → hs.QueryCache → Prop) (f : Fin n → OracleComp (WorldSpec
        (RoSpec hs C)) β),
      (∀ i b c c', Q i b c → c ≤ c' → Q i b c') →
      (∀ i s y, y ∈ support ((simulateQ (streamWorld prims D) (f i)).run s) → Q i y.1 y.2.1) →
      ∀ s z, z ∈ support ((simulateQ (streamWorld prims D) (OverPermutation.sequenceFin f)).run s) →
        ∀ i, Q i (z.1 i) z.2.1
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | n + 1, Q, f, hmono, hf, s, z, hz, i => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    cases i using Fin.cases with
    | zero => exact hmono 0 _ _ _ (hf 0 s y hy) (streamWorld_run_mono prims D _ y.2 w hw)
    | succ i =>
      exact sequenceFin_streamWorld (fun i => Q i.succ) (fun i => f i.succ) (fun i => hmono i.succ)
        (fun i => hf i.succ) y.2 w hw i

end Walk

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

namespace Ready

/-! ## The world grows -/

section Grow

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A call of a lazy random oracle grows its cache and caches its answer.
It is `randomOracle_support` for each domain. -/
theorem randomOracle_support' {α β : Type} [DecidableEq α] [SampleableType β] (q : α)
    (s : (α →ₒ β).QueryCache) (p : β × (α →ₒ β).QueryCache)
    (hp : p ∈ support (((α →ₒ β).randomOracle q).run s)) : s ≤ p.2 ∧ p.2 q = some p.1 := by
  rcases hs : s q with _ | u
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hs] at hp
    erw [support_map, Set.mem_image] at hp
    obtain ⟨u, _, rfl⟩ := hp
    exact ⟨QueryCache.le_cacheQuery _ hs, by simp⟩
  · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs] at hp
    simp at hp
    subst hp
    exact ⟨le_rfl, hs⟩

/-- Each call of `streamWorld` grows the world. -/
theorem streamWorld_le (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain) :
    ∀ w, ∀ z ∈ support ((streamWorld prims D t).run w), w ≤ z.2 :=
  fun w z hz => streamWorld_step_le prims D t w z hz

/-- Each computation in `streamWorld` grows the world. -/
theorem simulateQ_le (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (w : StreamState hs C) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run w), w ≤ z.2 :=
  OracleComp.simulateQ_run_preservesInv _ (fun st => w ≤ st)
    (fun t s hs z hz => le_trans hs (streamWorld_le prims D t s z hz)) oa w le_rfl

end Grow

/-! ## A generic invariant of the game after the PRF hop -/

section Keep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {σ : Type} (I : FirstState hs C σ → StreamState hs C → Prop)

/-- A computation of the game that keeps the invariant `I`. -/
def Keeps {α : Type} (m : FirstM hs C σ α) : Prop :=
  ∀ s world, I s world → ∀ z ∈ support ((m.run s).run world), I z.1.2 z.2

variable {I}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_pure {α : Type} (a : α) : Keeps I (pure a : FirstM hs C σ α) := by
  intro s world hs z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_bind {α β : Type} {m : FirstM hs C σ α} {f : α → FirstM hs C σ β} (hm : Keeps I m)
    (hf : ∀ a, Keeps I (f a)) : Keeps I (m >>= f) := by
  intro s world hs z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact hf y.1.1 y.1.2 y.2 (hm s world hs y hy) z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_get_bind {β : Type} {f : FirstState hs C σ → FirstM hs C σ β} (hf : ∀ s, Keeps I (f s)) :
    Keeps I (get >>= f) := by
  intro s world hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s s world hs z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_get : Keeps I (get : FirstM hs C σ _) := by
  intro s world hs z hz
  simp only [StateT.run_get] at hz
  subst hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_modify (f : FirstState hs C σ → FirstState hs C σ) (h : ∀ s world, I s world → I
    (f s) world) :
    Keeps I (modify f : FirstM hs C σ Unit) := by
  intro s world hs z hz
  simp only [StateT.run_modify] at hz
  subst hz
  exact h s world hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world keeps an invariant that holds in each larger world. -/
theorem keeps_lift (grow : ∀ s w w', I s w → w ≤ w' → I s w') {α : Type}
    {x : StateT (StreamState hs C) ProbComp α}
    (hx : ∀ w, ∀ z ∈ support (x.run w), w ≤ z.2) : Keeps I (StateT.lift x : FirstM hs C σ α) := by
  intro s world hs z hz
  simp only [StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact grow s world y.2 hs (hx world y hy)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keeps_simulateQ {κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (FirstM hs C σ))
    (h : ∀ q, Keeps I (impl q)) {α : Type} (oa : OracleComp spec α) :
    Keeps I (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact keeps_pure _
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact keeps_bind (h q) fun y => ih y

end Keep

/-! ## The invariant of readiness -/

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)
  (budget : StartBudget)

attribute [local irreducible] streamTreeRun wrongOutput

theorem streamTreeRun_le (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (world : StreamState hs C) :
    ∀ x ∈ support ((streamTreeRun prims K circuits settings D net tree s).run world), world ≤
        x.2 := by
  unfold streamTreeRun
  exact simulateQ_le prims D _ world

theorem none_orElse {α : Type} (b : Option α) : (none <|> b) = b := rfl

theorem some_orElse {α : Type} (a : α) (b : Option α) : (some a <|> b) = some a := rfl

end Game

end Ready

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

section Cells

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- The free query of `PRG` at `x`. -/
abbrev freeRead (x : PrgInput C) : (WorldSpec (RoSpec hs C)).Domain := .inr (.inr (.inr x))

/-- The state holds bit `b` at the stream cell `x`.
Under a hidden key the table holds `b`.
Under a known key the hash cache holds the stream key, and `b` is AES under its first 128 bits. -/
def StreamCell (x : PrgInput C) (s : hs.QueryCache × HiddenCache C) (b : Bit) : Prop :=
  if Hidden D x.1.1 then s.2 x = some b
  else ∃ h, s.1 (prims.streamCell x.1.2) = some h ∧ b = prims.aes.eval (prims.decode x.1.2 h) x.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem StreamCell.unique {x : PrgInput C} {s : hs.QueryCache × HiddenCache C} {b b' : Bit}
    (h : StreamCell prims D x s b) (h' : StreamCell prims D x s b') : b = b' := by
  unfold StreamCell at h h'
  split_ifs at h h'
  · exact Option.some_injective _ (h.symm.trans h')
  · obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨k', hk', rfl⟩ := h'
    rw [Option.some_injective _ (hk.symm.trans hk')]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem StreamCell.mono {x : PrgInput C} {s s' : hs.QueryCache × HiddenCache C} {b : Bit}
    (h : StreamCell prims D x s b) (h₁ : s.1 ≤ s'.1) (h₂ : s.2 ≤ s'.2) : StreamCell prims D x s'
        b := by
  unfold StreamCell at h ⊢
  split_ifs at h ⊢
  · exact h₂ h
  · obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k, h₁ hk, rfl⟩

/-- A query of the table of the hidden streams grows the table and writes its cell. -/
theorem hiddenOracle_cached (q : (KeyName C × Seed) × ℕ × ℕ × ℕ) (c : HiddenCache C)
    (r : Bit × HiddenCache C)
    (hr : r ∈ support (((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle q).run c)) :
    c ≤ r.2 ∧ r.2 q = some r.1 := by
  rw [OracleSpec.randomOracle] at hr
  rcases hc : c q with _ | u
  · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact ⟨QueryCache.le_cacheQuery _ hc, QueryCache.cacheQuery_self _ _ _⟩
  · rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨le_rfl, hc⟩

/-- Each query in `streamWorld` grows the table of the hidden streams. -/
theorem streamWorld_hidden_mono (t : (WorldSpec (RoSpec hs C)).Domain)
    (s : hs.QueryCache × HiddenCache C)
    (y : (WorldSpec (RoSpec hs C)).Range t × (hs.QueryCache × HiddenCache C)) (hy : y ∈ support
        ((streamWorld prims D t).run s)) :
    s.2 ≤ y.2.2 :=
  (streamWorld_step_le prims D t s y hy).2

/-- Each run in `streamWorld` grows the table of the hidden streams. -/
theorem streamWorld_run_hidden_mono {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    ∀ s z, z ∈ support ((simulateQ (streamWorld prims D) oa).run s) → s.2 ≤ z.2.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (streamWorld_hidden_mono prims D t s y hy).trans (ih y.1 y.2 z hz)

/-- Each run in `streamWorld` keeps each stream cell. -/
theorem StreamCell.run {x : PrgInput C} {s : hs.QueryCache × HiddenCache C} {b : Bit}
    (h : StreamCell prims D x s b) {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run s), StreamCell prims D x z.2 b := fun z
        hz =>
  h.mono prims D (streamWorld_run_mono prims D oa s z hz) (streamWorld_run_hidden_mono prims D oa s
      z hz)

/-- A free read of `PRG` writes its stream cell with its answer. -/
theorem freeRead_cell (x : PrgInput C) (s : hs.QueryCache × HiddenCache C) :
    ∀ z ∈ support ((streamWorld prims D (freeRead x)).run s), StreamCell prims D x z.2 z.1 := by
  intro z hz
  by_cases hx : Hidden D x.1.1
  · simp only [streamWorld, hx, ↓reduceIte, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    simp only [StreamCell, hx, ↓reduceIte]
    exact (hiddenOracle_cached _ _ r hr).2
  · simp only [streamWorld, hx, ↓reduceIte] at hz
    obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ s z hz
    change r ∈ support ((prims.prgAnswer x).run s.1) at hr
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    simp only [StreamCell, hx, ↓reduceIte]
    exact ⟨p.1, hashAnswer_cached prims (by simp [IsFixed, prims.fixed_setupCell]) s.1 p hp, rfl⟩

/-- The free reads of `PRG` at the inputs of a list. -/
def readAll (xs : List (PrgInput C)) : OracleComp (WorldSpec (RoSpec hs C)) (List Bit) :=
  xs.mapM fun x => query (spec := WorldSpec (RoSpec hs C)) (freeRead x)

/-- `count` bits of `PRG(key, ρ, idx)` on the free copy. -/
def freeBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) : OracleComp (WorldSpec
    (RoSpec hs C)) (ℕ → Bit) :=
  free (prgBits prims.hash name key ρ idx count)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_mapM {α β : Type} (f : α → OracleComp (LocalSpec hs C) β) :
    ∀ l : List α, free (l.mapM f) = l.mapM fun a => free (f a)
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, free_bind]
    refine bind_congr fun b => ?_
    rw [free_bind, free_mapM f l]
    simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_reads (name : KeyName C) (key : Seed) (ρ idx : ℕ) (l : List ℕ) :
    free (l.mapM fun position => prims.hash.stream name key ρ idx position) =
      readAll (l.map fun position => ((name, key), ρ, idx, position)) := by
  rw [free_mapM, readAll, List.mapM_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeBits_eq (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    freeBits prims name key ρ idx count = (fun bits g => bits.getD g 0) <$>
      readAll ((List.range count).map fun position => ((name, key), ρ, idx, position)) := by
  unfold freeBits prgBits
  rw [free_bind, free_reads, map_eq_bind_pure_comp]
  rfl

/-- The free reads of a list write the stream cell of each input with its answer. -/
theorem readAll_cells (xs : List (PrgInput C)) :
    ∀ s, ∀ z ∈ support ((simulateQ (streamWorld prims D) (readAll xs)).run s),
      List.Forall₂ (fun x b => StreamCell prims D x z.2 b) xs z.1 := by
  have e : ∀ x : PrgInput C, simulateQ (streamWorld prims D) (query (spec := WorldSpec
      (RoSpec hs C)) (freeRead x)) =
      streamWorld prims D (freeRead x) := fun x => (simulateQ_query _ _).trans (id_map _)
  induction xs with
  | nil =>
    intro s z hz
    simp only [readAll, List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact List.Forall₂.nil
  | cons x xs ih =>
    intro s z hz
    simp only [readAll, List.mapM_cons, simulateQ_bind, e, simulateQ_pure, StateT.run_bind,
        StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    exact List.Forall₂.cons ((freeRead_cell prims D x s y hy).run prims D (readAll xs) w hw)
        (ih y.2 w hw)

end Cells

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

attribute [local instance] inhabitedField

/-! ## The head of a batch -/

section Head

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The counts of the tuples of the head of a batch of the circuits `jobs`.
There is one tuple for each AND layer and one for `Rerand`. -/
def headCounts (jobs : List Circuit) : List ℕ :=
  (List.range (depth jobs)).map (fun l => (gatesAt jobs l).length) ++ [(outputsOf jobs).length]

/-- The label that one full real batch of the circuits `jobs` adds.
It is the number of the tuples of its head and the labels of its check, a function of the counts
`headCounts jobs`. -/
def batchLabel (jobs : List Circuit) : ℕ := (headCounts jobs).length + checkLabels
    (headCounts jobs).sum

/-- The label that one full real batch of the jobs `js` adds under the public parameter
`parameter`. -/
def jobLabel (circuits : Circuits) (parameter : PublicParam) (js : List Job) : ℕ :=
  batchLabel (js.map (circuits parameter ·.kind))

end Head

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
