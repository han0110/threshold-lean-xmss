module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Slots
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Birthday
public import ThresholdLeanXmssDkg.Proofs.Correctness.PhaseAbort
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The partition of the cache of `jointKeyWorld` for a slot reduction

`mergeSetup h s` is the private state `s` with the `prssSetup` cells of the outer cache `h`. A
computation with no programming query under `jointKeyWorld` from `mergeSetup h s` is its run
under `slotHandler` from `s`, with the outer cache merged back. So the handler of a slot reduction
forwards exactly the setup cells, and `UsedHit` reads only private cells.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-! ## The merge of the setup cells -/

/-- A cell of the class `prssSetup`. -/
def setupCell (t : ι) : Bool := decide (CellInClass prims .prssSetup t)

/-- The cache with the cells of the class `prssSetup` from `h` and the other cells from `c`. -/
def mergeCache (h c : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if setupCell prims t then h t else c t

/-- The private state `s` with the cells of the class `prssSetup` of the outer cache `h`. -/
def mergeSetup (h : hs.QueryCache) (s : KeyJointState hs C) : KeyJointState hs C :=
  { s with hash := mergeCache prims h s.hash }

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mergeCache_read_setup {t : ι} (ht : setupCell prims t = true) (h c : hs.QueryCache) :
    mergeCache prims h c t = h t := by
  simp [mergeCache, ht]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mergeCache_read_other {t : ι} (ht : setupCell prims t = false) (h c : hs.QueryCache) :
    mergeCache prims h c t = c t := by
  simp [mergeCache, ht]

omit [∀ t, SampleableType (hs.Range t)] in
theorem mergeCache_write_setup {t : ι} (ht : setupCell prims t = true) (h c : hs.QueryCache)
    (v : hs.Range t) :
    mergeCache prims (h.cacheQuery t v) c = (mergeCache prims h c).cacheQuery t v := by
  refine QueryCache.ext fun t' => ?_
  by_cases e : t' = t
  · subst e
    simp [mergeCache, ht]
  · by_cases h' : setupCell prims t' <;> simp [mergeCache, h', QueryCache.cacheQuery_of_ne, e]

omit [∀ t, SampleableType (hs.Range t)] in
theorem mergeCache_write_other {t : ι} (ht : setupCell prims t = false) (h c : hs.QueryCache)
    (v : hs.Range t) :
    mergeCache prims h (c.cacheQuery t v) = (mergeCache prims h c).cacheQuery t v := by
  refine QueryCache.ext fun t' => ?_
  by_cases e : t' = t
  · subst e
    simp [mergeCache, ht]
  · by_cases h' : setupCell prims t' <;> simp [mergeCache, h', QueryCache.cacheQuery_of_ne, e]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mergeSetup_empty : mergeSetup prims (∅ : hs.QueryCache) keyJointInitial = keyJointInitial := by
  have e : mergeCache prims (∅ : hs.QueryCache) ∅ = ∅ := by
    refine QueryCache.ext fun t => ?_
    simp [mergeCache]
  simp only [mergeSetup, keyJointInitial, e]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem setupCell_streamCell (k : Seed) : setupCell prims (prims.streamCell k) = false := by
  simp [setupCell, cellInClass_setupCell, queryClass]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `UsedHit` reads only the stream keys, `keys` and `used`, so it does not read the setup cells. -/
theorem usedHit_mergeSetup (D : C.Coalition) (h : hs.QueryCache) (s : KeyJointState hs C) :
    UsedHit prims D (mergeSetup prims h s) ↔ UsedHit prims D s := by
  have hkeys : ∀ k, (mergeSetup prims h s).hash (prims.streamCell k) = s.hash (prims.streamCell k) :=
    fun k => mergeCache_read_other prims (setupCell_streamCell prims k) h s.hash
  simp only [UsedHit, hkeys]
  rfl

/-! ## One step of the lazy random oracle on a map of caches -/

/-- One step of the lazy random oracle moves along a map of caches that keeps the cell of the query
and commutes with a write to that cell. -/
theorem randomOracle_map (t : ι) (f : hs.QueryCache → hs.QueryCache) (c : hs.QueryCache)
    (hread : f c t = c t) (hwrite : ∀ v : hs.Range t, f (c.cacheQuery t v) = (f c).cacheQuery t v) :
    (hs.randomOracle t).run (f c) = (fun z => (z.1, f z.2)) <$> (hs.randomOracle t).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, hread]
  cases c t with
  | some u => simp
  | none => simp [hwrite]

theorem hashAnswer_map (t : ι) (f : hs.QueryCache → hs.QueryCache) (c : hs.QueryCache)
    (hread : f c t = c t) (hwrite : ∀ v : hs.Range t, f (c.cacheQuery t v) = (f c).cacheQuery t v) :
    (prims.hashAnswer t).run (f c) = (fun z => (z.1, f z.2)) <$> (prims.hashAnswer t).run c := by
  simp only [Primitives.hashAnswer, Dkg.hashAnswer]
  split
  · simp
  · exact randomOracle_map t f c hread hwrite

/-! ## The steps of `jointKeyWorld` that keep the setup cells -/

/-- A step on the private state that reads and writes no setup cell. -/
def Frames {α : Type} (m : StateT (KeyJointState hs C) ProbComp α) : Prop :=
  ∀ h s, m.run (mergeSetup prims h s) = (fun z => (z.1, mergeSetup prims h z.2)) <$> m.run s

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Frames.pure {α : Type} (a : α) :
    Frames prims (pure a : StateT (KeyJointState hs C) ProbComp α) := by
  intro h s
  simp

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Frames.bind {α β : Type} {m : StateT (KeyJointState hs C) ProbComp α}
    {f : α → StateT (KeyJointState hs C) ProbComp β} (hm : Frames prims m) (hf : ∀ a, Frames prims (f a)) :
    Frames prims (m >>= f) := by
  intro h s
  rw [StateT.run_bind, StateT.run_bind, hm h s, bind_map_left, map_bind]
  exact bind_congr fun z => hf z.1 h z.2

theorem Frames.onJointHash_hash {t : ι} (ht : setupCell prims t = false) :
    Frames prims (onJointHash (C := C) (prims.hashAnswer t)) := by
  intro h s
  simp only [onJointHash, StateT.run_mk, mergeSetup]
  rw [hashAnswer_map prims t (mergeCache prims h) s.hash (mergeCache_read_other prims ht h s.hash)
    (mergeCache_write_other prims ht h s.hash), Functor.map_map, Functor.map_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Frames.onJointHash_sample (u : unifSpec.Domain) :
    Frames prims (onJointHash (C := C) ((unifFwdImpl hs) u)) := by
  intro h s
  simp [onJointHash, unifFwdImpl, mergeSetup]

theorem Frames.ofJointHash {t : ι} (ht : setupCell prims t = false) :
    Frames prims (jointHash prims false t) := by
  intro h s
  simp only [jointHash, StateT.run_mk, Bool.false_eq_true, ↓reduceIte]
  exact Frames.onJointHash_hash prims ht h s

omit [DecidableEq ι] in
theorem Frames.ofJointHidden (x : KeyName C × Seed) : Frames prims (jointHidden prims false x) := by
  intro h s
  simp only [jointHidden, StateT.run_mk, mergeSetup]
  cases s.keys x with
  | some v => simp
  | none => simp

theorem Frames.ofJointLocal (t : (LocalSpec hs C).Domain)
    (ht : ∀ q, t = .inr (.inl q) → setupCell prims q = false) : Frames prims (jointLocal prims false t) := by
  rcases t with u | q | x
  · exact Frames.onJointHash_sample prims u
  · exact Frames.ofJointHash prims (ht q rfl)
  · exact (Frames.ofJointHash prims (setupCell_streamCell prims _)).bind fun _ => Frames.pure _

/-- A call of the class `prssSetup` on either copy. `slotHandler` forwards exactly these calls. -/
def SetupQuery : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl (.inr (.inl q))) => CellInClass prims .prssSetup q
  | .inr (.inr (.inl q)) => CellInClass prims .prssSetup q
  | _ => False

omit [∀ t, SampleableType (hs.Range t)] in
theorem keyJointRisk_mergeSetup (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : hs.QueryCache) (s : KeyJointState hs C) :
    keyJointRisk prims D t (mergeSetup prims h s) = keyJointRisk prims D t s := by
  rcases t with ((u | q | x) | ⟨t | x, v⟩) | (u | q | x) <;>
    simp [keyJointRisk, mergeSetup, KeyJointState.usedCell,
      mergeCache_read_other prims (setupCell_streamCell prims _)]

/-- A step of `jointKeyWorld` on a call that is no setup call and no programming call keeps the
setup cells. -/
theorem frames_jointKeyWorld (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (hset : ¬ SetupQuery prims t) (hp : ¬ WorldProgramQuery t) :
    Frames prims (jointKeyWorld prims D false t) := by
  have core : Frames prims (jointKeyWorldCore prims D false t) := by
    rcases t with ((u | q | x) | p) | (u | q | x)
    · exact Frames.ofJointLocal prims (.inl u) fun _ e => by simp at e
    · exact Frames.ofJointLocal prims (.inr (.inl q)) fun q' e => by
        simp only [Sum.inr.injEq, Sum.inl.injEq] at e
        subst e
        simpa [setupCell, SetupQuery] using hset
    · exact Frames.ofJointLocal prims (.inr (.inr x)) fun _ e => by simp at e
    · exact absurd trivial hp
    · exact Frames.ofJointLocal prims (.inl u) fun _ e => by simp at e
    · exact Frames.ofJointLocal prims (.inr (.inl q)) fun q' e => by
        simp only [Sum.inr.injEq, Sum.inl.injEq] at e
        subst e
        simpa [setupCell, SetupQuery] using hset
    · simp only [jointKeyWorldCore]
      split_ifs
      · exact (Frames.ofJointHidden prims _).bind fun _ => Frames.pure _
      · exact Frames.ofJointLocal prims (.inr (.inr x)) fun _ e => by simp at e
  intro h s
  simp only [jointKeyWorld, StateT.run_mk, core h s, Functor.map_map, keyJointRisk_mergeSetup]
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem keyJointRisk_setup (D : C.Coalition) {q : ι} (hq : CellInClass prims .prssSetup q)
    (s : KeyJointState hs C) :
    keyJointRisk prims D (.inl (.inl (.inr (.inl q)))) s = false ∧
      keyJointRisk prims D (.inr (.inr (.inl q))) s = false := by
  have hn : ¬ ∃ k, prims.streamCell k = q := by
    rintro ⟨k, rfl⟩
    simp [cellInClass_setupCell, queryClass] at hq
  simp only [keyJointRisk, usedCell_of_not prims s hn, and_self]

/-- A setup call reads the cell of `h` and writes it back to `h`. -/
theorem jointHash_setup {q : ι} (hq : CellInClass prims .prssSetup q) (h : hs.QueryCache)
    (s : KeyJointState hs C) :
    (jointHash prims false q).run (mergeSetup prims h s) =
      (fun z => (z.1, mergeSetup prims z.2 s)) <$> (prims.hashAnswer q).run h := by
  have hcell : setupCell prims q = true := by simp [setupCell, hq]
  have hhash : (prims.hashAnswer q).run (mergeCache prims h s.hash) =
      (fun z => (z.1, mergeCache prims z.2 s.hash)) <$> (prims.hashAnswer q).run h :=
    hashAnswer_map prims q (fun c => mergeCache prims c s.hash) h (mergeCache_read_setup prims hcell h s.hash)
      (fun v => mergeCache_write_setup prims hcell h s.hash v)
  simp only [jointHash, StateT.run_mk, Bool.false_eq_true, ↓reduceIte, onJointHash, mergeSetup, hhash,
    Functor.map_map]

/-- A setup call on the counted copy under `jointKeyWorld` from `mergeSetup h s` is the lazy random
oracle on `h`. -/
theorem jointKeyWorld_setup_counted (D : C.Coalition) {q : ι} (hq : CellInClass prims .prssSetup q)
    (h : hs.QueryCache) (s : KeyJointState hs C) :
    (jointKeyWorld prims D false (.inl (.inl (.inr (.inl q))))).run (mergeSetup prims h s) =
      (fun z => (z.1, mergeSetup prims z.2 s)) <$> (prims.hashAnswer q).run h := by
  simp only [jointKeyWorld, StateT.run_mk, jointKeyWorldCore, jointLocal, jointHash_setup prims hq,
    Functor.map_map, (keyJointRisk_setup prims D hq _).1, Bool.or_false]
  rfl

/-- A setup call on the free copy under `jointKeyWorld` from `mergeSetup h s` is the lazy random
oracle on `h`. -/
theorem jointKeyWorld_setup_free (D : C.Coalition) {q : ι} (hq : CellInClass prims .prssSetup q)
    (h : hs.QueryCache) (s : KeyJointState hs C) :
    (jointKeyWorld prims D false (.inr (.inr (.inl q)))).run (mergeSetup prims h s) =
      (fun z => (z.1, mergeSetup prims z.2 s)) <$> (prims.hashAnswer q).run h := by
  simp only [jointKeyWorld, StateT.run_mk, jointKeyWorldCore, jointLocal, jointHash_setup prims hq,
    Functor.map_map, (keyJointRisk_setup prims D hq _).2, Bool.or_false]
  rfl

/-! ## The run of a computation under the partition -/

/-- A setup call under `slotHandler`, run on the local oracles of the world, is the lazy random
oracle on the outer cache and keeps the private state. -/
theorem slotHandler_setup_run {q : ι} (s : KeyJointState hs C) (h : hs.QueryCache) :
    (simulateQ prims.localAnswer ((liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C)
      (.inr (.inl q)))) : StateT (KeyJointState hs C) (OracleComp (LocalSpec hs C)) _).run s)).run h =
      (fun z => ((z.1, s), z.2)) <$> (prims.hashAnswer q).run h := by
  simp only [StateT.run_monadLift, monadLift_self]
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query, simulateQ_pure, StateT.run_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- Another call under `slotHandler`, run on the local oracles of the world, is the step of
`jointKeyWorld` on the private state and keeps the outer cache. -/
theorem slotHandler_other_run (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (hset : ¬ SetupQuery prims t) (s : KeyJointState hs C) (h : hs.QueryCache) :
    (simulateQ prims.localAnswer ((slotHandler prims D t).run s)).run h =
      (fun z => (z, h)) <$> (jointKeyWorld prims D false t).run s := by
  have e : (slotHandler prims D t).run s =
      liftComp ((jointKeyWorld prims D false t).run s) (LocalSpec hs C) := by
    rcases t with ((u | q | x) | p) | (u | q | x)
    all_goals first
      | (have hq : ¬ CellInClass prims .prssSetup q := by simpa [SetupQuery] using hset
         simp only [slotHandler, hq, ↓reduceIte, StateT.run_mk])
      | rfl
  rw [e, simulateQ_local_sample_seedGensecurity, StateT.run_lift, map_eq_bind_pure_comp]
  rfl

/-- One query under the partition, for a continuation with the partition. -/
theorem partition_step (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (hp : ¬ WorldProgramQuery t) {β : Type} (f : (WorldSpec (RoSpec hs C)).Range t →
      OracleComp (WorldSpec (RoSpec hs C)) β)
    (hf : ∀ u h s, (simulateQ (jointKeyWorld prims D false) (f u)).run (mergeSetup prims h s) =
      (fun z => (z.1.1, mergeSetup prims z.2 z.1.2)) <$>
        (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D) (f u)).run s)).run h)
    (h : hs.QueryCache) (s : KeyJointState hs C) :
    (simulateQ (jointKeyWorld prims D false) (liftM (OracleSpec.query t) >>= f)).run
        (mergeSetup prims h s) =
      (fun z => (z.1.1, mergeSetup prims z.2 z.1.2)) <$>
        (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D)
          (liftM (OracleSpec.query t) >>= f)).run s)).run h := by
  simp only [StateT.run_bind, simulateQ_bind, simulateQ_spec_query]
  by_cases hset : SetupQuery prims t
  · rcases t with ((u | q | x) | p) | (u | q | x)
    all_goals try exact (hset : False).elim
    · have hq : CellInClass prims .prssSetup q := hset
      rw [jointKeyWorld_setup_counted prims D hq h s]
      simp only [slotHandler, hq, ↓reduceIte]
      rw [slotHandler_setup_run, bind_map_left, bind_map_left, map_bind]
      exact bind_congr fun z => hf z.1 z.2 s
    · have hq : CellInClass prims .prssSetup q := hset
      rw [jointKeyWorld_setup_free prims D hq h s]
      simp only [slotHandler, hq, ↓reduceIte]
      rw [slotHandler_setup_run, bind_map_left, bind_map_left, map_bind]
      exact bind_congr fun z => hf z.1 z.2 s
  · rw [frames_jointKeyWorld prims D t hset hp h s, slotHandler_other_run prims D t hset s h,
      bind_map_left, bind_map_left, map_bind]
    exact bind_congr fun z => hf z.1 h z.2

/-- The partition. A computation with no programming call, run under `jointKeyWorld` from
`mergeSetup h s`, is its run under `slotHandler` from `s` on the local oracles of the world from
`h`, with the outer cache merged back. -/
theorem partition_run (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hp : AllQueriesSatisfy oa fun t => ¬ WorldProgramQuery t) (h : hs.QueryCache)
    (s : KeyJointState hs C) :
    (simulateQ (jointKeyWorld prims D false) oa).run (mergeSetup prims h s) =
      (fun z => (z.1.1, mergeSetup prims z.2 z.1.2)) <$>
        (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D) oa).run s)).run h := by
  induction oa using OracleComp.inductionOn generalizing h s with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    exact partition_step prims D t hp.1 k (fun u h s => ih u (hp.2 u) h s) h s

/-! ## A phase of a setup under the partition -/

section Phase

variable {E : Type}

/-- A local call of an honest operator in a setup, namely a private draw or a call of the class
`prssSetup`. -/
def SetupLocal : (LocalSpec hs C).Domain → Prop
  | .inl _ => True
  | .inr (.inl q) => CellInClass prims .prssSetup q
  | .inr (.inr _) => False

/-- A call on the free copy that `SetupLocal` allows. -/
def HonestSetup : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr t => SetupLocal prims t
  | _ => False

theorem sample_run (D : C.Coalition) (n : unifSpec.Domain) (priv : KeyJointState hs C)
    (h : hs.QueryCache) :
    (simulateQ prims.localAnswer ((slotHandler prims D (.inr (.inl n))).run priv)).run h =
      (fun z => ((z.1, priv), z.2)) <$> (prims.worldAnswer (.inr (.inl n))).run h := by
  simp only [slotHandler, StateT.run_mk, simulateQ_local_sample_seedGensecurity, StateT.run_lift]
  simp [jointKeyWorld, jointKeyWorldCore, jointLocal, onJointHash, keyJointRisk, unifFwdImpl,
    Primitives.localAnswer]

theorem setupFree_run (D : C.Coalition) {q : ι} (hq : CellInClass prims .prssSetup q)
    (priv : KeyJointState hs C) (h : hs.QueryCache) :
    (simulateQ prims.localAnswer ((slotHandler prims D (.inr (.inr (.inl q)))).run priv)).run h =
      (fun z => ((z.1, priv), z.2)) <$> (prims.worldAnswer (.inr (.inr (.inl q)))).run h := by
  simp only [slotHandler, hq, ↓reduceIte]
  rw [slotHandler_setup_run]
  rfl

/-- A computation of the honest operators with only setup calls, under `slotHandler` and the local
oracles of the world, is its run in the world and keeps the private state. -/
theorem honest_run (D : C.Coalition) {β : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) β)
    (hX : AllQueriesSatisfy X (HonestSetup prims)) (priv : KeyJointState hs C) (h : hs.QueryCache) :
    (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D) X).run priv)).run h =
      (fun z => ((z.1, priv), z.2)) <$> (simulateQ prims.worldAnswer X).run h := by
  induction X using OracleComp.inductionOn generalizing h with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hX
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have step : (simulateQ prims.localAnswer ((slotHandler prims D t).run priv)).run h =
        (fun z => ((z.1, priv), z.2)) <$> (prims.worldAnswer t).run h := by
      rcases t with ((u | q | x) | p) | (u | q | x)
      all_goals try exact (hX.1 : False).elim
      · exact sample_run prims D u priv h
      · exact setupFree_run prims D hX.1 priv h
    rw [step, bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 (hX.2 z.1) z.2

/-- A query of the program of an operator whose local part is a setup call. -/
def PartySetup {κ : Type} {G : OracleSpec κ} : (PartySpec (RoSpec hs C) C E G).Domain → Prop
  | .inl (.inl t) => SetupLocal prims t
  | _ => True

/-- A step whose continuations make only setup calls. -/
def StepSetup {α : Type} : Step (RoSpec hs C) C E RealSpec α → Prop
  | .done _ => True
  | .wait _ k => ∀ m, AllQueriesSatisfy (k m) (PartySetup prims (E := E) (G := RealSpec))
  | .call _ k => ∀ r, AllQueriesSatisfy (k r) (PartySetup prims (E := E) (G := RealSpec))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem advance_setup {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option α))
    (hp : AllQueriesSatisfy p (PartySetup prims (E := E) (G := RealSpec))) :
    AllQueriesSatisfy (advance p) (SetupLocal prims) := by
  induction p using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rcases t with (t | outbox) | input
    · change AllQueriesSatisfy
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun r => advance (k r)) _
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff (spec := LocalSpec hs C) t _).2 hp.1)
        fun r => ih r (hp.2 r)
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem advance_stepSetup {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option α))
    (hp : AllQueriesSatisfy p (PartySetup prims (E := E) (G := RealSpec))) :
    ∀ z ∈ support (advance p), StepSetup prims z := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro z hz
    change z ∈ support (pure (Step.done x) : OracleComp (LocalSpec hs C) _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [StepSetup]
  | query_bind t k ih =>
    intro z hz
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rcases t with (t | outbox) | input
    · change z ∈ support
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun r => advance (k r)) at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      exact ih r (hp.2 r) z hz
    · change z ∈ support (pure (Step.wait outbox k) : OracleComp (LocalSpec hs C) _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [StepSetup]
      exact hp.2
    · exact input.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_setup {β : Type} {oa : OracleComp (LocalSpec hs C) β}
    (h : AllQueriesSatisfy oa (SetupLocal prims)) : AllQueriesSatisfy (free oa) (HonestSetup prims) :=
  AllQueriesSatisfy.simulateQ h fun t ht =>
    (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inr t) _).2 ht

/-- The next honest steps of a round on the real network, after the messages `sent` of the
coalition. -/
def nextSteps {α : Type} (D : C.Coalition) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (sent : C.Party → C.Party → Option (Msg E)) :
    OracleComp (WorldSpec (RoSpec hs C)) (C.Party → Step (RoSpec hs C) C E RealSpec α) :=
  OverPermutation.sequenceFin fun j => match steps j with
    | .done out => pure (Step.done out)
    | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
        worldRoles.honest (advance (resume fun k => if k ∈ D.1 then sent k j else (steps k).delivered j))
    | .call _ _ => pure (Step.done none)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem stepRound_real {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    stepRound worldRoles D A st steps =
      worldRoles.adversary (A.round st fun c i => if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none) >>=
        fun r => nextSteps D steps r.2 >>= fun steps' => pure (r.1, steps', r.2) := by
  unfold stepRound nextSteps
  refine bind_congr fun r => ?_
  rcases r with ⟨s, sent⟩
  refine congrArg (fun x => x >>= fun steps' => pure (s, steps', sent)) ?_
  refine congrArg OverPermutation.sequenceFin (funext fun j => ?_)
  cases steps j with
  | done out => rfl
  | wait outbox resume => congr!
  | call input resume => rfl

theorem sequenceFin_setup {κ : Type} {spec : OracleSpec κ} {P : κ → Prop} {β : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec β), (∀ i, AllQueriesSatisfy (f i) P) →
      AllQueriesSatisfy (OverPermutation.sequenceFin f) P := by
  intro n
  induction n with
  | zero => intro f _; exact allQueriesSatisfy_pure _ _
  | succ n ih =>
    intro f hf
    rw [OverPermutation.sequenceFin]
    exact allQueriesSatisfy_bind (hf 0) fun _ => allQueriesSatisfy_bind (ih _ fun i => hf i.succ) fun _ =>
      allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem nextSteps_setup {α : Type} (D : C.Coalition) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (hsteps : ∀ i, StepSetup prims (steps i)) (sent : C.Party → C.Party → Option (Msg E)) :
    AllQueriesSatisfy (nextSteps D steps sent) (HonestSetup prims) := by
  refine sequenceFin_setup _ fun j => ?_
  have hj := hsteps j
  split
  · exact allQueriesSatisfy_pure _ _
  · rename_i heq
    rw [heq] at hj
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact free_setup prims (advance_setup prims _ (hj _))
  · exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem nextSteps_stepSetup {α : Type} (D : C.Coalition) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (hsteps : ∀ i, StepSetup prims (steps i)) (sent : C.Party → C.Party → Option (Msg E))
    (steps' : C.Party → Step (RoSpec hs C) C E RealSpec α) (h' : steps' ∈ support (nextSteps D steps sent)) :
    ∀ i, StepSetup prims (steps' i) := by
  intro i
  have hi := mem_support_sequenceFin_oc _ steps' h' i
  have hpi := hsteps i
  revert hi hpi
  cases steps i with
  | done out =>
    intro hi _
    simp only [support_pure, Set.mem_singleton_iff] at hi
    rw [hi]
    simp only [StepSetup]
  | wait outbox resume =>
    intro hi hpi
    dsimp only at hi
    split_ifs at hi
    · simp only [support_pure, Set.mem_singleton_iff] at hi
      rw [hi]
      simp only [StepSetup]
    · exact advance_stepSetup prims _ (hpi _) _ (support_simulateQ_subset _ _ hi)
  | call input resume => exact input.elim

/-- A program of an operator whose local calls are setup calls. -/
def SetupM {κ : Type} {G : OracleSpec κ} {α : Type} (x : PartyM (RoSpec hs C) C E G α) : Prop :=
  AllQueriesSatisfy x.run (PartySetup prims (E := E) (G := G))

section SetupM

variable {prims} {κ : Type} {G : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.pure {α : Type} (a : α) :
    SetupM prims (E := E) (G := G) (Pure.pure a : PartyM (RoSpec hs C) C E G α) := by
  unfold SetupM
  rw [OptionT.run_pure]
  exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.failure {α : Type} :
    SetupM prims (E := E) (G := G) (Alternative.failure : PartyM (RoSpec hs C) C E G α) := by
  unfold SetupM
  rw [OptionT.run_failure]
  exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.bind {α β : Type} {x : PartyM (RoSpec hs C) C E G α}
    {f : α → PartyM (RoSpec hs C) C E G β} (hx : SetupM prims x)
    (hf : ∀ a, SetupM prims (f a)) : SetupM prims (x >>= f) := by
  unfold SetupM at *
  rw [OptionT.run_bind]
  refine allQueriesSatisfy_bind hx fun o => ?_
  cases o with
  | none => exact allQueriesSatisfy_pure _ _
  | some a => exact hf a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.localStep {β : Type} {oa : OracleComp (LocalSpec hs C) β}
    (h : AllQueriesSatisfy oa (SetupLocal prims)) :
    SetupM prims (E := E) (G := G) (Dkg.localStep oa) := by
  unfold SetupM Dkg.localStep
  simp only [OptionT.run_lift]
  refine allQueriesSatisfy_bind (AllQueriesSatisfy.simulateQ h fun t ht => ?_) fun _ =>
    allQueriesSatisfy_pure _ _
  rw [ThresholdLeanXmss.Dkg.liftM_query_party]
  exact (allQueriesSatisfy_query_iff (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inl t)) _).2 ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.sample {β : Type} (pc : ProbComp β) :
    SetupM prims (E := E) (G := G) (Dkg.localStep (liftComp pc (LocalSpec hs C))) := by
  refine SetupM.localStep (AllQueriesSatisfy.simulateQ
    (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) pc) fun t _ => ?_)
  exact (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inl t) _).2 trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.exchange (outbox : Mail C E) :
    SetupM prims (G := G) (Dkg.exchange (hs := RoSpec hs C) outbox) := by
  unfold SetupM Dkg.exchange
  simp only [OptionT.run_bind, OptionT.run_lift]
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind
    ((allQueriesSatisfy_query_iff (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inr outbox)) _).2
      trivial) fun _ => allQueriesSatisfy_pure _ _) fun inbox => ?_
  rcases inbox with _ | x
  · exact allQueriesSatisfy_pure _ _
  · dsimp only [Option.elim]
    split_ifs
    exacts [SetupM.failure (E := E) (G := G) (α := Mail C E), SetupM.pure (E := E) (G := G) x]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SetupM.require (c : Prop) :
    SetupM prims (E := E) (G := G) (Dkg.require (hs := RoSpec hs C) (C := C) c) := by
  unfold Dkg.require
  split_ifs
  · exact SetupM.pure _
  · exact SetupM.failure

end SetupM

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup hash of `real` of the class `prssSetup` makes only setup calls. -/
theorem setupHash_setup (q : Dkg.SetupQuery C) (hq : queryClass q = .prssSetup)
    (oa : OracleComp (unifSpec + hs) Seed) (h : setupCall prims.real q = some oa) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa) (SetupLocal prims) := by
  have hb : IsQueryBoundP (Dkg.liftStreams (C := C) oa) (fun t => ¬ SetupLocal prims t) 0 := by
    rw [prims.setup_eq q oa h]
    simp only [liftStreams, simulateQ_map, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun hn => absurd ((cellInClass_setupCell prims _ q).2 hq) hn
  exact ((isQueryBoundP_zero_iff _ _).1 hb).mono fun _ h => h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem deriveKeys_setup (i : C.Party) (view : C.Party → Parts C) :
    AllQueriesSatisfy (deriveKeys prims.hash .prss i view) (SetupLocal prims) := by
  have hd : ∀ k l, AllQueriesSatisfy (prims.hash.derive .prss k l) (SetupLocal prims) :=
    fun k l => setupHash_setup prims (.derive .prss k l) rfl _ rfl
  unfold deriveKeys
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_bind
    (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun T => ?_) _) fun _ =>
    allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun j => ?_) _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _
  · split_ifs
    · exact hd _ _
    · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · exact hd _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitRevealEcho_setup (i : C.Party) (own : Parts C) :
    SetupM prims (E := E) (G := RealSpec) (commitRevealEcho prims.hash .prss i own) := by
  have hc : ∀ a b l, AllQueriesSatisfy (prims.hash.commit .prss a b l) (SetupLocal prims) :=
    fun a b l => setupHash_setup prims (.commit .prss a b l) rfl _ rfl
  have hshared : ∀ l, AllQueriesSatisfy (prims.hash.sharedKeys .prss l) (SetupLocal prims) :=
    fun l => setupHash_setup prims (.sharedKeys .prss l) rfl _ rfl
  unfold commitRevealEcho
  refine SetupM.bind (SetupM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun _ => hc _ _ _) _)) fun commitments => ?_
  refine SetupM.bind (SetupM.exchange _) fun committed => ?_
  refine SetupM.bind (SetupM.exchange _) fun revealed => ?_
  refine SetupM.bind (SetupM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun _ => hc _ _ _) _)) fun opens => ?_
  refine SetupM.bind (SetupM.require _) fun _ => ?_
  refine SetupM.bind (SetupM.localStep (deriveKeys_setup prims _ _)) fun keys => ?_
  refine SetupM.bind (SetupM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun _ => hshared _) _)) fun shared => ?_
  refine SetupM.bind (SetupM.exchange _) fun received => ?_
  refine SetupM.bind (SetupM.require _) fun _ => ?_
  exact SetupM.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest program of one PRSS setup makes only setup calls. -/
theorem setupKeys_setup (i : C.Party) : SetupM prims (E := E) (G := RealSpec) (setupKeys prims .prss i) := by
  unfold setupKeys setupWith
  exact SetupM.bind (SetupM.sample _) fun own => SetupM.bind (commitRevealEcho_setup prims i own) fun _ =>
    SetupM.pure _

/-- One round of a phase of a setup. The run of the round of `A` under `slotHandler` is the round of
an adversary `R` whose round is the round of `A` under `slotHandler`, with the private state embedded
in the state of `R` by `emb`. -/
theorem stepRound_coupling {α : Type} (D : C.Coalition) (A R : NetAdversary (RoSpec hs C) C E)
    (emb : KeyJointState hs C → A.State → R.State)
    (hR : ∀ priv st sent, R.round (emb priv st) sent = (fun r => (emb r.2 r.1.1, r.1.2)) <$>
      (simulateQ (slotHandler prims D) (worldRoles.adversary (A.round st sent))).run priv)
    (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (hsteps : ∀ i, StepSetup prims (steps i)) (priv : KeyJointState hs C) (h : hs.QueryCache) :
    (fun z => ((emb z.1.2 z.1.1.1, z.1.1.2.1, z.1.1.2.2), z.2)) <$>
      (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D)
        (stepRound worldRoles D A st steps)).run priv)).run h =
      (simulateQ prims.worldAnswer (stepRound worldRoles D R (emb priv st) steps)).run h := by
  rw [stepRound_real, stepRound_real]
  simp only [simulateQ_bind, StateT.run_bind]
  rw [ThresholdLeanXmssSecurity.simulateQ_world_adversary', hR]
  rw [simulateQ_map, StateT.run_map, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  rw [honest_run prims D _ (nextSteps_setup prims D steps hsteps _), bind_map_left, map_bind]
  refine bind_congr fun y => ?_
  simp

theorem mem_support_twoLevel (D : C.Coalition) {β : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) β)
    (priv : KeyJointState hs C) (h : hs.QueryCache) (p : (β × KeyJointState hs C) × hs.QueryCache)
    (hp : p ∈ support ((simulateQ prims.localAnswer ((simulateQ (slotHandler prims D) X).run priv)).run h)) :
    p.1.1 ∈ support X := by
  have h1 : p.1 ∈ support ((simulateQ (slotHandler prims D) X).run priv) :=
    support_simulateQ_run'_subset prims.localAnswer _ h (by
      rw [StateT.run'_eq, support_map]
      exact ⟨p, hp, rfl⟩)
  exact support_simulateQ_run'_subset (slotHandler prims D) X priv (by
    rw [StateT.run'_eq, support_map]
    exact ⟨p.1, h1, rfl⟩)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem stepRound_stepSetup {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E) (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (hsteps : ∀ i, StepSetup prims (steps i))
    (z : A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option (Msg E)))
    (hz : z ∈ support (stepRound worldRoles D A st steps)) : ∀ i, StepSetup prims (z.2.1 i) := by
  rw [stepRound_real, mem_support_bind_iff] at hz
  obtain ⟨r, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨steps', hsteps', hz⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact nextSteps_stepSetup prims D steps hsteps _ steps' hsteps'

/-- The rounds of a phase of a setup under `slotHandler` are the rounds of `R`. -/
theorem executeRounds_coupling {α : Type} (D : C.Coalition)
    (A R : NetAdversary (RoSpec hs C) C E) (emb : KeyJointState hs C → A.State → R.State)
    (hR : ∀ priv st sent, R.round (emb priv st) sent = (fun r => (emb r.2 r.1.1, r.1.2)) <$>
      (simulateQ (slotHandler prims D) (worldRoles.adversary (A.round st sent))).run priv) :
    ∀ (fuel : ℕ) (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
      (∀ i, StepSetup prims (steps i)) → ∀ (priv : KeyJointState hs C) (h : hs.QueryCache),
        (fun z => ((emb z.1.2 z.1.1.1, z.1.1.2), z.2)) <$>
          (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D)
            (executeRounds worldRoles D A fuel st steps)).run priv)).run h =
          (simulateQ prims.worldAnswer (executeRounds worldRoles D R fuel (emb priv st) steps)).run h
  | 0, st, steps, _, priv, h => by simp [executeRounds]
  | fuel + 1, st, steps, hsteps, priv, h => by
    simp only [executeRounds]
    split_ifs with hdone
    · simp
    · rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        ← stepRound_coupling prims D A R emb hR st steps hsteps priv h, bind_map_left, map_bind]
      refine bind_congr_of_forall_mem_support _ fun z hz => ?_
      exact executeRounds_coupling D A R emb hR fuel z.1.1.1 z.1.1.2.1
        (stepRound_stepSetup prims D A st steps hsteps z.1.1 (mem_support_twoLevel prims D _ priv h z hz))
        z.1.2 z.2

/-- A phase of a setup, whose honest programs make only setup calls, under `slotHandler` is the
phase of `R`. -/
theorem executePhase_coupling {α : Type} (D : C.Coalition)
    (A R : NetAdversary (RoSpec hs C) C E) (emb : KeyJointState hs C → A.State → R.State)
    (hR : ∀ priv st sent, R.round (emb priv st) sent = (fun r => (emb r.2 r.1.1, r.1.2)) <$>
      (simulateQ (slotHandler prims D) (worldRoles.adversary (A.round st sent))).run priv)
    (fuel : ℕ) (st : A.State) (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (hprog : ∀ i, AllQueriesSatisfy (program i).run (PartySetup prims (E := E) (G := RealSpec)))
    (priv : KeyJointState hs C) (h : hs.QueryCache) :
    (fun z => ((emb z.1.2 z.1.1.1, z.1.1.2), z.2)) <$>
      (simulateQ prims.localAnswer ((simulateQ (slotHandler prims D)
        (executePhase worldRoles D A fuel st program)).run priv)).run h =
      (simulateQ prims.worldAnswer (executePhase worldRoles D R fuel (emb priv st) program)).run h := by
  have hstart : AllQueriesSatisfy (startSteps worldRoles D program) (HonestSetup prims) := by
    refine sequenceFin_setup _ fun i => ?_
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact free_setup prims (advance_setup prims _ (hprog i))
  unfold executePhase
  simp only [simulateQ_bind, StateT.run_bind]
  rw [honest_run prims D _ hstart priv h, bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  have hsteps : ∀ i, StepSetup prims (z.1 i) := by
    have hz' : z.1 ∈ support (startSteps worldRoles D program) :=
      support_simulateQ_run'_subset prims.worldAnswer _ h (by
        rw [StateT.run'_eq, support_map]
        exact ⟨z, hz, rfl⟩)
    intro i
    have hi := mem_support_sequenceFin_oc _ z.1 hz' i
    split_ifs at hi
    · simp only [support_pure, Set.mem_singleton_iff] at hi
      rw [hi]
      simp only [StepSetup]
    · exact advance_stepSetup prims _ (hprog i) _ (support_simulateQ_subset _ _ hi)
  exact executeRounds_coupling prims D A R emb hR fuel st z.1 hsteps priv z.2

end Phase

/-! ## Helpers of the reduction view -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem allQueries_of_noCall {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall WorldProgramQuery oa) : AllQueriesSatisfy oa fun t => ¬ WorldProgramQuery t :=
  (isQueryBoundP_zero_iff _ _).1 ((isQueryBoundP_congr_pred fun _ => not_not).2 ((noCall_iff _ _).1 h))

theorem bind_map_congr {α β γ : Type} {m₁ : ProbComp α} {m₂ : ProbComp β} {φ : β → α} {f : α → ProbComp γ}
    {g : β → ProbComp γ} (h : m₁ = φ <$> m₂) (hfg : ∀ b, f (φ b) =ᵈ g b) : m₁ >>= f =ᵈ m₂ >>= g := by
  subst h
  rw [bind_map_left]
  exact EvalDistEq.bind_congr EvalDistEq.rfl hfg

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An adversary whose rounds from `st` are idle keeps `st` through a phase. -/
theorem executePhase_idle {E α : Type} (D : C.Coalition) (R : NetAdversary (RoSpec hs C) C E) (st : R.State)
    (hR : ∀ sent, R.round st sent = pure (st, fun _ _ => none)) (fuel : ℕ)
    (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) :
    ∀ r ∈ support (executePhase worldRoles D R fuel st program), r.1 = st := by
  have rounds : ∀ (fuel : ℕ) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
      ∀ r ∈ support (executeRounds worldRoles D R fuel st steps), r.1 = st := by
    intro fuel
    induction fuel with
    | zero =>
      intro steps r hr
      simp only [executeRounds, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
    | succ fuel ih =>
      intro steps r hr
      simp only [executeRounds] at hr
      split_ifs at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        rw [hr]
      · rw [mem_support_bind_iff] at hr
        obtain ⟨z, hz, hr⟩ := hr
        rw [stepRound_real, hR, mem_support_bind_iff] at hz
        obtain ⟨p, hp, hz⟩ := hz
        have hp' : p = (st, fun _ _ => none) := by simpa [worldRoles, counted, ofLocal] using hp
        subst hp'
        rw [mem_support_bind_iff] at hz
        obtain ⟨steps', -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ih steps' r hr
  intro r hr
  unfold executePhase at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨steps, -, hr⟩ := hr
  exact rounds fuel steps r hr

/-! ## A discarded computation in the world -/

/-- A computation of the world with no programming call keeps its law when a computation with no
programming call and an unused result runs before it, from each cache. It is stated for
`worldAnswer`. -/
def DiscardAnswer : Prop :=
  ∀ {α : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α) (Y : OracleComp (WorldSpec (RoSpec hs C)) Bool)
    (cache : hs.QueryCache), NoCall WorldProgramQuery X → NoCall WorldProgramQuery Y →
      (simulateQ prims.worldAnswer (X >>= fun _ => Y)).run' cache =ᵈ
        (simulateQ prims.worldAnswer Y).run' cache

/-- The calls of the world on the local oracles. A programming call, which no computation here
makes, answers `false`. -/
def toLocal : QueryImpl (WorldSpec (RoSpec hs C)) (OracleComp (LocalSpec hs C)) := fun t =>
  match t with
  | .inl (.inl t) => liftM (OracleSpec.query (spec := LocalSpec hs C) t)
  | .inl (.inr _) => pure false
  | .inr t => liftM (OracleSpec.query (spec := LocalSpec hs C) t)

/-- With no programming call, the world is the local oracles of both copies. -/
theorem world_toLocal {α : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hX : AllQueriesSatisfy X fun t => ¬ WorldProgramQuery t) :
    simulateQ prims.worldAnswer X = simulateQ prims.localAnswer (simulateQ toLocal X) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hX
    simp only [simulateQ_bind, simulateQ_spec_query]
    rcases t with (t | x) | t
    · simp only [toLocal, simulateQ_spec_query]
      exact bind_congr fun u => ih u (hX.2 u)
    · exact absurd trivial hX.1
    · simp only [toLocal, simulateQ_spec_query]
      exact bind_congr fun u => ih u (hX.2 u)

/-- From each cache, a computation with no programming call whose result is unused can be dropped
before a computation with no programming call. This is lazy sampling. The two computations commute,
and then the first one runs last and is discarded. -/
theorem discardAnswer : DiscardAnswer prims := by
  intro α X Y cache hX hY
  have hXY : AllQueriesSatisfy (X >>= fun _ => Y) fun t => ¬ WorldProgramQuery t :=
    allQueriesSatisfy_bind (allQueries_of_noCall hX) fun _ => allQueries_of_noCall hY
  rw [world_toLocal prims _ hXY, world_toLocal prims Y (allQueries_of_noCall hY), simulateQ_bind]
  have hswap := sameRun_swap prims (simulateQ toLocal X) (simulateQ toLocal Y) (fun _ b => pure b) cache
  simp only [bind_pure] at hswap
  rw [StateT.run'_eq, StateT.run'_eq]
  refine (hswap.map Prod.fst).trans ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr EvalDistEq.rfl fun a => ?_
  simp only [map_pure, Function.comp_apply]
  exact EvalDistEq.bind_const _ _

/-! ## No programming call in the hybrid game -/

section NoProgram

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- A program on the state of the game that makes no programming call from each state. -/
def NoProg {σ α : Type} (m : WorldM hs C σ α) : Prop := ∀ s, NoCall WorldProgramQuery (m.run s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.bind {σ α β : Type} {m : WorldM hs C σ α} {f : α → WorldM hs C σ β} (hm : NoProg m)
    (hf : ∀ a, NoProg (f a)) : NoProg (m >>= f) := fun s => by
  rw [StateT.run_bind]
  exact noCall_bind _ (hm s) fun p => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.pure {σ α : Type} (a : α) : NoProg (Pure.pure a : WorldM hs C σ α) := fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.lift {σ α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α} (h : NoCall WorldProgramQuery oa) :
    NoProg (StateT.lift oa : WorldM hs C σ α) := fun s => by
  rw [StateT.run_lift]
  exact noCall_bind _ h fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.get {σ : Type} : NoProg (get : WorldM hs C σ (RealState C σ)) := fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.set {σ : Type} (s' : RealState C σ) : NoProg (set s' : WorldM hs C σ PUnit) :=
  fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoProg.modify {σ : Type} (f : RealState C σ → RealState C σ) : NoProg (modify f : WorldM hs C σ PUnit) :=
  fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_wrongOutput (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    NoCall WorldProgramQuery (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs)) :=
  GameCount.wrongOutput_noCall prims D WorldProgramQuery (fun t ht hp => by
    rcases t with (_ | _) | _ <;> simp_all [GameCount.MonitorCall, WorldProgramQuery]) keys tree outputs

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_fixedTreeRun (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    NoProg (fixedTreeRun prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net tree) := by
  unfold fixedTreeRun
  refine NoProg.get.bind fun s => (NoProg.lift (Collision.noProgram_free _)).bind fun fresh =>
    (NoProg.lift (Collision.noProgram_executePhase D net _ _ _)).bind fun r => ?_
  obtain ⟨state, outputs⟩ := r
  refine (NoProg.lift (noProgram_wrongOutput prims D _ tree _)).bind fun _ =>
    (NoProg.lift (Collision.noProgram_voteRound D net _ _)).bind fun r' => ?_
  obtain ⟨state', ok⟩ := r'
  exact NoProg.set _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_fixedTreeRuns (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, NoProg (fixedTreeRuns prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D
      net tree count)
  | 0 => NoProg.pure _
  | count + 1 => by
    unfold fixedTreeRuns
    refine NoProg.get.bind fun s => ?_
    split_ifs
    · exact (noProg_fixedTreeRun prims K circuits settings runLimit j D net tree).bind fun _ =>
        noProg_fixedTreeRuns j D net tree count
    · exact NoProg.pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_topLoop (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    ∀ count, NoProg (topLoop prims K circuits settings runLimit j D net count)
  | 0 => NoProg.pure _
  | count + 1 => by
    unfold topLoop
    refine NoProg.get.bind fun s => ?_
    split_ifs
    · exact (noProg_fixedTreeRun prims K circuits settings runLimit j D net .top).bind fun _ =>
        noProg_topLoop j D net count
    · exact NoProg.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_simulateQ {σ κ : Type} {spec : OracleSpec κ} {α : Type}
    (impl : QueryImpl spec (WorldM hs C σ)) (h : ∀ t, NoProg (impl t))
    (oa : OracleComp spec α) : NoProg (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact NoProg.pure _
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    exact (h t).bind fun u => ih u

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_fixedTreeRequest (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    NoProg (fixedTreeRequest prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net b) := by
  unfold fixedTreeRequest
  refine (noProg_fixedTreeRuns prims K circuits settings runLimit j D net _ 1).bind fun _ =>
    NoProg.get.bind fun s => ?_
  split
  · exact (NoProg.lift (Collision.noProgram_free _)).bind fun _ => NoProg.pure _
  · exact NoProg.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_signRequest {σ : Type} (D : C.Coalition) (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    NoProg (signRequest worldRoles prims.hash D i leafIndex request : WorldM hs C σ _) := by
  unfold signRequest
  refine (NoProg.modify _).bind fun _ => NoProg.get.bind fun s =>
    (NoProg.lift (Collision.noProgram_free _)).bind fun p => ?_
  obtain ⟨answer, log⟩ := p
  exact (NoProg.set _).bind fun _ => NoProg.pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_fixedOracles (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (request : Tsig.Request C) :
    NoProg (fixedOracles prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net request) := by
  cases request with
  | corrupt i => exact NoProg.pure _
  | tree b => exact noProg_fixedTreeRequest prims K circuits settings runLimit j D net b
  | round1 i J leafIndex message => exact noProg_signRequest prims D i leafIndex _
  | round2 i J leafIndex message parts => exact noProg_signRequest prims D i leafIndex _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_fixedSigning (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    NoProg (fixedSigning prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D A) := by
  unfold fixedSigning
  refine NoProg.get.bind fun s => ?_
  split
  · exact NoProg.pure _
  · refine (noProg_simulateQ _ (fun t => ?_) _).bind fun forgery => NoProg.get.bind fun s' =>
      NoProg.lift (Collision.noProgram_free _)
    rcases t with t | request | q
    · exact NoProg.lift (Collision.noProgram_adversary _)
    · exact noProg_fixedOracles prims K circuits settings runLimit j D A.net request
    · rcases q with _ | state
      · simp only [fixedForgeImpl]
        exact fun _ => noCall_pure _ _
      · exact NoProg.modify _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A run of `tree` adds one to the runs of `tree`. -/
theorem fixedTreeRun_runs (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    ∀ r ∈ support ((fixedTreeRun prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net
      tree).run s), r.2.runs = Function.update s.runs tree (s.runs tree + 1) := by
  intro r hr
  unfold fixedTreeRun at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc, StateT.run_set,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hr
  rfl

end NoProgram

/-! ## Phases with an operator that aborts at once -/

section Network

variable {E : Type}

/-- A program with an extra counter that erases, run from a counter and bound, is the erased program
bound to a continuation that ignores the counter. -/
theorem erases_run_bind {P : Type → Type} [Monad P] [LawfulMonad P] {σ α β : Type}
    (x : StateT σ (StateT ℕ P) α) (y : StateT σ P α) (hxy : HybridStartProof.Erases x y) (s : σ) (n : ℕ)
    (k2 : (α × σ) × ℕ → P β) (k1 : α × σ → P β) (hk : ∀ z, k2 z = k1 z.1) :
    (x.run s).run n >>= k2 = y.run s >>= k1 := by
  rw [← hxy s n, bind_map_left]
  exact bind_congr fun z => hk z

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase reads only the programs of the honest operators. -/
theorem executePhase_congr_honest {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : A.State) (p q : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (h : ∀ i, i ∉ D.1 → p i = q i) :
    executePhase worldRoles D A fuel st p = executePhase worldRoles D A fuel st q := by
  unfold executePhase startSteps
  congr 2
  funext i
  split_ifs with hi
  · rfl
  · rw [h i hi]

/-- A step that is done with no output, or that waits for a round that it aborts on an abort
frame. -/
def AbortsAtRound {α : Type} (step : Step (RoSpec hs C) C E RealSpec α) : Prop :=
  step = .done none ∨ ∃ outbox resume, step = .wait outbox resume ∧
    ∀ inbox : Mail C E, (∃ k, inbox k = some .abort) → advance (resume inbox) = pure (.done none)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The next step of an honest operator whose step aborts at the round, after an inbox with an
abort frame, is done with no output for each attached continuation. -/
theorem attach_next {α β : Type} (D : C.Coalition) (j : C.Party) (hj : j ∉ D.1)
    (k : α → PartyM (RoSpec hs C) C E RealSpec β) (step : Step (RoSpec hs C) C E RealSpec α)
    (habortsAt : AbortsAtRound step) (inbox : Mail C E) (hab : ∃ k, inbox k = some .abort) :
    (match attachStep k step with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          worldRoles.honest (advance (resume inbox))
      | .call _ _ => pure (Step.done none) :
        OracleComp (WorldSpec (RoSpec hs C)) (Step (RoSpec hs C) C E RealSpec β)) = pure (.done none) := by
  rcases habortsAt with h | ⟨outbox, resume, h, habort⟩
  · subst h
    rfl
  · subst h
    simp only [attachStep, hj, ↓reduceIte]
    rw [advance_bind]
    change worldRoles.honest (advance (resume inbox) >>= continueStep k) = _
    rw [habort inbox hab, pure_bind]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds of a phase in which an honest operator is done with no output and each other honest
step aborts at its round. The continuations attached to the steps are never run, so the rounds are
one program for each pair of continuations. -/
theorem executeRounds_dead_congr {α β : Type} (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : net.State) (v : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (k1 k2 : C.Party → α → PartyM (RoSpec hs C) C E RealSpec β)
    (i₀ : C.Party) (hi₀ : i₀ ∉ D.1) (h₀ : v i₀ = .done none) (hv : ∀ i, i ∉ D.1 → AbortsAtRound (v i))
    (hD : ∀ i, i ∈ D.1 → v i = .done none) :
    executeRounds worldRoles D net fuel st (fun i => attachStep (k1 i) (v i)) =
      executeRounds worldRoles D net fuel st (fun i => attachStep (k2 i) (v i)) := by
  have hdone : ∀ i, (attachStep (k1 i) (v i)).isDone ↔ (attachStep (k2 i) (v i)).isDone := fun i => by
    cases v i <;> rfl
  have hout : ∀ i, (attachStep (k1 i) (v i)).output = (attachStep (k2 i) (v i)).output := fun i => by
    cases v i <;> rfl
  have hdel : ∀ i, (attachStep (k1 i) (v i)).delivered = (attachStep (k2 i) (v i)).delivered := fun i => by
    cases v i <;> rfl
  cases fuel with
  | zero => simp only [executeRounds, hout]
  | succ fuel =>
    simp only [executeRounds, hdone, hout]
    split_ifs
    · rfl
    · rw [stepRound_real, stepRound_real]
      have hbox : ∀ i, (attachStep (k1 i) (v i)).outbox = (attachStep (k2 i) (v i)).outbox := fun i => by
        cases v i <;> rfl
      simp only [hbox, bind_assoc]
      refine bind_congr fun r => ?_
      have hnext : nextSteps D (fun i => attachStep (k1 i) (v i)) r.2 =
          nextSteps D (fun i => attachStep (k2 i) (v i)) r.2 := by
        unfold nextSteps
        congr 1
        funext j
        simp only [hdel]
        by_cases hj : j ∈ D.1
        · rw [hD j hj]
          rfl
        · have hab : ∃ k, (fun k => if k ∈ D.1 then r.2 k j else (attachStep (k2 k) (v k)).delivered j) k =
              some .abort :=
            ⟨i₀, by simp only [hi₀, ↓reduceIte, h₀]; rfl⟩
          rw [attach_next D j hj (k1 j) (v j) (hv j hj) _ hab, attach_next D j hj (k2 j) (v j) (hv j hj) _ hab]
      rw [hnext]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase in which an honest operator aborts at once and each honest program starts with a round
is one program for each pair of continuations of the honest programs. -/
theorem executePhase_dead_congr {α β : Type} (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : net.State) (X : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (k1 k2 : C.Party → α → PartyM (RoSpec hs C) C E RealSpec β)
    (i₀ : C.Party) (hi₀ : i₀ ∉ D.1) (hdead : X i₀ = failure) (hround : ∀ i, i ∉ D.1 → StartsWithRound (X i)) :
    executePhase worldRoles D net fuel st (fun i => X i >>= k1 i) =
      executePhase worldRoles D net fuel st (fun i => X i >>= k2 i) := by
  have hstart : ∀ k : C.Party → α → PartyM (RoSpec hs C) C E RealSpec β,
      startSteps worldRoles D (fun i => X i >>= k i) =
        OverPermutation.sequenceFin (fun i => (if i ∈ D.1 then pure (Step.done none) else free (advance (X i).run)))
          >>= fun v => pure fun i => attachStep (k i) (v i) := by
    intro k
    unfold startSteps
    rw [← sequenceFin_bind_pure]
    congr 1
    funext i
    split_ifs with hi
    · rw [pure_bind]
      rfl
    · change free (advance (X i >>= k i).run) = _
      rw [advance_bind, free_bind]
      refine bind_congr_of_forall_mem_support _ fun s hs => ?_
      have hs' := support_free_subset _ hs
      rw [continueStep_attach]
      · rfl
      · rcases hround i hi s hs' with h | ⟨outbox, resume, h, _⟩ <;> rw [h] <;> rfl
  unfold executePhase
  rw [hstart k1, hstart k2, bind_assoc, bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun v hv => ?_
  simp only [pure_bind]
  have hmem := mem_support_sequenceFin_oc _ v hv
  refine executeRounds_dead_congr D net fuel st v k1 k2 i₀ hi₀ ?_ (fun i hi => ?_) (fun i hi => ?_)
  · have h := hmem i₀
    simp only [hi₀, ↓reduceIte] at h
    have h' := support_free_subset _ h
    rw [hdead, advance_run_failure, support_pure, Set.mem_singleton_iff] at h'
    exact h'
  · have h := hmem i
    simp only [hi, ↓reduceIte] at h
    exact hround i hi _ (support_free_subset _ h)
  · have h := hmem i
    simp only [hi, ↓reduceIte, support_pure, Set.mem_singleton_iff] at h
    exact h

end Network

/-! ## One joint law of `jointKeyWorld` and a private draw -/

section Joint

/-- Two computations with one law of the result and of the state of `jointKeyWorld`, from each
state. -/
def JEq (D : C.Coalition) {α : Type} (X Y : OracleComp (WorldSpec (RoSpec hs C)) α) : Prop :=
  ∀ w : KeyJointState hs C, (simulateQ (jointKeyWorld prims D false) X).run w =ᵈ
    (simulateQ (jointKeyWorld prims D false) Y).run w

theorem JEq.of_eq {D : C.Coalition} {α : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α} (h : X = Y) :
    JEq prims D X Y := fun _ => h ▸ EvalDistEq.rfl

theorem JEq.bind {D : C.Coalition} {α β : Type} {X Y : OracleComp (WorldSpec (RoSpec hs C)) α}
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β} (h : JEq prims D X Y)
    (hfg : ∀ a, JEq prims D (f a) (g a)) : JEq prims D (X >>= f) (Y >>= g) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact (h w).bind fun p => hfg p.1 p.2

theorem JEq.bind_support {D : C.Coalition} {α β : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β} (hfg : ∀ a ∈ support X, JEq prims D (f a) (g a)) :
    JEq prims D (X >>= f) (X >>= g) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  refine EvalDistEq.bind_congr_of_support ((simulateQ (jointKeyWorld prims D false) X).run w)
    fun p hp => hfg p.1 ?_ p.2
  exact support_simulateQ_run'_subset (jointKeyWorld prims D false) X w (by
    rw [StateT.run'_eq, support_map]
    exact ⟨p, hp, rfl⟩)

theorem JEq.trans {D : C.Coalition} {α : Type} {X Y Z : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h1 : JEq prims D X Y) (h2 : JEq prims D Y Z) : JEq prims D X Z := fun w => (h1 w).trans (h2 w)

/-- A private draw on the free copy keeps the state of `jointKeyWorld`. -/
theorem jointKeyWorld_sample_run (D : C.Coalition) {α : Type} (p : ProbComp α) (w : KeyJointState hs C) :
    (simulateQ (jointKeyWorld prims D false) (free (liftComp p (LocalSpec hs C)))).run w =
      (fun a => (a, w)) <$> p := by
  induction p using OracleComp.inductionOn generalizing w with
  | pure a => simp
  | query_bind n k ih =>
    have e : free (liftComp (liftM (unifSpec.query n) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl n))) : OracleComp (WorldSpec (RoSpec hs C)) _) >>=
          fun u => free (liftComp (k u) (LocalSpec hs C)) := by
      rw [liftComp_bind, free_bind]
      rfl
    rw [e, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    simp only [jointKeyWorld, jointKeyWorldCore, jointLocal, onJointHash, keyJointRisk, unifFwdImpl,
      StateT.run_mk, Bool.or_false, map_bind, ih]
    simp

/-- A private draw on the free copy commutes with each computation in `jointKeyWorld`. -/
theorem freeDraw_commutes (D : C.Coalition) {α β γ : Type} (p : ProbComp α)
    (X : OracleComp (WorldSpec (RoSpec hs C)) β) (g : α → β → OracleComp (WorldSpec (RoSpec hs C)) γ) :
    JEq prims D (free (liftComp p (LocalSpec hs C)) >>= fun a => X >>= fun b => g a b)
      (X >>= fun b => free (liftComp p (LocalSpec hs C)) >>= fun a => g a b) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind, jointKeyWorld_sample_run, bind_map_left]
  exact EvalDistEq.bind_bind_swap p _ _

end Joint

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
