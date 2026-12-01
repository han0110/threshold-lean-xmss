module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepDerive

/-!
# Designated reads in a private cache

`desWorld Des P` is `loggedWorld` with a flag that records each call with `P`, where a free call
of `H` at a designated cell takes its answer from a private cache.
`writeWorld Des P` also does the write of the shared world at such a call.
A fresh uniform write into an empty cell that no later call programs does not change the law, so
the two worlds give one law of the result and of the flag.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof (mainCell loggedWorld_freeHash loggedWorld_countedHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

/-! ## A fresh write that nobody reads first -/

section Drop

/-- A write of a fresh uniform value by `put` into a state with `Unset` does not change the law of a
function `F` of the run that ignores the write. Each call that reads the written place samples it when
it is empty, a call with `Prog` is absent, and each other call commutes with the write and keeps
`Unset`. -/
theorem wp_dropWrite {ι σ V α : Type} {spec : OracleSpec ι} [SampleableType V] (impl : QueryImpl spec (StateT σ ProbComp))
    (put : σ → V → σ) (Unset : σ → Prop) (Reads Prog : ι → Prop)
    (hframe : ∀ t, ¬ Reads t → ¬ Prog t → ∀ s u, Unset s →
      (impl t).run (put s u) = (fun z => (z.1, put z.2 u)) <$> (impl t).run s)
    (hkeep : ∀ t, ¬ Reads t → ¬ Prog t → ∀ s, Unset s → ∀ z ∈ support ((impl t).run s), Unset z.2)
    (hread : ∀ t, Reads t → ∀ s, Unset s → (impl t).run s = ($ᵗ V) >>= fun u => (impl t).run (put s u))
    (F : α × σ → ℝ≥0∞) (hF : ∀ a s u, Unset s → F (a, put s u) = F (a, s)) (oa : OracleComp spec α)
    (hoa : NoCall Prog oa) :
    ∀ s, Unset s → wp ($ᵗ V) (fun u => wp ((simulateQ impl oa).run (put s u)) F) = wp ((simulateQ impl oa).run s) F := by
  rw [noCall_iff] at hoa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs
    simp only [simulateQ_pure, StateT.run_pure, wp_pure, hF a s _ hs, wp_const]
  | query_bind t k ih =>
    intro s hs
    rw [isQueryBoundP_query_bind_iff] at hoa
    obtain ⟨ht, hk⟩ := hoa
    have ht' : ¬ Prog t := by simpa using ht
    have hk' : ∀ u, (k u).IsQueryBoundP Prog 0 := fun u => by simpa [ht'] using hk u
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, wp_bind]
    by_cases hr : Reads t
    · rw [hread t hr s hs, wp_bind]
    · simp only [hframe t hr ht' s _ hs, wp_map, Function.comp_def]
      rw [DkgSecurityProof.wp_swap]
      exact wp_congr_of_support _ fun z hz => ih z.1 (hk' z.1) z.2 (hkeep t hr ht' s hs z hz)

end Drop

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-! ## The worlds with designated cells -/

section Worlds

variable (prims : Primitives hs C) (D : C.Coalition)

/-- `loggedWorld` with a flag that records each call with `P`, where a free call of `H` at a cell with
`Des` takes its answer from the private cache and leaves the world as it is. -/
def desWorld (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (PairState hs C) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.inl q)) =>
      if Des q then StateT.mk fun s =>
        (fun r => (r.1, (s.1, r.2, s.2.2))) <$> (hs.randomOracle q).run s.2.1
      else StateT.mk fun s => (fun r => (r.1, (r.2, s.2))) <$>
        (loggedWorld prims D (.inr (.inr (.inl q)))).run s.1
  | t => StateT.mk fun s =>
      (fun r => (r.1, (r.2, s.2.1, s.2.2 || decide (P t)))) <$> (loggedWorld prims D t).run s.1

/-- `desWorld` where a free call of `H` at a cell with `Des` also writes the shared cache as the shared
world does, and then takes its answer from the private cache. -/
def writeWorld (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (PairState hs C) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.inl q)) =>
      if Des q then StateT.mk fun s => do
        let a ← (hs.randomOracle q).run s.1.1.1
        let r ← (hs.randomOracle q).run s.2.1
        pure (r.1, (((a.2, s.1.1.2), s.1.2), r.2, s.2.2))
      else desWorld prims D Des P (.inr (.inr (.inl q)))
  | t => desWorld prims D Des P t

theorem pairWorld_eq_desWorld (X : ι) :
    pairWorld prims D X = desWorld prims D (PairCell prims D) (TouchAt X) := by
  funext t
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x) <;> rfl

theorem desWorld_des (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop) {q : ι} (hq : Des q)
    (s : PairState hs C) :
    (desWorld prims D Des P (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (s.1, r.2, s.2.2))) <$> (hs.randomOracle q).run s.2.1 := by
  simp only [desWorld, hq, ite_true, StateT.run_mk]

theorem desWorld_free (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop) {q : ι} (hq : ¬ Des q)
    (s : PairState hs C) :
    (desWorld prims D Des P (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (r.2, s.2))) <$> (loggedWorld prims D (.inr (.inr (.inl q)))).run s.1 := by
  simp only [desWorld, hq, ite_false, StateT.run_mk]

theorem desWorld_other (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (t : (WorldSpec (RoSpec hs C)).Domain) (h : ∀ q, t ≠ .inr (.inr (.inl q))) (s : PairState hs C) :
    (desWorld prims D Des P t).run s =
      (fun r => (r.1, (r.2, s.2.1, s.2.2 || decide (P t)))) <$> (loggedWorld prims D t).run s.1 := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  any_goals rfl
  exact absurd rfl (h q)

theorem writeWorld_des (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop) {q : ι} (hq : Des q)
    (s : PairState hs C) :
    (writeWorld prims D Des P (.inr (.inr (.inl q)))).run s = (do
      let a ← (hs.randomOracle q).run s.1.1.1
      let r ← (hs.randomOracle q).run s.2.1
      pure (r.1, (((a.2, s.1.1.2), s.1.2), r.2, s.2.2))) := by
  simp only [writeWorld, hq, ite_true, StateT.run_mk]

theorem writeWorld_of_not (Des : ι → Prop) (P : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (t : (WorldSpec (RoSpec hs C)).Domain) (h : ∀ q, t = .inr (.inr (.inl q)) → ¬ Des q) :
    writeWorld prims D Des P t = desWorld prims D Des P t := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  any_goals rfl
  simp only [writeWorld, h q rfl, ite_false]

end Worlds

/-! ## Hop A, the write of the shared world at a designated read -/

section HopA

variable (prims : Primitives hs C) (D : C.Coalition) (Des : ι → Prop)
  (P : (WorldSpec (RoSpec hs C)).Domain → Prop)

/-- A programming call at a designated cell. -/
def ProgDes (Des : ι → Prop) : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t =>
  ∃ q v, t = .inl (.inr ⟨.inl q, v⟩) ∧ Des q

/-- The facts on the designated cells that the hops use. Each designated cell is the cell of a setup
query that is no stream key. -/
structure DesFacts (Des : ι → Prop) : Prop where
  setup : ∀ q, Des q → ∃ X : SetupQuery C, q = prims.setupCell X
  not_stream : ∀ X : SetupQuery C, Des (prims.setupCell X) → ∀ k, X ≠ .streamKey k

/-- The world state with the seed `o` at the cell of `X`, and the same private cache and flag. -/
def putState (X : SetupQuery C) (o : Option Seed) (s : PairState hs C) : PairState hs C :=
  (putLog prims X o s.1, s.2)

omit [∀ t, SampleableType (hs.Range t)] in
theorem cacheQuery_eq_putAt {X : SetupQuery C} {cache : hs.QueryCache} (h : cache (prims.setupCell X) = none)
    (u : hs.Range (prims.setupCell X)) :
    cache.cacheQuery (prims.setupCell X) u = putAt prims X (some (prims.setupEquiv X u)) cache := by
  rw [← putAt_none_cacheQuery, putAt_of_none prims X h]

/-- A call that asks no cell of `X` commutes with the entry `o` at the cell of `X` in `writeWorld`. -/
theorem writeWorld_putState (hD : DesFacts prims Des) {X : SetupQuery C} (hc : Des (prims.setupCell X))
    (o : Option Seed) (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : ∀ q, mainCell t = some q → q ≠ prims.setupCell X) (s : PairState hs C) :
    (writeWorld prims D Des P t).run (putState prims X o s) =
      (fun z => (z.1, putState prims X o z.2)) <$> (writeWorld prims D Des P t).run s := by
  have hX : ∀ k, X ≠ .streamKey k := hD.not_stream X hc
  by_cases hfree : ∃ q, t = .inr (.inr (.inl q))
  · obtain ⟨q, rfl⟩ := hfree
    have hq : q ≠ prims.setupCell X := h q rfl
    by_cases hd : Des q
    · rw [writeWorld_des prims D Des P hd, writeWorld_des prims D Des P hd]
      simp only [putState, putLog]
      rw [randomOracle_putAt prims X hq]
      simp only [bind_map_left, map_bind, map_pure]
    · rw [writeWorld_of_not prims D Des P _ (fun q' e => by cases e; exact hd),
        desWorld_free prims D Des P hd, desWorld_free prims D Des P hd]
      simp only [putState]
      rw [loggedWorld_putLog prims X D hX o _ h, Functor.map_map, Functor.map_map]
  · push Not at hfree
    rw [writeWorld_of_not prims D Des P _ (fun q e => absurd e (hfree q)),
      desWorld_other prims D Des P t hfree, desWorld_other prims D Des P t hfree]
    simp only [putState]
    rw [loggedWorld_putLog prims X D hX o _ h, Functor.map_map, Functor.map_map]

/-- A read of the cell of `X` from an empty cell samples the value of the cell first. -/
theorem writeWorld_read {X : SetupQuery C} (hc : Des (prims.setupCell X)) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : t = .inl (.inl (.inr (.inl (prims.setupCell X)))) ∨ t = .inr (.inr (.inl (prims.setupCell X))))
    (s : PairState hs C) (hs0 : s.1.1.1 (prims.setupCell X) = none) :
    (writeWorld prims D Des P t).run s =
      ($ᵗ hs.Range (prims.setupCell X)) >>= fun u =>
        (writeWorld prims D Des P t).run (putState prims X (some (prims.setupEquiv X u)) s) := by
  have e : ∀ (u : hs.Range (prims.setupCell X)) (cache : hs.QueryCache),
      (hs.randomOracle (prims.setupCell X)).run (putAt prims X (some (prims.setupEquiv X u)) cache) =
        pure (u, putAt prims X (some (prims.setupEquiv X u)) cache) := by
    intro u cache
    rw [randomOracle.run_eq, putAt_self]
    simp
  rcases ht with rfl | rfl
  · rw [writeWorld_of_not prims D Des P _ (fun q e => by cases e)]
    simp only [desWorld_other prims D Des P (.inl (.inl (.inr (.inl (prims.setupCell X))))) (fun q e => by cases e),
      loggedWorld_countedHash, prims.hashAnswer_setupCell, putState, putLog, e]
    rw [randomOracle.run_eq, hs0]
    simp only [map_bind, map_pure, cacheQuery_eq_putAt prims hs0]
  · simp only [writeWorld_des prims D Des P hc, putState, putLog, e, pure_bind]
    rw [randomOracle.run_eq _ s.1.1.1, hs0]
    simp only [bind_assoc, pure_bind, cacheQuery_eq_putAt prims hs0]

omit [∀ t, SampleableType (hs.Range t)] in
theorem putState_of_none {X : SetupQuery C} {s : PairState hs C} (h : s.1.1.1 (prims.setupCell X) = none) :
    putState prims X none s = s := by
  obtain ⟨⟨⟨cache, hidden⟩, log⟩, rest⟩ := s
  simp only [putState, putLog]
  rw [putAt_of_none prims X h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mainCell_ne_of {c : ι} (t : (WorldSpec (RoSpec hs C)).Domain)
    (hr : ¬ (t = .inl (.inl (.inr (.inl c))) ∨ t = .inr (.inr (.inl c))))
    (hp : ¬ ∃ v, t = .inl (.inr ⟨.inl c, v⟩)) :
    ∀ q, mainCell t = some q → q ≠ c := by
  intro q hq e
  subst e
  rcases t with ((u | q' | x) | ⟨q' | x, v⟩) | (u | q' | x)
  all_goals simp only [mainCell, reduceCtorEq, Option.some.injEq] at hq
  · subst hq
    exact hr (Or.inl rfl)
  · subst hq
    exact hp ⟨v, rfl⟩
  · subst hq
    exact hr (Or.inr rfl)

/-- Dropping one fresh write of a designated cell in `writeWorld` keeps the law of the result and the
flag. -/
theorem wp_writeWorld_drop (hD : DesFacts prims Des) {X : SetupQuery C} (hc : Des (prims.setupCell X)) {α : Type}
    (G : α → Bool → ℝ≥0∞) (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (hoa : NoCall (ProgDes Des) oa)
    (s : PairState hs C) (hs0 : s.1.1.1 (prims.setupCell X) = none) :
    wp ($ᵗ hs.Range (prims.setupCell X)) (fun u =>
      wp ((simulateQ (writeWorld prims D Des P) oa).run (putState prims X (some (prims.setupEquiv X u)) s))
        (fun z => G z.1 z.2.2.2)) =
      wp ((simulateQ (writeWorld prims D Des P) oa).run s) (fun z => G z.1 z.2.2.2) := by
  refine wp_dropWrite (writeWorld prims D Des P) (fun s u => putState prims X (some (prims.setupEquiv X u)) s)
    (fun s => s.1.1.1 (prims.setupCell X) = none)
    (fun t => t = .inl (.inl (.inr (.inl (prims.setupCell X)))) ∨ t = .inr (.inr (.inl (prims.setupCell X))))
    (fun t => ∃ v, t = .inl (.inr ⟨.inl (prims.setupCell X), v⟩))
    (fun t hr hp s u _ => writeWorld_putState prims D Des P hD hc _ t (mainCell_ne_of t hr hp) s)
    (fun t hr hp s hs z hz => ?_) (fun t hr s hs => writeWorld_read prims D Des P hc t hr s hs) _
    (fun _ _ _ _ => rfl) oa (noCall_mono _ (fun t ⟨v, e⟩ => ⟨_, v, e, hc⟩) hoa) s hs0
  rw [← putState_of_none prims hs, writeWorld_putState prims D Des P hD hc none t (mainCell_ne_of t hr hp)] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨z', _, rfl⟩ := hz
  simp [putState, putLog, putAt_self]

/-- The first hop. `writeWorld` and `desWorld` give one law of the result and the flag, from each state, for a
program with no programming call at a designated cell. -/
theorem wp_writeWorld (hD : DesFacts prims Des) {α : Type} (G : α → Bool → ℝ≥0∞)
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (hoa : NoCall (ProgDes Des) oa) : ∀ s : PairState hs C,
    wp ((simulateQ (writeWorld prims D Des P) oa).run s) (fun z => G z.1 z.2.2.2) =
      wp ((simulateQ (desWorld prims D Des P) oa).run s) (fun z => G z.1 z.2.2.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; rfl
  | query_bind t k ih =>
    intro s
    have hoa' := hoa
    rw [noCall_iff, isQueryBoundP_query_bind_iff] at hoa'
    obtain ⟨ht, hk⟩ := hoa'
    have ht' : ¬ ProgDes Des t := by simpa using ht
    have hk' : ∀ u, NoCall (ProgDes Des) (k u) := fun u => by rw [noCall_iff]; simpa [ht'] using hk u
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self, wp_bind]
    by_cases hdes : ∃ q, t = .inr (.inr (.inl q)) ∧ Des q
    · obtain ⟨q, rfl, hq⟩ := hdes
      obtain ⟨X, rfl⟩ := hD.setup q hq
      rw [writeWorld_des prims D Des P hq, desWorld_des prims D Des P hq, randomOracle.run_eq _ s.1.1.1]
      cases hc : s.1.1.1 (prims.setupCell X) with
      | some v =>
        simp only [pure_bind, wp_bind, wp_pure, wp_map, Function.comp_def, id, Prod.mk.eta]
        exact congrArg _ (funext fun (r : hs.Range (prims.setupCell X) × hs.QueryCache) => ih r.1 (hk' r.1) _)
      | none =>
        simp only [bind_assoc, pure_bind, wp_bind, wp_pure, wp_map, Function.comp_def, id]
        rw [DkgSecurityProof.wp_swap]
        refine congrArg _ (funext fun (r : hs.Range (prims.setupCell X) × hs.QueryCache) => ?_)
        have hdrop := wp_writeWorld_drop prims D Des P hD hq G (k r.1) (hk' r.1) (s.1, r.2, s.2.2) hc
        simp only [putState, putLog] at hdrop
        rw [← ih r.1 (hk' r.1), ← hdrop]
        refine congrArg _ (funext fun u => ?_)
        rw [cacheQuery_eq_putAt prims hc]
    · have e : writeWorld prims D Des P t = desWorld prims D Des P t :=
        writeWorld_of_not prims D Des P t fun q e hq => hdes ⟨q, e, hq⟩
      rw [e]
      exact congrArg _ (funext fun z => ih z.1 (hk' z.1) z.2)

end HopA

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
