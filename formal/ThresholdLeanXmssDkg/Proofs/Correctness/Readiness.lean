module

public import ThresholdLeanXmssDkg.Proofs.Base.Functionalities
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops
public import ThresholdLeanXmssDkg.Proofs.Correctness.Walk
public import ThresholdLeanXmssDkg.Proofs.Trees.Ceremony

/-!
# The parts of the readiness of a start

`freeRun` runs a free computation on the caches, and `streamWorld_replay` states that a run on
cached cells does not change the world.
`Live` and `BudgetPart` are the parts of `RunReady`, and `runReady_of_live` joins them.
`inStream_keeps` and `firstSignRequest_keeps` state that the steps of
the signing phase keep the invariant `Inv`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

namespace Ready

/-! ## The world grows -/

section Grow

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A call of a lazy random oracle on a cached point gives the cached answer and keeps the cache. -/
theorem randomOracle_run_cached {α β : Type} [DecidableEq α] [SampleableType β] (q : α)
    (s : (α →ₒ β).QueryCache) (u : β) (hs : s q = some u) :
    ((α →ₒ β).randomOracle q).run s = pure (u, s) := by
  rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs]

/-- A computation on `H` and `PRG` on the free copy, answered by `streamWorld`. -/
def freeRun (D : C.Coalition) {α : Type} (oa : OracleComp (RoSpec hs C) α)
    (w : StreamState hs C) : ProbComp (α × StreamState hs C) :=
  (simulateQ (streamWorld prims D) (free (liftComp oa (LocalSpec hs C)))).run w

theorem freeRun_bind (D : C.Coalition) {α β : Type} (oa : OracleComp (RoSpec hs C) α)
    (f : α → OracleComp (RoSpec hs C) β) (w : StreamState hs C) :
    freeRun prims D (oa >>= f) w = freeRun prims D oa w >>= fun x => freeRun prims D
        (f x.1) x.2 := by
  simp only [freeRun, liftComp_bind, free, simulateQ_bind, StateT.run_bind]

theorem freeRun_query (D : C.Coalition) (t : (RoSpec hs C).Domain) (w : StreamState hs C) :
    freeRun prims D (query (spec := RoSpec hs C) t : OracleComp (RoSpec hs C) _) w =
      (streamWorld prims D (.inr (.inr t))).run w := by
  have e : free (liftComp (query (spec := RoSpec hs C) t : OracleComp (RoSpec hs C) _)
      (LocalSpec hs C)) =
      (query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr t)) : OracleComp (WorldSpec
          (RoSpec hs C)) _) := by
    rcases t with q | x <;> rfl
  have e' : simulateQ (streamWorld prims D) (query (spec := WorldSpec (RoSpec hs C)) (.inr
      (.inr t))) =
      streamWorld prims D (.inr (.inr t)) := (simulateQ_query _ _).trans (id_map _)
  rw [freeRun, e, e']

/-- A call of `H` that ends in the cache `s₁` gives its answer again from each cache above `s₁`. -/
theorem hashAnswer_replay (q : ι) (s : hs.QueryCache) (p : hs.Range q × hs.QueryCache)
    (hp : p ∈ support ((prims.hashAnswer q).run s)) (s' : hs.QueryCache) (hle : p.2 ≤ s') :
    (prims.hashAnswer q).run s' = pure (p.1, s') := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hu] at hp ⊢
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  · rw [hashAnswer_of_not_isFixed prims hq] at hp ⊢
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _
      (hle (randomOracle_support q s p hp).2.1)]

theorem prgAnswer_replay (x : PrgInput C) (s : hs.QueryCache) (p : Bit × hs.QueryCache)
    (hp : p ∈ support ((prims.prgAnswer x).run s)) (s' : hs.QueryCache) (hle : p.2 ≤ s') :
    (prims.prgAnswer x).run s' = pure (p.1, s') := by
  unfold Primitives.prgAnswer at hp ⊢
  rw [StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨p', hp', hp⟩ := hp
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  rw [StateT.run_bind, hashAnswer_replay prims _ s p' hp' s' hle, pure_bind, StateT.run_pure]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onHash_replay {α : Type} {m : StateT hs.QueryCache ProbComp α}
    (hm : ∀ s, ∀ r ∈ support (m.run s), ∀ s', r.2 ≤ s' → m.run s' = pure (r.1, s')) :
    ∀ w, ∀ z ∈ support ((onHash (C := C) m).run w), ∀ w' : StreamState hs C, z.2 ≤ w' →
        (onHash m).run w' = pure (z.1, w') := by
  intro w z hz w' hle
  simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hz ⊢
  obtain ⟨r, hr, rfl⟩ := hz
  rw [hm w.1 r hr w'.1 hle.1]
  simp

/-- A call of `H` or `PRG` on the free copy that ends in the world `w₁` gives its answer again from
each world above `w₁`. -/
theorem streamWorld_replay (D : C.Coalition) (t : (RoSpec hs C).Domain) :
    ∀ w, ∀ z ∈ support ((streamWorld prims D (.inr (.inr t))).run w), ∀ w', z.2 ≤ w' →
      (streamWorld prims D (.inr (.inr t))).run w' = pure (z.1, w') := by
  rcases t with q | x
  · exact onHash_replay (hashAnswer_replay prims q)
  · show ∀ w, ∀ z ∈ support ((if Hidden D x.1.1 then _ else _ : StateT
      (StreamState hs C) ProbComp _).run w), ∀ w',
      z.2 ≤ w' → (if Hidden D x.1.1 then _ else _ : StateT (StreamState hs C) ProbComp _).run w' =
        pure (z.1, w')
    split_ifs
    · intro w z hz w' hle
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz ⊢
      obtain ⟨r, hr, rfl⟩ := hz
      rw [randomOracle_run_cached _ w'.2 r.1 (hle.2 (randomOracle_support' _ _ r hr).2)]
      simp
    · exact onHash_replay (prgAnswer_replay prims x)

theorem freeRun_replay (D : C.Coalition) {α : Type} (oa : OracleComp (RoSpec hs C) α) :
    ∀ w, ∀ z ∈ support (freeRun prims D oa w), ∀ w', z.2 ≤ w' → ∀ z' ∈ support
        (freeRun prims D oa w'),
      z' = (z.1, w') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz w' _ z' hz'
    simp [freeRun] at hz hz'
    subst hz hz'
    rfl
  | query_bind t k ih =>
    intro w z hz w' hle z' hz'
    rw [freeRun_bind, mem_support_bind_iff] at hz hz'
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨x', hx', hz'⟩ := hz'
    erw [freeRun_query] at hx hx'
    have hxz : x.2 ≤ z.2 := simulateQ_le prims D _ x.2 z hz
    rw [streamWorld_replay prims D t w x hx w' (hxz.trans hle), support_pure,
        Set.mem_singleton_iff] at hx'
    subst hx'
    exact ih x.1 x.2 z hz w' hle z' hz'

end Grow

/-! ## The invariant of readiness -/

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)
  (budget : StartBudget)

/-- The top tree of the dealer and its leaves on the seeds and the parameter of the game, with each
signing hash call as one query of `H`. -/
@[irreducible] def refTop (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) :
    OracleComp (RoSpec hs C) (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) := do
  let top ← Tsig.topTree (roTsig prims) (gameParam D keys) (gameSeeds D keys)
  let leaves ← topLeaves (roTsig prims) (gameParam D keys) top.chainEnds
  pure (top, leaves)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `referenceTop` is `refTop` with each query lifted. -/
theorem referenceTop_eq (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) :
    referenceTop prims keys D = liftComp (refTop prims D keys) (LocalSpec hs C) := by
  have hp : ∀ {β : Type} (b : β), liftComp (pure b : OracleComp (RoSpec hs C) β)
      (LocalSpec hs C) = pure b := fun b => liftComp_pure _ _
  have hb : ∀ {β γ : Type} (x : OracleComp (RoSpec hs C) β) (f : β → OracleComp (RoSpec hs C) γ),
      liftComp (x >>= f) (LocalSpec hs C) = liftComp x _ >>= fun b => liftComp (f b) _ :=
    fun x f => liftComp_bind _ _ _
  unfold refTop referenceTop
  rw [hb, ThresholdLeanXmss.Reduction.MapMonad.topTree_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C)) hp hb,
    mapHash_liftComp_roTsig]
  refine bind_congr fun top => ?_
  rw [hb, topLeaves_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C)) hp hb,
    mapHash_liftComp_roTsig]
  simp only [hp]

/-- Each honest kept top tree is the leaves and the root of a run of the reference top tree that
ends below `world`. -/
def TopCached (D : C.Coalition) {σ : Type} (real : RealState C σ) (world : StreamState hs C) :
    Prop :=
  ∀ i, i ∉ D.1 → ∀ held, (real.operators i).top = some held →
    ∃ w z, z ∈ support (freeRun prims D (refTop prims D fun j => (real.operators j).keys) w) ∧
      held = ⟨z.1.2, z.1.1.root⟩ ∧ z.2 ≤ world

/-- The honest seeds agree, and each honest top tree is a cached reference top tree. -/
def Live (D : C.Coalition) {σ : Type} (real : RealState C σ) (world : StreamState hs C) : Prop :=
  seedsDiffer D (fun i => (real.operators i).keys) = false ∧ TopCached prims D real world

/-- The budget parts of `RunReady`, namely its last four conjuncts. -/
def BudgetPart (world : StreamState hs C) : Prop :=
  SplitCacheBound (splitRegionCache prims SplitHashDomain world.1) budget.split ∧
    (∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 world.1 seen keys ∧
      seen.card ≤ budget.coins ∧ keys.card ≤ budget.keys) ∧
    (∃ salts : Finset (List Bit), DigestSaltsCovered prims world.1 salts ∧
      salts.card ≤ budget.salts) ∧
    HiddenKeyBound world.2 budget.hiddenKeys

/-- Each recorded start that is not ready fails a budget part, and its world is below `world`. -/
def UnreadyFails (first : Option (Stage × StreamState hs C)) (world : StreamState hs C) : Prop :=
  ∀ tree index w, first = some (.unready tree index, w) → ¬ BudgetPart prims budget w ∧ w ≤ world

/-- The invariant of readiness.
While no bad event is recorded the state is `Live`, and each recorded start that is not ready
fails a budget part. -/
def Inv (D : C.Coalition) {σ : Type} (s : FirstState hs C σ) (world : StreamState hs C) : Prop :=
  (s.first = none → Live prims D s.real world) ∧ UnreadyFails prims budget s.first world

theorem freeRun_refTop (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (w : StreamState hs C) :
    (simulateQ (streamWorld prims D) (worldRoles.honest (referenceTop prims keys D))).run w =
      freeRun prims D (refTop prims D keys) w := by
  rw [referenceTop_eq]
  rfl

omit [Field E] [Algebra Bit E] in
theorem inv_grow (D : C.Coalition) {σ : Type} (s : FirstState hs C σ) (w w' : StreamState hs C)
    (h : Inv prims budget D s w) (hle : w ≤ w') : Inv prims budget D s w' := by
  refine ⟨fun hn => ?_, fun tree index w₁ hw => ?_⟩
  · obtain ⟨hseeds, htop⟩ := h.1 hn
    refine ⟨hseeds, fun i hi held hheld => ?_⟩
    obtain ⟨w₀, z, hz, hz1, hz2⟩ := htop i hi held hheld
    exact ⟨w₀, z, hz, hz1, le_trans hz2 hle⟩
  · obtain ⟨hfail, hw₁⟩ := h.2 tree index w₁ hw
    exact ⟨hfail, le_trans hw₁ hle⟩

omit [Field E] [Algebra Bit E] in
/-- A live state with the budget parts is ready. -/
theorem runReady_of_live (D : C.Coalition) {σ : Type} (real : RealState C σ)
    (world : StreamState hs C)
    (hlive : Live prims D real world) (hbudget : BudgetPart prims budget world) :
    RunReady prims budget D real world := by
  have key : ∀ i, i ∉ D.1 → ∀ held, (real.operators i).top = some held →
      ∀ z ∈ support (freeRun prims D (refTop prims D fun j => (real.operators j).keys) world),
        held = ⟨z.1.2, z.1.1.root⟩ := by
    intro i hi held hheld z hz
    obtain ⟨w₀, z₀, hz₀, hz₀1, hz₀2⟩ := hlive.2 i hi held hheld
    rw [freeRun_replay prims D _ w₀ z₀ hz₀ world hz₀2 z hz]
    exact hz₀1
  refine ⟨hlive.1, ?_, hbudget⟩
  simp only [freeRun_refTop]
  exact key

attribute [local irreducible] streamTreeRun

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `wrongOutput` on the top tree compares each honest output with the reference top tree. -/
theorem wrongOutput_top (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (outputs : C.Party → Option TreeOutput) :
    wrongOutput prims.hash.toHash D keys .top outputs =
      liftComp (refTop prims D keys) (LocalSpec hs C) >>= fun r =>
        pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ some (.top r.1 r.2))) := by
  rw [← referenceTop_eq]
  unfold wrongOutput referenceTop
  simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_apply]

/-- A run of the top tree ends with the final world of a run of the reference top tree, and with no
flag each honest output is that reference. -/
theorem streamTreeRun_top (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (s : RealState C net.State) (world : StreamState hs C) :
    ∀ x ∈ support ((streamTreeRun prims K circuits settings D net .top s).run world),
      ∃ w z, z ∈ support (freeRun prims D (refTop prims D fun j => (s.operators j).keys) w) ∧
        z.2 = x.2 ∧
        (x.1.2 = false → ∀ i, i ∉ D.1 → (x.1.1.2 i).isSome → x.1.1.2 i = some (.top z.1.1 z.1.2))
    := by
  intro x hx
  unfold streamTreeRun at hx
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨r, -, hx⟩ := hx
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨b, hb, hx⟩ := hx
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
  subst hx
  change b ∈ support ((simulateQ (streamWorld prims D) (free (wrongOutput prims.hash.toHash D
    (fun j => (s.operators j).keys) .top r.1.2))).run _) at hb
  rw [wrongOutput_top, free_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hb
  obtain ⟨ref, href, hb⟩ := hb
  rw [free_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨r.2, ref, href, rfl, fun hbad i hi hsome => ?_⟩
  by_contra hne
  simp only [decide_eq_false_iff_not] at hbad
  exact hbad ⟨i, hi, hsome, hne⟩

omit [Field E] [Algebra Bit E] in
theorem keep_keys (operator : OperatorState C) (output : Option TreeOutput) (tree : Tree) :
    (operator.keep output tree).keys = operator.keys := by
  cases tree <;> rfl

theorem orElse_eq_none {α : Type} {a b : Option α} (h : (a <|> b) = none) : a = none ∧ b = none :=
    by
  cases a with
  | none => exact ⟨rfl, h⟩
  | some _ => cases h

omit [Field E] [Algebra Bit E] in
theorem inStream_keeps (D : C.Coalition) {σ β : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) β) :
    Keeps (Inv prims budget D) (inStream (σ := σ) prims D oa) :=
  keeps_lift (inv_grow prims budget D) (simulateQ_le prims D oa)

omit [Field E] [Algebra Bit E] in
/-- A signing request keeps each invariant that holds in each larger world and that reads only the
record and the operators of the state. -/
theorem firstSignRequest_keepsG (D : C.Coalition) {σ : Type}
    (I : FirstState hs C σ → StreamState hs C → Prop)
    (grow : ∀ s w w', I s w → w ≤ w' → I s w')
    (congr : ∀ s s' w, s'.first = s.first → s'.real.operators = s.real.operators → I s w →
      I s' w)
    (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Keeps I (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro s world hs z hz
  simp only [firstSignRequest, firstLift, inStream, StateT.run_bind, StateT.run_modify,
    StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact congr s _ _ rfl rfl (grow s world y.2 hs (simulateQ_le prims D _ world y hy))

omit [Field E] [Algebra Bit E] in
theorem firstSignRequest_keeps (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Keeps (Inv prims budget D) (firstSignRequest (σ := σ) prims D i leafIndex request) :=
  firstSignRequest_keepsG prims D _ (inv_grow prims budget D)
    (fun s s' w hf ho h => by unfold Inv Live TopCached at *; rw [hf, ho]; exact h)
    i leafIndex request

end Game

end Ready

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
