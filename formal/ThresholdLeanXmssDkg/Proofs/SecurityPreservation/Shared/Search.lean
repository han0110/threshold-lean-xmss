module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Partition
public import ThresholdLeanXmssDkg.Proofs.Correctness.Readiness
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Birthday
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.IdealCoupling
public import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# No run after a failed search of the dealer

`pot S p c` is the probability that `S` gives a result with `p` from the cache `c`; a local call
keeps it in the mean (lazy sampling), and a write on a setup cell keeps it.
`wp_simulateQ_untilBad` compares two handlers that agree until a failed search.
`dealtProb_search` and `sharedSearch` take the bound from the empty cache, `DealerSearchBound`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_map onlySign_pure SignCall LocalSignCall)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash topTree_map_monad bottomTree_map_monad)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (Only onlyVal allQueries_onlyVal
  onlyHash
  mapHash_onlyHash lanesAgree_signLanes)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-! ## Expectations of events -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prEvent_bind_wp {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (q : β → Prop) :
    Pr{let z ← mx >>= f}[q z] = wp mx (fun x => Pr{let z ← f x}[q z]) := by
  rw [prEvent_eq_wp_indicator, wp_bind]
  congr 1
  funext x
  rw [prEvent_eq_wp_indicator]

/-! ## The potential -/

/-- The probability that `S` gives a result with `p` from the cache `c`. -/
def pot {β : Type} (S : OracleComp (LocalSpec hs C) β) (p : β → Prop) (c : hs.QueryCache) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ prims.localAnswer S).run c}[p z.1]

/-- A local call keeps the potential in expectation. -/
theorem wp_pot_local {β : Type} (S : OracleComp (LocalSpec hs C) β) (p : β → Prop)
    (t : (LocalSpec hs C).Domain) (c : hs.QueryCache) :
    wp ((prims.localAnswer t).run c) (fun z => pot prims S p z.2) = pot prims S p c := by
  have h := sameRun_swap prims (liftM (OracleSpec.query (spec := LocalSpec hs C) t)) S
    (fun _ b => pure b) c
  have e := h.prEvent_eq (fun z => p z.1)
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, simulateQ_spec_query,
    bind_pure] at e
  rw [prEvent_bind_wp] at e
  simp only [pot]
  rw [e, prEvent_bind_wp, prEvent_eq_wp_indicator]
  congr 1
  funext x
  simp only [bind_pure_comp]
  rw [prEvent_map]
  by_cases hx : p x.1
  · simp [hx]
  · simp [hx]

/-! ## A write on a setup cell -/

omit [∀ t, SampleableType (hs.Range t)] in
theorem cacheQuery_comm {q q' : ι} (hne : q' ≠ q) (u : hs.Range q') (v : hs.Range q)
    (c : hs.QueryCache) :
    (c.cacheQuery q' u).cacheQuery q v = (c.cacheQuery q v).cacheQuery q' u := by
  refine QueryCache.ext fun r => ?_
  by_cases h1 : r = q
  · subst h1
    rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hne.symm,
      QueryCache.cacheQuery_self]
  · by_cases h2 : r = q'
    · subst h2
      rw [QueryCache.cacheQuery_of_ne _ _ h1, QueryCache.cacheQuery_self,
        QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ h1, QueryCache.cacheQuery_of_ne _ _ h2,
        QueryCache.cacheQuery_of_ne _ _ h2, QueryCache.cacheQuery_of_ne _ _ h1]

/-- A computation with calls of `H` off the setup cells moves along a write on a setup cell. -/
theorem localRun_cacheQuery (q : ι) (hq : ∃ r, prims.setupCell r = q) (v : hs.Range q) {β : Type}
    (S : OracleComp (LocalSpec hs C) β) (hS : OnlySign prims S) (c : hs.QueryCache) :
    (simulateQ prims.localAnswer S).run (c.cacheQuery q v) =
      (fun z => (z.1, z.2.cacheQuery q v)) <$> (simulateQ prims.localAnswer S).run c := by
  induction S using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    rw [onlySign_iff, allQueriesSatisfy_query_bind_iff] at hS
    obtain ⟨ht, hk⟩ := hS
    rcases t with n | (q' | x)
    · exact ht.elim
    · have hne : q' ≠ q := by
        obtain ⟨r, rfl⟩ := hq
        exact fun e => ht r e.symm
      simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query, liftM, monadLift_self]
      have e : ∀ s, (prims.localAnswer (.inr (.inl q'))).run s = (prims.hashAnswer q').run s :=
        fun _ => rfl
      rw [e, e, UsedHit.hashAnswer_map prims q' (fun c => c.cacheQuery q v) c
        (QueryCache.cacheQuery_of_ne _ _ hne) (fun u => cacheQuery_comm hne u v c), bind_map_left,
        map_bind]
      exact bind_congr fun z => ih z.1 ((onlySign_iff prims _).2 (hk z.1)) z.2
    · exact ht.elim

theorem pot_cacheQuery {β : Type} (S : OracleComp (LocalSpec hs C) β) (p : β → Prop)
    (hS : OnlySign prims S) {q : ι} (hq : ∃ r, prims.setupCell r = q) (v : hs.Range q)
    (c : hs.QueryCache) :
    pot prims S p (c.cacheQuery q v) = pot prims S p c := by
  unfold pot
  rw [localRun_cacheQuery prims q hq v S hS c, prEvent_map]

/-! ## The calls of `streamWorld` -/

/-- A call of the world that is no programming call off the setup cells. -/
def SearchSafe : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inr ⟨.inl c, _⟩) => ∃ r, prims.setupCell r = c
  | _ => True

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_onHash {α : Type} (m : StateT hs.QueryCache ProbComp α) (w : StreamState hs C)
    (f : hs.QueryCache → ℝ≥0∞) :
    wp ((onHash m).run w) (fun z => f z.2.1) = wp (m.run w.1) (fun z => f z.2) := by
  simp only [onHash, StateT.run_mk, wp_map]
  rfl

/-- A safe call of `streamWorld` keeps the potential of a search in expectation. -/
theorem wp_pot_streamWorld (D : C.Coalition) {β : Type} (S : OracleComp (LocalSpec hs C) β)
    (p : β → Prop) (hS : OnlySign prims S) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : SearchSafe prims t) (w : StreamState hs C) :
    wp ((streamWorld prims D t).run w) (fun z => pot prims S p z.2.1) = pot prims S p w.1 := by
  rcases t with (t | ⟨c | x, u⟩) | t
  · exact (wp_onHash _ w _).trans (wp_pot_local prims S p t w.1)
  · simp only [streamWorld]
    rw [wp_onHash]
    change wp ((Dkg.programAnswer prims.fixed ⟨c, u⟩).run w.1) _ = _
    unfold Dkg.programAnswer
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp
    · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, wp_pure]
      exact pot_cacheQuery prims S p hS ht u w.1
  · simp only [streamWorld]
    rw [wp_onHash]
    change wp ((pure false : StateT hs.QueryCache ProbComp Bool).run w.1) _ = _
    simp
  · rcases t with n | q | x
    · exact (wp_onHash _ w _).trans (wp_pot_local prims S p _ w.1)
    · exact (wp_onHash _ w _).trans (wp_pot_local prims S p _ w.1)
    · simp only [streamWorld]
      split_ifs
      · simp only [StateT.run_mk, wp_map]
        simp [Function.comp_def]
      · exact (wp_onHash _ w _).trans (wp_pot_local prims S p _ w.1)

/-! ## The potential along a world computation -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A handler keeps `f` of the state when each call with `ok` keeps it in expectation. -/
theorem wp_simulateQ_le {κ W α : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT W ProbComp)) (ok : κ → Prop) (f : W → ℝ≥0∞)
    (hstep : ∀ t, ok t → ∀ w, wp ((impl t).run w) (fun z => f z.2) ≤ f w)
    (oa : OracleComp spec α) (hoa : AllQueriesSatisfy oa ok) (w : W) :
    wp ((simulateQ impl oa).run w) (fun z => f z.2) ≤ f w := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, wp_bind]
    exact (wp_mono _ fun (z : spec.Range t × W) => ih z.1 (hoa.2 z.1) z.2).trans (hstep t hoa.1 w)

/-- A safe call of `loggedWorld` keeps the potential of a search in expectation. -/
theorem wp_pot_loggedWorld (D : C.Coalition) {β : Type} (S : OracleComp (LocalSpec hs C) β)
    (p : β → Prop) (hS : OnlySign prims S) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : SearchSafe prims t) (w : LogState hs C) :
    wp ((loggedWorld prims D t).run w) (fun z => pot prims S p z.2.1.1) = pot prims S p w.1.1 := by
  simp only [loggedWorld, StateT.run_mk, wp_map]
  exact wp_pot_streamWorld prims D S p hS t ht w.1

/-- A world computation with safe calls keeps the potential of a search in `loggedWorld`. -/
theorem wp_pot_simulateQ (D : C.Coalition) {β : Type} (S : OracleComp (LocalSpec hs C) β)
    (p : β → Prop) (hS : OnlySign prims S) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hoa : AllQueriesSatisfy oa (SearchSafe prims)) (w : LogState hs C) :
    wp ((simulateQ (loggedWorld prims D) oa).run w) (fun z => pot prims S p z.2.1.1) ≤
      pot prims S p w.1.1 :=
  wp_simulateQ_le (loggedWorld prims D) (SearchSafe prims) (fun w => pot prims S p w.1.1)
    (fun t ht w => (wp_pot_loggedWorld prims D S p hS t ht w).le) oa hoa w

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem searchSafe_of_noCall {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall WorldProgramQuery oa) : AllQueriesSatisfy oa (SearchSafe prims) :=
  (UsedHit.allQueries_of_noCall h).mono fun t ht => by
    rcases t with (t | x) | t
    · trivial
    · exact absurd trivial ht
    · trivial

/-- A computation with calls of `H` off the setup cells on the free copy is its run on the hash
cache. -/
theorem freeRun_onlySign (D : C.Coalition) {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : OnlySign prims oa) (w : StreamState hs C) :
    (simulateQ (streamWorld prims D) (free oa)).run w =
      (fun z => (z.1, (z.2, w.2))) <$> (simulateQ prims.localAnswer oa).run w.1 := by
  induction oa using OracleComp.inductionOn generalizing w with
  | pure a => simp [free]
  | query_bind t k ih =>
    rw [onlySign_iff, allQueriesSatisfy_query_bind_iff] at h
    obtain ⟨ht, hk⟩ := h
    rcases t with n | (q | x)
    · exact ht.elim
    · simp only [free, simulateQ_bind, StateT.run_bind, map_bind, simulateQ_query,
        OracleQuery.cont_query, OracleQuery.input_query, id_map]
      have e' : simulateQ (streamWorld prims D) (query (spec := WorldSpec (RoSpec hs C))
          (.inr (.inr (.inl q))) : OracleComp (WorldSpec (RoSpec hs C)) _) =
          streamWorld prims D (.inr (.inr (.inl q))) := (simulateQ_query _ _).trans (id_map _)
      rw [e']
      change ((onHash (prims.localAnswer (.inr (.inl q)))).run w >>= _) = _
      simp only [onHash, StateT.run_mk, bind_map_left]
      refine bind_congr fun r => ?_
      exact ih r.1 ((onlySign_iff prims _).2 (hk r.1)) _
    · exact ht.elim

/-- A computation with calls of `H` off the setup cells on the free copy in `loggedWorld` is its run
on the hash cache, for each function of the result and of the hash cache. -/
theorem wp_logged_free (D : C.Coalition) {α : Type} (T : OracleComp (LocalSpec hs C) α)
    (hT : OnlySign prims T) (w : LogState hs C) (G : α → hs.QueryCache → ℝ≥0∞) :
    wp ((simulateQ (loggedWorld prims D) (free T)).run w) (fun z => G z.1 z.2.1.1) =
      wp ((simulateQ prims.localAnswer T).run w.1.1) (fun z => G z.1 z.2) := by
  have hw := withLog_run (streamWorld prims D) countedCells (free T) w.1 w.2
  rw [← loggedWorld_eq] at hw
  have e : wp ((simulateQ (loggedWorld prims D) (free T)).run w) (fun z => G z.1 z.2.1.1) =
      wp ((fun r => (r.1, r.2.1)) <$> (simulateQ (loggedWorld prims D) (free T)).run
        (w.1, w.2)) (fun z => G z.1 z.2.1) := by
    rw [wp_map]
    rfl
  rw [e, hw, freeRun_onlySign prims D T hT, wp_map]
  rfl

/-! ## The search of the dealer for one bottom tree -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The top tree of the dealer calls `H` only off the setup cells. -/
theorem onlySign_topTree (publicParam : PublicParam) (seeds : C.Term → Seed) :
    OnlySign prims (Tsig.topTree prims.hash.toHash publicParam seeds) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← topTree_withLanes hL, ← mapHash_onlyHash,
    ← topTree_map_monad (m := Only (spec := LocalSpec hs C) (LocalSignCall prims)) onlyVal
      (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A bottom tree of the dealer calls `H` only off the setup cells. -/
theorem onlySign_bottomTree (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OnlySign prims (Tsig.bottomTree prims.hash.toHash publicParam seeds top b) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← bottomTree_withLanes hL, ← mapHash_onlyHash,
    ← bottomTree_map_monad (m := Only (spec := LocalSpec hs C) (LocalSignCall prims)) onlyVal
      (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

/-- The dealer on the random oracle. It builds its top tree, and then bottom tree `b` on it. -/
def dealerSearch (publicParam : PublicParam) (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OracleComp (LocalSpec hs C) (Option Tsig.BottomTree) := do
  let top ← Tsig.topTree prims.hash.toHash publicParam seeds
  Tsig.bottomTree prims.hash.toHash publicParam seeds top b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onlySign_dealerSearch (publicParam : PublicParam) (seeds : C.Term → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) : OnlySign prims (dealerSearch prims publicParam seeds b) :=
  onlySign_bind prims (onlySign_topTree prims publicParam seeds) fun top =>
    onlySign_bottomTree prims publicParam seeds top b

/-- From the empty cache, bottom tree `b` of the dealer on its own top tree fails with probability
at most `searchFailure`, for each parameter and seeds. -/
def DealerSearchBound : Prop :=
  ∀ (publicParam : PublicParam) (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)),
    pot prims (dealerSearch prims publicParam seeds b) (· = none) ∅ ≤ ENNReal.ofReal searchFailure

/-! ## Identical until bad with a potential -/

section UntilBad

variable {T R W κ : Type} {spec : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_bind_le_add {α β : Type} (mx : ProbComp α) (f₁ f₂ : α → ProbComp β) (F : β → ℝ≥0∞)
    (g : α → ℝ≥0∞) (h : ∀ a, wp (f₁ a) F ≤ wp (f₂ a) F + g a) :
    wp (mx >>= f₁) F ≤ wp (mx >>= f₂) F + wp mx g := by
  rw [wp_bind, wp_bind, ← wp_add]
  exact wp_mono _ h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_stateBind_le_add {S W α β : Type} (x : StateT S (StateT W ProbComp) α)
    (G₁ G₂ : α → StateT S (StateT W ProbComp) β) (F : (β × S) × W → ℝ≥0∞)
    (g : α → S → W → ℝ≥0∞)
    (h : ∀ a s w, wp (((G₁ a).run s).run w) F ≤ wp (((G₂ a).run s).run w) F + g a s w) (s : S)
    (w : W) :
    wp (((x >>= G₁).run s).run w) F ≤
      wp (((x >>= G₂).run s).run w) F + wp ((x.run s).run w) fun z => g z.1.1 z.1.2 z.2 := by
  simp only [StateT.run_bind]
  exact wp_bind_le_add _ _ _ F _ fun z => h z.1.1 z.1.2 z.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_run_bind {W α γ : Type} (x : StateT W ProbComp α) (K : α → StateT W ProbComp γ)
    (F : γ × W → ℝ≥0∞) (w : W) :
    wp ((x >>= K).run w) F = wp (x.run w) fun z => wp ((K z.1).run z.2) F := by
  rw [StateT.run_bind, wp_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A common prefix that keeps `g` in the mean and two continuations within `g` give two programs
within `g`, before a common tail `K`. -/
theorem wp_prefix_le {S W α β γ : Type} (X : StateT S (StateT W ProbComp) α)
    (G₁ G₂ : α → StateT S (StateT W ProbComp) β) (K : β × S → StateT W ProbComp γ)
    (F : γ × W → ℝ≥0∞) (g : W → ℝ≥0∞)
    (hG : ∀ a s w, wp ((((G₁ a).run s) >>= K).run w) F ≤
      wp ((((G₂ a).run s) >>= K).run w) F + g w)
    (hX : ∀ s w, wp ((X.run s).run w) (fun z => g z.2) ≤ g w) (s : S) (w : W) :
    wp ((((X >>= G₁).run s) >>= K).run w) F ≤ wp ((((X >>= G₂).run s) >>= K).run w) F + g w := by
  simp only [StateT.run_bind, bind_assoc, wp_bind]
  calc _ ≤ wp ((X.run s).run w) (fun z => wp (((G₂ z.1.1).run z.1.2).run z.2)
        (fun x => wp ((K x.1).run x.2) F) + g z.2) := by
        refine wp_mono _ fun z => ?_
        have h := hG z.1.1 z.1.2 z.2
        simp only [StateT.run_bind, wp_bind] at h
        exact h
    _ ≤ _ := by
        rw [wp_add]
        exact add_le_add le_rfl (hX s w)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_stateT_bind_le {W α β : Type} (x : StateT W ProbComp α)
    (G₁ G₂ : α → StateT W ProbComp β) (F : β × W → ℝ≥0∞) (g : α → W → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a w, wp ((G₁ a).run w) F ≤ wp ((G₂ a).run w) F + g a w) {w : W}
    (hx : wp (x.run w) (fun z => g z.1 z.2) ≤ c) :
    wp ((x >>= G₁).run w) F ≤ wp ((x >>= G₂).run w) F + c := by
  rw [StateT.run_bind, StateT.run_bind]
  exact (wp_bind_le_add _ _ _ F _ fun (z : α × W) => h z.1 z.2).trans (add_le_add le_rfl hx)

/-- The run of a program on three nested states. -/
def runAll {α : Type} (x : StateT T (StateT R (StateT W ProbComp)) α) (ts : T) (s : R) (w : W) :
    ProbComp (((α × T) × R) × W) :=
  ((x.run ts).run s).run w

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runAll_bind {α β : Type} (x : StateT T (StateT R (StateT W ProbComp)) α)
    (f : α → StateT T (StateT R (StateT W ProbComp)) β) (ts : T) (s : R) (w : W) :
    runAll (x >>= f) ts s w
      = runAll x ts s w >>= fun z => runAll (f z.1.1.1) z.1.1.2 z.1.2 z.2 := by
  simp only [runAll, StateT.run_bind]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runAll_pure {α : Type} (a : α) (ts : T) (s : R) (w : W) :
    runAll (pure a : StateT T (StateT R (StateT W ProbComp)) α) ts s w
      = pure (((a, ts), s), w) := by
  simp [runAll]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_runAll_bind_le {α β : Type} (x : StateT T (StateT R (StateT W ProbComp)) α)
    (f₁ f₂ : α → StateT T (StateT R (StateT W ProbComp)) β) (G₁ G₂ : ((β × T) × R) × W → ℝ≥0∞)
    (ts : T) (s : R) (w : W) (h : ∀ z ∈ support (runAll x ts s w),
      wp (runAll (f₁ z.1.1.1) z.1.1.2 z.1.2 z.2) G₁
        ≤ wp (runAll (f₂ z.1.1.1) z.1.1.2 z.1.2 z.2) G₂) :
    wp (runAll (x >>= f₁) ts s w) G₁ ≤ wp (runAll (x >>= f₂) ts s w) G₂ := by
  rw [runAll_bind, runAll_bind, wp_bind, wp_bind]
  exact wp_mono_of_support _ h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wp_le_one {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) : wp mx f ≤ 1 :=
  (wp_mono mx hf).trans_eq (wp_const mx 1)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two handlers that agree on the steps that stay good give expectations of a function below one
that differ by at most a potential `V`. `V` is at least one on a bad state and does not grow in the
mean along a step of the first handler from a good state. -/
theorem wp_simulateQ_untilBad (I₁ I₂ : QueryImpl spec (StateT T (StateT R (StateT W ProbComp))))
    (bad : T → Prop) (V : T → W → ℝ≥0∞)
    (agree : ∀ t ts s w, ¬ bad ts → ∀ g : ((spec.Range t × T) × R) × W → ℝ≥0∞,
      wp (runAll (I₁ t) ts s w) (fun z => if bad z.1.1.2 then 0 else g z) ≤
        wp (runAll (I₂ t) ts s w) g)
    (step : ∀ t ts s w, ¬ bad ts → wp (runAll (I₁ t) ts s w) (fun z => V z.1.1.2 z.2) ≤ V ts w)
    (one : ∀ ts w, bad ts → 1 ≤ V ts w) {α : Type} (oa : OracleComp spec α)
    (f : ((α × T) × R) × W → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) (ts : T) (s : R) (w : W) :
    wp (runAll (simulateQ I₁ oa) ts s w) f ≤ wp (runAll (simulateQ I₂ oa) ts s w) f + V ts w := by
  induction oa using OracleComp.inductionOn generalizing ts s w with
  | pure a =>
    simp only [simulateQ_pure]
    exact le_self_add
  | query_bind t k ih =>
    by_cases hb : bad ts
    · exact ((wp_le_one _ f hf).trans (one ts w hb)).trans le_add_self
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM,
      monadLift_self]
    rw [runAll_bind, runAll_bind, wp_bind, wp_bind]
    have hz : ∀ z : ((spec.Range t × T) × R) × W,
        wp (runAll (simulateQ I₁ (k z.1.1.1)) z.1.1.2 z.1.2 z.2) f ≤
          (if bad z.1.1.2 then 0 else wp (runAll (simulateQ I₂ (k z.1.1.1)) z.1.1.2 z.1.2 z.2) f) +
            V z.1.1.2 z.2 := by
      intro z
      by_cases hz : bad z.1.1.2
      · rw [ite_eq_left hz, zero_add]
        exact (wp_le_one _ f hf).trans (one _ _ hz)
      · rw [ite_eq_right hz]
        exact ih _ _ _ _
    refine (wp_mono _ hz).trans ?_
    rw [wp_add]
    exact add_le_add (agree t ts s w hb _) (step t ts s w hb)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `wp_simulateQ_untilBad` with a common continuation on the inner two states. -/
theorem wp_simulateQ_cont_le (I₁ I₂ : QueryImpl spec (StateT T (StateT R (StateT W ProbComp))))
    (bad : T → Prop) (V : T → W → ℝ≥0∞)
    (agree : ∀ t ts s w, ¬ bad ts → ∀ g : ((spec.Range t × T) × R) × W → ℝ≥0∞,
      wp (runAll (I₁ t) ts s w) (fun z => if bad z.1.1.2 then 0 else g z) ≤
        wp (runAll (I₂ t) ts s w) g)
    (step : ∀ t ts s w, ¬ bad ts → wp (runAll (I₁ t) ts s w) (fun z => V z.1.1.2 z.2) ≤ V ts w)
    (one : ∀ ts w, bad ts → 1 ≤ V ts w) {α β : Type} (oa : OracleComp spec α) (ts : T)
    (K : α × T → StateT R (StateT W ProbComp) β) (f : (β × R) × W → ℝ≥0∞) (hf : ∀ z, f z ≤ 1)
    (s : R) (w : W) (c : ℝ≥0∞) (hc : V ts w ≤ c) :
    wp (((((simulateQ I₁ oa).run ts) >>= K).run s).run w) f ≤
      wp (((((simulateQ I₂ oa).run ts) >>= K).run s).run w) f + c := by
  simp only [StateT.run_bind, wp_bind]
  exact (wp_simulateQ_untilBad I₁ I₂ bad V agree step one oa _ (fun _ => wp_le_one _ _ hf) ts s
    w).trans (add_le_add le_rfl hc)

end UntilBad

/-! ## The seed generation -/

section SeedGen

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The expectations of two independent draws commute. -/
theorem wp_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (F : α → β → ℝ≥0∞) :
    wp mx (fun a => wp my (F a)) = wp my (fun b => wp mx (fun a => F a b)) := by
  have h₁ : wp mx (fun a => wp my (F a)) =
      wp (mx >>= fun a => my >>= fun b => pure (a, b)) (fun p => F p.1 p.2) := by
    simp only [wp_bind, wp_pure]
  have h₂ : wp my (fun b => wp mx (fun a => F a b)) =
      wp (my >>= fun b => mx >>= fun a => pure (a, b)) (fun p => F p.1 p.2) := by
    simp only [wp_bind, wp_pure]
  rw [h₁, h₂]
  refine wp_congr_evalDist_map _ ?_
  simp only [map_bind, map_pure]
  exact OracleComp.evalDist_bind_bind_swap mx my (fun a b => pure (F a b))

/-- A call that is a programming call off the setup cells. -/
def BadProgram (t : (WorldSpec (RoSpec hs C)).Domain) : Prop := ¬ SearchSafe prims t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem searchSafe_of_noBad {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall (BadProgram prims) oa) : AllQueriesSatisfy oa (SearchSafe prims) :=
  ((isQueryBoundP_zero_iff _ _).1 ((isQueryBoundP_congr_pred fun _ => not_not).2
    ((noCall_iff _ _).1 h))).mono fun t ht => by simpa [BadProgram] using ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noBad_of_noProgram {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall WorldProgramQuery oa) : NoCall (BadProgram prims) oa :=
  noCall_mono _ (fun t ht => by
    rcases t with (t | x) | t
    · exact absurd trivial ht
    · trivial
    · exact absurd trivial ht) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_observe {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    NoCall WorldProgramQuery (observe oa) := by
  rw [observe_eq]
  exact Collision.noProgram_adversary _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_nextSteps {E α : Type} (D : C.Coalition)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
    (sent : C.Party → C.Party → Option (Msg E)) :
    NoCall WorldProgramQuery (UsedHit.nextSteps D steps sent) := by
  refine noCall_sequenceFin _ _ fun j => ?_
  split
  · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact Collision.noProgram_free _
  · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_stepRound_observed {E α : Type} (D : C.Coalition)
    (A : NetAdversary (RoSpec hs C) C E) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) :
    NoCall WorldProgramQuery (stepRound observedRoles D A state steps).run := by
  rw [stepRound_observed]
  exact noCall_bind _ (noProgram_observe _) fun p => noCall_map _ _ (noProgram_nextSteps D steps _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_executeRounds_observed {E α : Type} (D : C.Coalition)
    (A : NetAdversary (RoSpec hs C) C E) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
      NoCall WorldProgramQuery (executeRounds observedRoles D A fuel state steps).run
  | 0, state, steps => noCall_pure _ _
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · exact noCall_pure _ _
    · rw [WriterT.run_bind]
      exact noCall_bind _ (noProgram_stepRound_observed D A state steps) fun p =>
        noCall_map _ _ (noProgram_executeRounds_observed D A fuel _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_startSteps {E α : Type} (D : C.Coalition)
    (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) :
    NoCall WorldProgramQuery (startSteps worldRoles D program) := by
  unfold startSteps
  refine noCall_sequenceFin _ _ fun i => ?_
  split_ifs
  · exact noCall_pure _ _
  · exact Collision.noProgram_free _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noBad_programSeed (q : SetupQuery C) (value : Seed) :
    NoCall (BadProgram prims) (programSeed prims q value) := by
  unfold programSeed program counted
  erw [simulateQ_query]
  rw [noCall_iff]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  exact (noCall_iff _ _).1 (noCall_query _ _ (by simp [BadProgram, SearchSafe]))

/-- A draw of the free copy in `loggedWorld` keeps the world. -/
theorem loggedWorld_free_liftComp (D : C.Coalition) {α : Type} (p : ProbComp α)
    (w : LogState hs C) :
    (simulateQ (loggedWorld prims D) (free (liftComp p (LocalSpec hs C)))).run w =
      (fun a => (a, w)) <$> p := by
  induction p using OracleComp.inductionOn generalizing w with
  | pure x => rfl
  | query_bind t oa ih =>
    rw [liftComp_bind, free_bind, simulateQ_bind, free_liftComp_query, StateT.run_bind]
    simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map,
      loggedWorld, streamWorld, onHash, StateT.run_mk, Primitives.localAnswer,
      QueryImpl.add_apply_inl, unifFwdImpl, countedCells, List.append_nil]
    simp [QueryImpl.liftTarget, map_bind, bind_map_left, Functor.map_map]
    exact bind_congr fun a => ih a w

end SeedGen

/-! ## The game -/

section Game

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The mode with no emulated run, where a bottom tree runs only after a search that succeeds. -/
abbrev skipMode : Mode := ⟨true, fun _ => 0⟩

/-- The potential of the search for `b` in the signing layer. It is the failure of the search when
the oracle answered `tree b`, and the probability of a failure from the cache before. -/
def treePot (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) (ts : TsigState C) (w : LogState hs C) : ℝ≥0∞ :=
  match ts.trees b with
  | some x => if x = none then 1 else 0
  | none => pot prims (Tsig.bottomTree prims.hash.toHash publicParam seeds top b) (· = none) w.1.1

/-- A search of the dealer failed. -/
def TreesBad (ts : TsigState C) : Prop := ∃ b, ts.trees b = some none

/-- The dealer of the signing layer on the top tree `top`. -/
abbrev gameDealer (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) : Dealt C (OracleComp (LocalSpec hs C)) :=
  dealtWith prims.hash.toHash publicParam seeds dealt top

/-- The signing game of `forge` with the answers of the dealer `dealer`, and the win test. -/
def signCore (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    SharedM C ProbComp (LogState hs C) A.net.State Bool := do
  let (forgery, st) ← (simulateQ
    (sharedDealerForge prims K circuits settings runLimit (loggedWorld prims D) Prod.fst D m A
      publicParam seeds dealt emu dealer)
    (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)).run (tsigStart D.1)
  sharedLift (loggedWorld prims D) (forgeryWins prims.hash.toHash dealer st forgery)

omit [Fintype E] [DecidableEq E] in
theorem sharedSigning_false (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false m D A
        publicParam seeds dealt emu =
      get >>= fun s => match topHolder D s with
        | none => pure false
        | some _ => sharedLift (loggedWorld prims D)
            (Tsig.topTree prims.hash.toHash publicParam seeds) >>= fun top =>
              signCore prims K circuits settings runLimit m D A publicParam seeds dealt emu
                (gameDealer prims publicParam seeds dealt top) := by
  unfold sharedSigning signCore sharedDealer
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- The runs read only the emulated count of the mode. -/
theorem sharedRuns_skipMode (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) (count : ℕ) :
    sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst skipMode D net
        publicParam seeds dealt emu tree count =
      sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real D net
        publicParam seeds dealt emu tree count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [sharedRuns, ih]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem noProg_treeRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    UsedHit.NoProg (treeRun worldRoles prims.hash circuits settings D
      (treeProgram prims.hash K circuits settings) net noMonitor tree) := by
  unfold treeRun
  exact UsedHit.NoProg.get.bind fun s =>
    (UsedHit.NoProg.lift (Collision.noProgram_executePhase D net _ _ _)).bind fun r =>
      (UsedHit.NoProg.lift (Collision.noProgram_free _)).bind fun _ =>
        (UsedHit.NoProg.lift (Collision.noProgram_voteRound D net _ _)).bind fun _ =>
          UsedHit.NoProg.set _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem noProg_treeRuns (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, UsedHit.NoProg (treeRuns worldRoles prims.hash circuits settings D runLimit
      (treeProgram prims.hash K circuits settings) net noMonitor tree count)
  | 0 => UsedHit.NoProg.pure _
  | count + 1 => by
    unfold treeRuns
    refine UsedHit.NoProg.get.bind fun s => ?_
    split_ifs
    · exact (noProg_treeRun prims K circuits settings D net tree).bind fun _ =>
        noProg_treeRuns D net tree count
    · exact UsedHit.NoProg.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program that erases its flag to a program of the world has the law of the state of the world
of that program. -/
theorem wp_of_flagErases {W σ α : Type}
    {impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp)}
    {x : StateT (RealState C σ) (StateT W ProbComp) α} {y : WorldM hs C σ α}
    (h : FlagErases impl x y) (s : RealState C σ) (w : W) (G : W → ℝ≥0∞) :
    wp ((x.run s).run w) (fun z => G z.2) =
      wp ((simulateQ impl (y.run s)).run w) (fun z => G z.2) := by
  have e := congrArg (fun m => wp (m.run w) (fun z => G z.2)) (h s s rfl)
  simp only [StateT.run_map, wp_map] at e
  exact e

omit [Fintype E] [DecidableEq E] in
/-- The runs keep the potential of each search of the dealer. -/
theorem wp_sharedRuns_pot (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) (count : ℕ) {β : Type}
    (S : OracleComp (LocalSpec hs C) β) (p : β → Prop) (hS : OnlySign prims S)
    (s : RealState C net.State) (w : LogState hs C) :
    wp (((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst Mode.real D
        net publicParam seeds dealt emu tree count).run s).run w)
        (fun z => pot prims S p z.2.1.1) ≤ pot prims S p w.1.1 := by
  rw [wp_of_flagErases (flagErases_sharedRuns_real prims K circuits settings runLimit
    (loggedWorld prims D) Prod.fst D net publicParam seeds dealt emu tree count) s w
    (fun w => pot prims S p w.1.1)]
  exact wp_pot_simulateQ prims D S p hS _ (searchSafe_of_noCall prims
    (noProg_treeRuns prims K circuits settings runLimit D net tree count s)) w

/-! ### The potential along the signing oracles of the dealer -/

section Keeps

variable (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
  (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))

theorem treePot_congr {ts ts' : TsigState C} (h : ts'.trees b = ts.trees b) (w : LogState hs C) :
    treePot prims publicParam seeds top b ts' w = treePot prims publicParam seeds top b ts w := by
  unfold treePot
  rw [h]

/-- A program of the signing layer on the free copy keeps the potential of the search for `b` in
the mean, from the signing state `ts`. -/
def TreeKeepsAt {α : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α)
    (ts : TsigState C) : Prop :=
  ∀ w, wp ((simulateQ (loggedWorld prims D) (free (x.run ts))).run w)
    (fun z => treePot prims publicParam seeds top b z.1.2 z.2) ≤
      treePot prims publicParam seeds top b ts w

variable {prims D publicParam seeds top b}

theorem TreeKeepsAt.bind {α β : Type} {x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α}
    {f : α → StateT (TsigState C) (OracleComp (LocalSpec hs C)) β} {ts : TsigState C}
    (hx : TreeKeepsAt prims D publicParam seeds top b x ts)
    (hf : ∀ a ts', TreeKeepsAt prims D publicParam seeds top b (f a) ts') :
    TreeKeepsAt prims D publicParam seeds top b (x >>= f) ts := fun w => by
  rw [StateT.run_bind, free_bind, simulateQ_bind, StateT.run_bind, wp_bind]
  exact (wp_mono _ fun (z : (α × TsigState C) × LogState hs C) => hf z.1.1 z.1.2 z.2).trans
    (hx w)

theorem treeKeepsAt_pure {α : Type} (a : α) (ts : TsigState C) :
    TreeKeepsAt prims D publicParam seeds top b
      (pure a : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) ts := fun w => by
  simp

theorem treeKeepsAt_get_bind {α : Type}
    {f : TsigState C → StateT (TsigState C) (OracleComp (LocalSpec hs C)) α} {ts : TsigState C}
    (h : TreeKeepsAt prims D publicParam seeds top b (f ts) ts) :
    TreeKeepsAt prims D publicParam seeds top b (get >>= f) ts := by
  intro w
  rw [run_get_bind]
  exact h w

theorem treeKeepsAt_set {ts ts' : TsigState C} (h : ts'.trees b = ts.trees b) :
    TreeKeepsAt prims D publicParam seeds top b
      (set ts' : StateT (TsigState C) (OracleComp (LocalSpec hs C)) PUnit) ts := fun w => by
  simp only [StateT.run_set, free_pure, simulateQ_pure, StateT.run_pure, wp_pure]
  exact (treePot_congr prims publicParam seeds top b h w).le

theorem treeKeepsAt_modify {f : TsigState C → TsigState C} {ts : TsigState C}
    (h : (f ts).trees b = ts.trees b) :
    TreeKeepsAt prims D publicParam seeds top b
      (modify f : StateT (TsigState C) (OracleComp (LocalSpec hs C)) PUnit) ts := fun w => by
  simp only [StateT.run_modify, free_pure, simulateQ_pure, StateT.run_pure, wp_pure]
  exact (treePot_congr prims publicParam seeds top b h w).le

theorem treeKeepsAt_liftM {α : Type} (oa : OracleComp (LocalSpec hs C) α) (ts : TsigState C) :
    TreeKeepsAt prims D publicParam seeds top b
      (liftM oa : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) ts := fun w => by
  change wp ((simulateQ (loggedWorld prims D) (free (oa >>= fun a => pure (a, ts)))).run w) _ ≤ _
  rw [free_bind, simulateQ_bind, StateT.run_bind, wp_bind]
  simp only [free_pure, simulateQ_pure, StateT.run_pure, wp_pure]
  unfold treePot
  cases ts.trees b with
  | some x => exact (wp_const _ _).le
  | none =>
    exact wp_pot_simulateQ prims D _ _ (onlySign_bottomTree prims publicParam seeds top b) _
      (searchSafe_of_noCall prims (Collision.noProgram_free _)) w

theorem treeKeepsAt_map {α β : Type} {x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α}
    (f : α → β) {ts : TsigState C} (hx : TreeKeepsAt prims D publicParam seeds top b x ts) :
    TreeKeepsAt prims D publicParam seeds top b (f <$> x) ts := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun _ _ => treeKeepsAt_pure _ _

theorem treeKeepsAt_bottomOnce (dealt : C.Party → Tsig.Keys C) (b' : Fin (2 ^ LAYER_HEIGHT))
    (ts : TsigState C) :
    TreeKeepsAt prims D publicParam seeds top b
      (bottomOnce (gameDealer prims publicParam seeds dealt top) b') ts := by
  unfold bottomOnce
  refine treeKeepsAt_get_bind ?_
  cases h : ts.trees b' with
  | some x => exact treeKeepsAt_pure _ _
  | none =>
    by_cases hb : b' = b
    · subst hb
      intro w
      have e : ∀ (x : Option Tsig.BottomTree) (w' : LogState hs C), treePot prims publicParam seeds
          top b' { ts with trees := Function.update ts.trees b' (some x) } w' =
            if x = none then 1 else 0 := fun x w' => by simp [treePot]
      have e' : treePot prims publicParam seeds top b' ts w =
          pot prims (Tsig.bottomTree prims.hash.toHash publicParam seeds top b') (· = none)
            w.1.1 := by
        simp [treePot, h]
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, liftM, monadLift,
        MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind, free_bind, free_pure,
        simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, wp_bind, wp_pure, e, e']
      refine le_of_eq ((wp_logged_free prims D _
          (onlySign_bottomTree prims publicParam seeds top b')
        w (fun a _ => if a = none then 1 else 0)).trans ?_)
      rw [pot, prEvent_eq_wp_indicator]
    · refine TreeKeepsAt.bind (treeKeepsAt_liftM _ ts) fun tree ts' =>
        TreeKeepsAt.bind (treeKeepsAt_modify ?_) fun _ _ => treeKeepsAt_pure _ _
      exact Function.update_of_ne (Ne.symm hb) _ _

/-- The signing oracles of the dealer keep the potential of the search for `b` in the mean. -/
theorem treeKeepsAt_tsigOracles (dealt : C.Party → Tsig.Keys C) (q : Tsig.Request C)
    (ts : TsigState C) :
    TreeKeepsAt prims D publicParam seeds top b
      (tsigOracles prims.hash.toHash (gameDealer prims publicParam seeds dealt top) q) ts := by
  rcases q with i | b' | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · unfold tsigOracles corruptOracle
    refine treeKeepsAt_get_bind ?_
    split_ifs
    · exact treeKeepsAt_pure _ _
    · exact TreeKeepsAt.bind (x := set _) (treeKeepsAt_set rfl) fun _ _ => treeKeepsAt_pure _ _
  · unfold tsigOracles treeOracle
    refine (treeKeepsAt_bottomOnce dealt b' ts).bind fun o ts₁ => ?_
    rcases o with _ | tree
    · exact treeKeepsAt_pure _ _
    · exact (treeKeepsAt_liftM _ ts₁).bind fun _ _ => treeKeepsAt_pure _ _
  · unfold tsigOracles round1Oracle
    refine treeKeepsAt_get_bind ?_
    split_ifs
    · exact treeKeepsAt_pure _ _
    · exact TreeKeepsAt.bind (x := set _) (treeKeepsAt_set rfl) fun _ ts₁ =>
        treeKeepsAt_map _ (treeKeepsAt_liftM _ ts₁)
  · unfold tsigOracles round2Oracle
    refine treeKeepsAt_get_bind ?_
    split_ifs
    · exact treeKeepsAt_pure _ _
    · refine (treeKeepsAt_bottomOnce dealt _ ts).bind fun o ts₁ => ?_
      rcases o with _ | tree
      · exact treeKeepsAt_pure _ _
      refine (treeKeepsAt_liftM _ ts₁).bind fun own ts₂ => ?_
      refine (treeKeepsAt_liftM _ ts₂).bind fun r ts₃ => ?_
      rcases r with _ | values
      · exact treeKeepsAt_pure _ _
      · exact (treeKeepsAt_modify rfl).bind fun _ _ => treeKeepsAt_pure _ _

end Keeps

/-! ### The potential along the signing oracles of the game -/

section KeepsShared

variable (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
  (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) {σ : Type}

/-- A program of the signing layer of the game keeps the potential of the search for `b` in the
mean. -/
def TreeKeeps {α : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) :
    Prop :=
  ∀ ts s w, wp (runAll x ts s w) (fun z => treePot prims publicParam seeds top b z.1.1.2 z.2) ≤
    treePot prims publicParam seeds top b ts w

/-- A program of the game keeps the potential of each search in the mean. -/
def KeepsPot {α : Type} (y : SharedM C ProbComp (LogState hs C) σ α) : Prop :=
  ∀ {β : Type} (S : OracleComp (LocalSpec hs C) β) (p : β → Prop), OnlySign prims S → ∀ s w,
    wp ((y.run s).run w) (fun z => pot prims S p z.2.1.1) ≤ pot prims S p w.1.1

variable {prims D publicParam seeds top b}

theorem TreeKeeps.bind {α β : Type}
    {x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α}
    {f : α → StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) β}
    (hx : TreeKeeps prims publicParam seeds top b x)
    (hf : ∀ a, TreeKeeps prims publicParam seeds top b (f a)) :
    TreeKeeps prims publicParam seeds top b (x >>= f) := fun ts s w => by
  rw [runAll_bind, wp_bind]
  exact (wp_mono _ fun (z : ((α × TsigState C) × RealState C σ) × LogState hs C) =>
    hf z.1.1.1 z.1.1.2 z.1.2 z.2).trans (hx ts s w)

theorem treeKeeps_pure {α : Type} (a : α) :
    TreeKeeps prims publicParam seeds top b
      (pure a : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) :=
  fun ts s w => by simp [runAll_pure]

theorem treeKeeps_lift {α : Type} {y : SharedM C ProbComp (LogState hs C) σ α}
    (hy : KeepsPot prims y) :
    TreeKeeps prims publicParam seeds top b
      (StateT.lift y : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) :=
  fun ts s w => by
  simp only [runAll, StateT.run_lift, StateT.run_bind, StateT.run_pure, wp_bind, wp_pure]
  unfold treePot
  cases ts.trees b with
  | some x => exact (wp_const _ _).le
  | none => exact hy _ _ (onlySign_bottomTree prims publicParam seeds top b) s w

theorem keepsPot_world {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall WorldProgramQuery oa) :
    KeepsPot prims (inWorld (σ := σ) (M := ProbComp) (loggedWorld prims D) oa) :=
  fun S p hS s w => by
  simp only [inWorld, StateT.run_lift, StateT.run_bind, StateT.run_pure, wp_bind, wp_pure]
  exact wp_pot_simulateQ prims D S p hS oa (searchSafe_of_noCall prims h) w

theorem keepsPot_get_map {α : Type} (f : RealState C σ → α) :
    KeepsPot prims (f <$> (get : SharedM C ProbComp (LogState hs C) σ _)) := fun S p hS s w => by
  simp

theorem keepsPot_modify (f : RealState C σ → RealState C σ) :
    KeepsPot prims (modify f : SharedM C ProbComp (LogState hs C) σ PUnit) := fun S p hS s w => by
  simp

theorem keepsPot_get : KeepsPot prims (get : SharedM C ProbComp (LogState hs C) σ _) :=
  fun S p hS s w => by simp

theorem treeKeeps_get_bind {α : Type}
    {f : RealState C σ → StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α}
    (hf : ∀ s, TreeKeeps prims publicParam seeds top b (f s)) :
    TreeKeeps prims publicParam seeds top b (StateT.lift get >>= f) :=
  (treeKeeps_lift keepsPot_get).bind hf

/-- A step of the signing oracles on the free copy, lifted to the game. -/
theorem treeKeeps_signLift {α : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α)
    (h : ∀ ts, TreeKeepsAt prims D publicParam seeds top b x ts) :
    TreeKeeps prims publicParam seeds top b
      (sharedSignLift (σ := σ) (M := ProbComp) (loggedWorld prims D) x) := fun ts s w => by
  unfold runAll sharedSignLift sharedLift inWorld
  simp only [StateT.run_mk, StateT.run_lift, StateT.run_bind, StateT.run_pure, wp_bind, wp_pure]
  exact h ts w

end KeepsShared

section KeepsHandler

variable (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
  (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT))

omit [Fintype E] [DecidableEq E] in
theorem keepsPot_sharedRuns (net : NetAdversary (RoSpec hs C) C E) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) (count : ℕ) :
    KeepsPot prims (sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
      Mode.real D net publicParam seeds dealt emu tree count) := fun S p hS s w =>
  wp_sharedRuns_pot prims K circuits settings runLimit D net publicParam seeds dealt emu tree count
    S p hS s w

omit [Fintype E] [DecidableEq E] in
theorem treeKeeps_dealerForge (A : Adversary (RoSpec hs C) C E) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C))
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    TreeKeeps prims publicParam seeds top b
      (sharedDealerForge prims K circuits settings runLimit (loggedWorld prims D) Prod.fst D
        Mode.real A publicParam seeds dealt emu
            (gameDealer prims publicParam seeds dealt top) t) := by
  rcases t with t | q | q
  · exact treeKeeps_lift (keepsPot_world (Collision.noProgram_adversary _))
  · rcases q with i | b' | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · exact treeKeeps_pure _
    · change TreeKeeps prims publicParam seeds top b (sharedDealerOracles prims K circuits settings
        runLimit (loggedWorld prims D) Prod.fst Mode.real D A.net publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top) (.tree b'))
      unfold sharedDealerOracles
      dsimp only
      refine (treeKeeps_signLift _ fun ts => treeKeepsAt_tsigOracles dealt (.tree b') ts).bind
        fun answer => ?_
      refine TreeKeeps.bind ?_ fun _ => treeKeeps_get_bind fun s => ?_
      · exact treeKeeps_lift (keepsPot_sharedRuns prims K circuits settings runLimit D
          publicParam seeds A.net dealt emu _ 1)
      · split <;> exact treeKeeps_pure _
    · change TreeKeeps prims publicParam seeds top b (sharedDealerOracles prims K circuits settings
        runLimit (loggedWorld prims D) Prod.fst Mode.real D A.net publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top) (.round1 i J e message))
      unfold sharedDealerOracles
      dsimp only
      refine (treeKeeps_lift (keepsPot_modify _)).bind fun _ => treeKeeps_get_bind fun s => ?_
      split
      · exact treeKeeps_signLift _ fun ts => treeKeepsAt_tsigOracles dealt _ ts
      · exact treeKeeps_pure _
    · change TreeKeeps prims publicParam seeds top b (sharedDealerOracles prims K circuits settings
        runLimit (loggedWorld prims D) Prod.fst Mode.real D A.net publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top) (.round2 i J e message parts))
      unfold sharedDealerOracles
      dsimp only
      refine (treeKeeps_lift (keepsPot_modify _)).bind fun _ => treeKeeps_get_bind fun s => ?_
      split
      · exact treeKeeps_signLift _ fun ts => treeKeepsAt_tsigOracles dealt _ ts
      · exact treeKeeps_pure _
  · rcases q with _ | state
    · exact treeKeeps_lift (keepsPot_get_map _)
    · exact treeKeeps_lift (keepsPot_modify _)

end KeepsHandler

/-! ### The two modes agree until a search fails -/

section Agree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A failed search of the dealer for `b` gives the answer `none` and the mark
`trees b = some none`. -/
theorem tree_none_bad (d : Dealt C (OracleComp (LocalSpec hs C))) (b' : Fin (2 ^ LAYER_HEIGHT))
    (ts : TsigState C) (hb : ¬ TreesBad ts) (p : Option (Tsig.BottomTree × Digest) × TsigState C)
    (hp : p ∈ support ((treeOracle d b').run ts)) (hn : p.1 = none) : TreesBad p.2 := by
  unfold treeOracle bottomOnce at hp
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_bind, StateT.run_get, pure_bind,
    bind_assoc] at hp
  cases h : ts.trees b' with
  | some x =>
    cases x with
    | none => exact absurd ⟨b', h⟩ hb
    | some tree =>
      simp [h] at hp
      obtain ⟨v, -, rfl⟩ := hp
      simp at hn
  | none =>
    simp [h] at hp
    obtain ⟨i, -, hp⟩ := hp
    cases i with
    | none =>
      simp at hp
      subst hp
      exact ⟨b', by simp⟩
    | some tree =>
      simp at hp
      obtain ⟨v, -, rfl⟩ := hp
      simp at hn

variable {σ : Type}

/-- A program of the signing layer that never changes the signing state. -/
def Fixed {α : Type} (x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) : Prop :=
  ∀ ts s w, ∀ z ∈ support (runAll x ts s w), z.1.1.2 = ts

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Fixed.bind {α β : Type} {x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α}
    {f : α → StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) β} (hx : Fixed x)
    (hf : ∀ a, Fixed (f a)) : Fixed (x >>= f) := fun ts s w z hz => by
  rw [runAll_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [hf _ _ _ _ z hz, hx ts s w y hy]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixed_pure {α : Type} (a : α) :
    Fixed (pure a : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) :=
  fun ts s w z hz => by
  simp only [runAll_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixed_lift {α : Type} (y : SharedM C ProbComp (LogState hs C) σ α) :
    Fixed (StateT.lift y : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) :=
  fun ts s w z hz => by
  simp only [runAll, StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y', -, rfl⟩ := hz
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A fixed program from a bad state gives a bad state, so the expectation of a function that is
zero on the bad states is zero. -/
theorem wp_fixed_bad {α : Type} {x : StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α}
    (hx : Fixed x) {ts : TsigState C} (hb : TreesBad ts) (s : RealState C σ) (w : LogState hs C)
    (g : ((α × TsigState C) × RealState C σ) × LogState hs C → ℝ≥0∞) :
    wp (runAll x ts s w) (fun z => if TreesBad z.1.1.2 then 0 else g z) = 0 :=
  le_antisymm (wp_le_const_of_support _ fun z hz => by rw [hx ts s w z hz, ite_eq_left hb])
    (zero_le)

/-- The answer `none` to `tree b'` marks a failed search in the game. -/
theorem tsig_tree_none_bad (D : C.Coalition) (d : Dealt C (OracleComp (LocalSpec hs C)))
    (b' : Fin (2 ^ LAYER_HEIGHT)) (ts : TsigState C) (s : RealState C σ) (w : LogState hs C)
    (hb : ¬ TreesBad ts)
    (z : ((Option (Tsig.BottomTree × Digest) × TsigState C) × RealState C σ) × LogState hs C)
    (hz : z ∈ support (runAll (sharedSignLift (σ := σ) (M := ProbComp) (loggedWorld prims D)
      (treeOracle d b')) ts s w))
    (hn : z.1.1.1 = none) : TreesBad z.1.1.2 := by
  unfold runAll sharedSignLift sharedLift inWorld at hz
  simp only [StateT.run_mk, StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hy' : y.1 ∈ support ((treeOracle d b').run ts) := by
    have h1 : y.1 ∈ support ((simulateQ (loggedWorld prims D)
        (free ((treeOracle d b').run ts))).run' w) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨y, hy, rfl⟩
    exact support_simulateQ_subset _ _ (OracleComp.support_simulateQ_run'_subset _ _ w h1)
  exact tree_none_bad d b' ts hb y.1 hy' hn

end Agree

section AgreeHandler

variable (D : C.Coalition) (publicParam : PublicParam) (seeds : C.Term → Seed)
  (top : Tsig.TopTree)

omit [Fintype E] [DecidableEq E] in
theorem agree_treeRequest (A : Adversary (RoSpec hs C) C E) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (b' : Fin (2 ^ LAYER_HEIGHT)) (ts : TsigState C)
    (s : RealState C A.net.State) (w : LogState hs C) (hb : ¬ TreesBad ts)
    (g : ((Option (Tsig.BottomTree × Digest) × TsigState C) × RealState C A.net.State) ×
      LogState hs C → ℝ≥0∞) :
    wp (runAll (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D)
        Prod.fst Mode.real D A.net publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top) (.tree b')) ts s w)
        (fun z => if TreesBad z.1.1.2 then 0 else g z) ≤
      wp (runAll (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D)
        Prod.fst skipMode D A.net publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top) (.tree b')) ts s w) g := by
  unfold sharedDealerOracles
  dsimp only
  refine wp_runAll_bind_le _ _ _ _ _ _ _ _ fun z hz => ?_
  by_cases ha : z.1.1.1.isSome = true
  · simp only [ha, or_true, ↓reduceIte, sharedRuns_skipMode]
    exact wp_mono _ fun z => by split_ifs <;> simp
  · have hn : z.1.1.1 = none := Option.not_isSome_iff_eq_none.mp (by simpa using ha)
    have hbad := tsig_tree_none_bad prims D _ b' ts s w hb z hz hn
    refine (le_of_eq (wp_fixed_bad ?_ hbad _ _ g)).trans zero_le
    refine Fixed.bind ?_ fun _ => (fixed_lift _).bind fun s => ?_
    · exact fixed_lift _
    · split <;> exact fixed_pure _

omit [Fintype E] [DecidableEq E] in
/-- The two modes agree on each call of `forge` from a state with no failed search, up to the
steps that end in a failed search. -/
theorem agree_dealerForge (A : Adversary (RoSpec hs C) C E) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C))
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (ts : TsigState C) (s : RealState C A.net.State) (w : LogState hs C) (hb : ¬ TreesBad ts)
    (g : (((((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Range t) ×
      TsigState C) × RealState C A.net.State) × LogState hs C → ℝ≥0∞) :
    wp (runAll (sharedDealerForge prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        D Mode.real A publicParam seeds dealt emu (gameDealer prims publicParam seeds dealt top) t)
        ts s w) (fun z => if TreesBad z.1.1.2 then 0 else g z) ≤
      wp (runAll (sharedDealerForge prims K circuits settings runLimit (loggedWorld prims D)
          Prod.fst
        D skipMode A publicParam seeds dealt emu (gameDealer prims publicParam seeds dealt top) t)
        ts s w) g := by
  have hle : ∀ x : ProbComp (((((unifSpec + RoSpec hs C) +
      (Tsig.OperatorSpec C + StateSpec A.net.State)).Range t × TsigState C) ×
      RealState C A.net.State) × LogState hs C),
      wp x (fun z => if TreesBad z.1.1.2 then 0 else g z) ≤ wp x g :=
    fun x => wp_mono _ fun z => by split_ifs <;> simp
  rcases t with t | q | q
  · exact hle _
  · rcases q with i | b' | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · exact hle _
    · exact agree_treeRequest prims K circuits settings runLimit D publicParam seeds top A dealt emu
        b' ts s w hb g
    · exact hle _
    · exact hle _
  · exact hle _

end AgreeHandler

/-! ### The bound of the hop -/

omit [Fintype E] [DecidableEq E] in
theorem wp_signCore_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) (s : RealState C A.net.State)
    (w : LogState hs C) (f : (Bool × RealState C A.net.State) × LogState hs C → ℝ≥0∞)
    (hf : ∀ z, f z ≤ 1) :
    wp (((signCore prims K circuits settings runLimit Mode.real D A publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top)).run s).run w) f ≤
      wp (((signCore prims K circuits settings runLimit skipMode D A publicParam seeds dealt emu
        (gameDealer prims publicParam seeds dealt top)).run s).run w) f +
        ∑ b, pot prims (Tsig.bottomTree prims.hash.toHash publicParam seeds top b) (· = none)
          w.1.1 := by
  unfold signCore
  refine wp_simulateQ_cont_le _ _ TreesBad
    (fun ts w => ∑ b, treePot prims publicParam seeds top b ts w)
    (fun t ts s w hb g => agree_dealerForge prims K circuits settings runLimit D publicParam seeds
      top A dealt emu t ts s w hb g)
    (fun t ts s w _ => ?_) (fun ts w hb => ?_) _ _ _ f hf s w _ ?_
  · rw [wp_finsetSum]
    exact Finset.sum_le_sum fun b _ => treeKeeps_dealerForge prims K circuits settings runLimit D
      publicParam seeds top b A dealt emu t ts s w
  · obtain ⟨b, hb⟩ := hb
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b => treePot prims publicParam seeds top b ts w) (fun _ _ => zero_le)
      (Finset.mem_univ b))
    simp [treePot, hb]
  · simp [treePot, tsigStart]

/-- The top tree of the dealer keeps the potential of the searches. -/
theorem wp_dealerTop (D : C.Coalition) {σ : Type} (publicParam : PublicParam)
    (seeds : C.Term → Seed) (s : RealState C σ) (w : LogState hs C) :
    wp (((sharedLift (loggedWorld prims D) (Tsig.topTree prims.hash.toHash publicParam seeds) :
        SharedM C ProbComp (LogState hs C) σ _).run s).run w)
        (fun z => ∑ b, pot prims (Tsig.bottomTree prims.hash.toHash publicParam seeds z.1.1 b)
          (· = none) z.2.1.1) =
      ∑ b, pot prims (dealerSearch prims publicParam seeds b) (· = none) w.1.1 := by
  unfold sharedLift inWorld
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, wp_bind, wp_pure]
  rw [wp_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (wp_logged_free prims D _ (onlySign_topTree prims publicParam seeds) w
    (fun a c => pot prims (Tsig.bottomTree prims.hash.toHash publicParam seeds a b) (· = none)
      c)).trans ?_
  unfold pot dealerSearch
  rw [simulateQ_bind, StateT.run_bind, prEvent_bind_wp]

omit [Fintype E] [DecidableEq E] in
theorem wp_sharedSigning_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (s : RealState C A.net.State) (w : LogState hs C)
    (f : (Bool × RealState C A.net.State) × LogState hs C → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) :
    wp (((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false
        Mode.real D A publicParam seeds dealt emu).run s).run w) f ≤
      wp (((sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false
        skipMode D A publicParam seeds dealt emu).run s).run w) f +
        ∑ b, pot prims (dealerSearch prims publicParam seeds b) (· = none) w.1.1 := by
  rw [sharedSigning_false, sharedSigning_false]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases topHolder D s with
  | none => exact le_self_add
  | some kt =>
    simp only
    rw [← wp_dealerTop prims D publicParam seeds s w]
    exact wp_stateBind_le_add _ _ _ f _ (fun top s' w' =>
      wp_signCore_le prims K circuits settings runLimit D A publicParam seeds dealt emu top s' w' f
        hf) s w

omit [Fintype E] [DecidableEq E] in
theorem wp_sharedRest_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (start : RealState C A.net.State) (w : LogState hs C)
    (f : (Bool × Bool) × LogState hs C → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) :
    wp ((sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false
        Mode.real D A publicParam seeds dealt emu start).run w) f ≤
      wp ((sharedRest prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false
        skipMode D A publicParam seeds dealt emu start).run w) f +
        ∑ b, pot prims (dealerSearch prims publicParam seeds b) (· = none) w.1.1 := by
  unfold sharedRest
  have e : ∀ m : Mode, (do
      let s ← get
      let (state, ok) ← inWorld (loggedWorld prims D) (voteRound worldRoles D A.net s.adversary
        fun i => ((s.operators i).keys).map fun (k : Tsig.Keys C) =>
          prims.hash.voteSeed k.publicParam)
      set (votedStart D s state ok)
      sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst m D A.net
        publicParam seeds dealt (committed ok emu) .top runLimit
      sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false m D A
        publicParam seeds dealt (committed ok emu) :
        SharedM C ProbComp (LogState hs C) A.net.State Bool) =
      (do
        let s ← get
        let v ← inWorld (loggedWorld prims D) (voteRound worldRoles D A.net s.adversary fun i =>
          ((s.operators i).keys).map fun (k : Tsig.Keys C) => prims.hash.voteSeed k.publicParam)
        set (votedStart D s v.1 v.2)
        pure v.2 : SharedM C ProbComp (LogState hs C) A.net.State Bool) >>= (fun ok => do
        sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst m D A.net
          publicParam seeds dealt (committed ok emu) .top runLimit
        sharedSigning prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false m D A
          publicParam seeds dealt (committed ok emu)) := fun m => by
    simp only [bind_assoc, pure_bind]
  rw [e Mode.real, e skipMode]
  refine wp_prefix_le _ _ _ _ f
    (fun w => ∑ b, pot prims (dealerSearch prims publicParam seeds b) (· = none) w.1.1)
    (fun ok s₀ w₀ => ?_) (fun s₀ w₀ => ?_) start w
  · rw [sharedRuns_skipMode]
    refine wp_prefix_le _ _ _ _ f
      (fun w => ∑ b, pot prims (dealerSearch prims publicParam seeds b) (· = none) w.1.1)
      (fun _ s' w' => ?_) (fun s' w' => ?_) s₀ w₀
    · rw [wp_run_bind, wp_run_bind]
      exact wp_sharedSigning_le prims K circuits settings runLimit D A publicParam seeds dealt
        (committed ok emu) s' w' _ fun z => wp_le_one _ _ hf
    · rw [wp_finsetSum]
      exact Finset.sum_le_sum fun b _ => wp_sharedRuns_pot prims K circuits settings runLimit D
        A.net publicParam seeds dealt (committed ok emu) .top runLimit _ _
        (onlySign_dealerSearch prims publicParam seeds b) s' w'
  · simp only [inWorld, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, wp_bind, wp_pure]
    rw [wp_finsetSum]
    exact Finset.sum_le_sum fun b _ => wp_pot_simulateQ prims D _ _
      (onlySign_dealerSearch prims publicParam seeds b) _
      (searchSafe_of_noCall prims (Collision.noProgram_voteRound D A.net _ _)) w₀

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The seed generation keeps the mean of the potential of each search of the dealer, from the
empty caches. -/
theorem wp_worldSeedGen_pot (hbound : DealerSearchBound prims) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    wp ((simulateQ (loggedWorld prims D) (worldSeedGen prims D net)).run ((∅, ∅), []))
        (fun z => ∑ b, pot prims (dealerSearch prims z.1.2.1 z.1.2.2.1 b) (· = none) z.2.1.1) ≤
      ∑ _b : Fin (2 ^ LAYER_HEIGHT), ENNReal.ofReal searchFailure := by
  rw [wp_finsetSum]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold worldSeedGen
  rw [simulateQ_bind, StateT.run_bind, wp_bind]
  refine (wp_mono (post' := fun a => wp (prawnsKeyGen (C := C)) (fun x =>
    pot prims (dealerSearch prims x.1 x.2.1 b) (· = none) a.2.1.1)) _ fun a => ?_).trans ?_
  · rcases a with ⟨⟨state, early⟩, w₁⟩
    dsimp only
    rw [simulateQ_bind, StateT.run_bind, wp_bind, loggedWorld_free_liftComp, wp_map]
    refine wp_mono _ fun x => ?_
    rcases x with ⟨publicParam, seeds, dealt⟩
    simp only [Function.comp_apply]
    refine (le_of_eq (wp_congr_of_support _ fun z hz => ?_)).trans
      (wp_pot_simulateQ prims D _ _ (onlySign_dealerSearch prims publicParam seeds b) _
        (searchSafe_of_noBad prims ?_) w₁)
    · have hz' := OracleComp.support_simulateQ_run'_subset (loggedWorld prims D) _ w₁
        (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, h⟩ := hz'
      rw [h]
    · refine noCall_bind _ (noBad_of_noProgram prims (Collision.noProgram_free _)) fun parts => ?_
      refine noCall_bind _ (noBad_of_noProgram prims (noProgram_startSteps D _)) fun steps => ?_
      refine noCall_bind _ (noBad_of_noProgram prims (noProgram_stepRound_observed D net _ _))
        fun r => ?_
      refine noCall_bind _ (noBad_of_noProgram prims (Collision.noProgram_free _)) fun high => ?_
      refine noCall_bind _ (noBad_programSeed prims _ _) fun _ => ?_
      refine noCall_bind _ (noCall_mapM _ _ _ fun T => ?_) fun _ => ?_
      · split
        · exact noBad_programSeed prims _ _
        · exact noCall_pure _ _
      refine noCall_bind _ (noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_) fun _ => ?_
      · split
        · exact noBad_programSeed prims _ _
        · exact noCall_pure _ _
      exact noCall_bind _ (noBad_of_noProgram prims (noProgram_executeRounds_observed D net _ _ _))
        fun _ => noCall_pure _ _
  · rw [wp_swap]
    refine (wp_mono (post' := fun x : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) =>
      pot prims (dealerSearch prims x.1 x.2.1 b) (· = none) ∅) _ fun x => ?_).trans ?_
    · exact wp_pot_simulateQ prims D _ _ (onlySign_dealerSearch prims x.1 x.2.1 b) _
        (searchSafe_of_noCall prims (noProgram_observe _)) ((∅, ∅), [])
    · exact (wp_mono (prawnsKeyGen (C := C))
        fun x : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) =>
          hbound x.1 x.2.1 b).trans (wp_const _ _).le

omit [Fintype E] [DecidableEq E] in
theorem wp_sharedDealt_le (hbound : DealerSearchBound prims) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (F : DealtOut C × LogState hs C → ℝ≥0∞)
    (hF : ∀ z, F z ≤ 1) :
    wp ((sharedDealt prims K circuits settings runLimit Mode.real D A).run ((∅, ∅), [])) F ≤
      wp ((sharedDealt prims K circuits settings runLimit skipMode D A).run ((∅, ∅), [])) F +
        ∑ _b : Fin (2 ^ LAYER_HEIGHT), ENNReal.ofReal searchFailure := by
  unfold sharedDealt
  refine wp_stateT_bind_le _ _ _ F
    (fun z w => ∑ b, pot prims (dealerSearch prims z.2.1 z.2.2.1 b) (· = none) w.1.1) _
    (fun ⟨state, publicParam, seeds, dealt, emu⟩ w => ?_) ?_
  rotate_left
  · dsimp only
    rw [wp_run_bind, wp_run_bind]
    exact wp_sharedRest_le prims K circuits settings runLimit D A publicParam seeds dealt emu _ w _
      fun _ => wp_le_one _ _ hF
  · exact wp_worldSeedGen_pot prims hbound D A.net

omit [Fintype E] [DecidableEq E] in
/-- No run after a failed search of the dealer, for each event on the result of `sharedDealt`. -/
theorem dealtProb_search (hbound : DealerSearchBound prims) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (event : DealtOut C × LogState hs C → Prop) :
    dealtProb prims K circuits settings runLimit Mode.real D A event ≤
      dealtProb prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A event +
        2 ^ LAYER_HEIGHT * searchFailure := by
  unfold dealtProb
  have h := wp_sharedDealt_le prims K circuits settings runLimit hbound D A
    (fun r => if event r then 1 else 0) fun z => by split_ifs <;> simp
  rw [← prEvent_eq_wp_indicator, ← prEvent_eq_wp_indicator, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hne : (2 : ℝ≥0∞) ^ LAYER_HEIGHT * ENNReal.ofReal searchFailure ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
  have hsf : 0 ≤ searchFailure := by
    unfold searchFailure
    positivity
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, hne⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add (prEvent_ne_top _) hne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsf]
  simp

omit [Fintype E] [DecidableEq E] in
/-- The hop `SharedSearch`, from the bound of the search of the dealer from the empty cache. -/
theorem sharedSearch (hbound : DealerSearchBound prims) :
    SharedSearch prims K circuits settings runLimit := fun D A =>
  dealtProb_search prims K circuits settings runLimit hbound D A.liftStreams _

end Game

end ThresholdLeanXmssSecurity.DkgSecurityProof
