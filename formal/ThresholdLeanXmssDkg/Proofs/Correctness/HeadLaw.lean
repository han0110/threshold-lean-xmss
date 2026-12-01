module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.Readiness

/-!
# The law of the head of a bottom tree

The head of a run of a bottom tree is its first ceremony and then the local search, a phase with
no round. The search calls `H` only off the setup and PRF cells, so it moves the world only off
these cells. The module gives the law of the head and the support of the search.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

/-! ## A computation with calls of `H` off the setup cells in the stream world -/

section Safe

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A call of `H` off the setup cells and off the PRF cells. -/
def SearchCall : (RoSpec hs C).Domain → Prop
  | .inl t => (∀ q, prims.setupCell q ≠ t) ∧ ∀ seed x, prims.prfCell seed x ≠ t
  | .inr _ => False

/-- The world moves only off the setup cells and the PRF cells.
The hidden cache stays, the hash cache grows and agrees with the old cache at each setup cell and
at each PRF cell. -/
def HashStep (w w' : StreamState hs C) : Prop :=
  w'.2 = w.2 ∧ (∀ q, w'.1 (prims.setupCell q) = w.1 (prims.setupCell q)) ∧ w.1 ≤ w'.1 ∧
    ∀ seed x, w'.1 (prims.prfCell seed x) = w.1 (prims.prfCell seed x)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem HashStep.refl (w : StreamState hs C) : HashStep prims w w :=
  ⟨rfl, fun _ => rfl, le_rfl, fun _ _ => rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem HashStep.trans {w w' w'' : StreamState hs C} (h : HashStep prims w w')
    (h' : HashStep prims w' w'') : HashStep prims w w'' :=
  ⟨h'.1.trans h.1, fun q => (h'.2.1 q).trans (h.2.1 q), h.2.2.1.trans h'.2.2.1,
    fun seed x => (h'.2.2.2 seed x).trans (h.2.2.2 seed x)⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- A call of `H` at a cell writes no other cell. -/
theorem hashAnswer_ne [∀ t, SampleableType (hs.Range t)] {t u : ι}
    (hu : u ≠ t) (c : hs.QueryCache) (p : hs.Range t × hs.QueryCache)
    (hp : p ∈ support ((prims.hashAnswer t).run c)) : p.2 u = c u := by
  by_cases hq : IsFixed prims t
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hv] at hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  · rw [hashAnswer_of_not_isFixed prims hq] at hp
    rcases hs : c t with _ | v
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hs] at hp
      erw [support_map, Set.mem_image] at hp
      obtain ⟨v, _, rfl⟩ := hp
      exact QueryCache.cacheQuery_of_ne _ _ hu
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs] at hp
      simp at hp
      subst hp
      rfl

omit [∀ t, SampleableType (hs.Range t)] in
/-- A computation with calls of `H` off the setup and PRF cells keeps the hidden cache, writes no
setup or PRF cell, grows the hash cache, and gives its answer again from each world with a larger
hash cache. -/
theorem freeRun_signCall [∀ t, SampleableType (hs.Range t)] (D : C.Coalition) {α : Type}
    (oa : OracleComp (RoSpec hs C) α) (hoa : AllQueriesSatisfy oa (SearchCall prims)) :
    ∀ w, ∀ z ∈ support (Ready.freeRun prims D oa w), HashStep prims w z.2 ∧
      ∀ w' : StreamState hs C, z.2.1 ≤ w'.1 → ∀ z' ∈ support (Ready.freeRun prims D oa w'),
        z' = (z.1, w') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w z hz
    have hpure : ∀ w', Ready.freeRun prims D (pure a : OracleComp (RoSpec hs C) α) w' =
        pure (a, w') := fun w' => by
      simp [Ready.freeRun]
    rw [hpure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨HashStep.refl prims w, fun w' _ z' hz' => ?_⟩
    rwa [hpure, support_pure, Set.mem_singleton_iff] at hz'
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).1 hoa
    rcases t with t | x
    swap
    · exact ht.elim
    intro w z hz
    have hstep : ∀ w', Ready.freeRun prims D (liftM (OracleSpec.query (spec := RoSpec hs C)
        (.inl t)) >>= k) w' =
        (onHash (prims.hashAnswer t)).run w' >>= fun y => Ready.freeRun prims D (k y.1) y.2 :=
      fun w' => by
      rw [Ready.freeRun_bind]
      exact congrArg (fun m => m >>= fun y => Ready.freeRun prims D (k y.1) y.2)
        (Ready.freeRun_query prims D (.inl t) w')
    rw [hstep, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ _ _ hy
    obtain ⟨h1, h2⟩ := ih r.1 (hk r.1) (r.2, w.2) z hz
    refine ⟨HashStep.trans prims (⟨rfl, fun q => hashAnswer_ne prims (ht.1 q) w.1 r hr,
      (hashAnswer_support (prims := prims) t w.1 r hr).1,
      fun seed x => hashAnswer_ne prims (ht.2 seed x) w.1 r hr⟩ : HashStep prims w (r.2, w.2)) h1,
      fun w' hle z' hz' => ?_⟩
    rw [hstep, mem_support_bind_iff] at hz'
    obtain ⟨y', hy', hz'⟩ := hz'
    obtain ⟨r', hr', rfl⟩ := mem_support_onHash _ _ _ hy'
    rw [Ready.hashAnswer_replay prims _ w.1 r hr w'.1 (h1.2.2.1.trans hle), support_pure,
      Set.mem_singleton_iff] at hr'
    subst hr'
    exact h2 w' hle z' hz'

/-- The lanes hash on the arrays of the scheme, and a constant on the others. -/
def safeLanes (input : Array UInt64) : OracleComp (RoSpec hs C) Hash.Keccak.Lanes4 :=
  if ∃ (a b c d : UInt64) (rest : List UInt64), d.toUInt8 ≠ 95 ∧ input = ⟨a :: b :: c :: d :: rest⟩
  then roLanes prims input else pure default

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem lanesAgree_safeLanes : LanesAgree (roTsig prims).lanes (safeLanes prims) :=
  fun a b c d rest hd => ite_eq_left ⟨a, b, c, d, rest, hd, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem allQueries_query_map {β : Type} {t : ι}
    (ht : (∀ q, prims.setupCell q ≠ t) ∧ ∀ seed x, prims.prfCell seed x ≠ t)
    (f : hs.Range t → β) :
    AllQueriesSatisfy (f <$> (query (spec := RoSpec hs C) (.inl t) : OracleComp (RoSpec hs C) _))
      (SearchCall prims) := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ht)
    fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem allQueries_safeLanes (input : Array UInt64) :
    AllQueriesSatisfy (safeLanes prims input) (SearchCall prims) := by
  unfold safeLanes
  split_ifs with hsafe
  · obtain ⟨a, b, c, d, rest, hd, rfl⟩ := hsafe
    exact allQueries_query_map prims
      ⟨fun q h => prims.lanesCell_ne_setupCell _ _ _ _ _ _ hd h.symm,
        fun seed x h => prims.lanesCell_ne_prfCell _ _ _ _ _ _ _ hd h.symm⟩ _
  · exact allQueriesSatisfy_pure _ _

/-- `safeLanes` with a constant PRF and mask, as computations with calls of `H` off the setup and
PRF cells.
A tree root calls only the lanes. -/
def safeTsig : Tsig.Hash C (GameCount.Only (spec := RoSpec hs C) (SearchCall prims)) where
  lanes input := ⟨safeLanes prims input, allQueries_safeLanes prims input⟩
  prf _ _ := pure default
  mask _ _ _ _ := pure default

end Safe

/-! ## The facts of a world that the search does not change -/

section Facts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
theorem splitRegionCache_setup (P : SetupQuery C → Prop) {c c' : hs.QueryCache}
    (h : ∀ q, c' (prims.setupCell q) = c (prims.setupCell q)) :
    splitRegionCache prims P c' = splitRegionCache prims P c := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : SplitCell prims P t
  · simp only [splitRegionCache, QueryCache.ofFn_apply, ht, ↓reduceIte]
    obtain ⟨q, -, rfl⟩ := ht
    exact h q
  · simp [splitRegionCache, ht]

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
/-- The global events read only setup cells. -/
theorem globalEvent_hashStep {w w' : StreamState hs C} (h : HashStep prims w w') :
    GlobalEvent prims w' ↔ GlobalEvent prims w := by
  simp only [GlobalEvent, DomainCollision]
  rw [splitRegionCache_setup prims _ h.2.1, splitRegionCache_setup prims _ h.2.1,
    splitRegionCache_setup prims _ h.2.1, splitRegionCache_setup prims _ h.2.1]

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
/-- The ledger reads only setup cells. -/
theorem ledgerFits_hashStep {ℓ : StartBudget} {w w' : StreamState hs C} (h : HashStep prims w w')
    (hw : LedgerFits prims ℓ w) : LedgerFits prims ℓ w' := by
  obtain ⟨hsplit, ⟨seen, keys, hsound, hseen, hkeys⟩, ⟨salts, hsalts, hcard⟩, hhidden⟩ := hw
  have hc := h.2.1
  refine ⟨?_, ⟨seen, keys, ⟨fun tag label bits hL hq => ?_, fun key idx hq => ?_⟩, hseen, hkeys⟩,
    ⟨salts, fun salt hd hq => ?_, hcard⟩, ?_⟩
  · rw [splitRegionCache_setup prims _ hc]
    exact hsplit
  · exact hsound.1 tag label bits hL (by rwa [← hc])
  · exact hsound.2 key idx (by rwa [← hc])
  · exact hsalts salt hd (by rwa [← hc])
  · rw [h.1]
    exact hhidden

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
/-- The provenance of the hidden keys reads only setup cells. -/
theorem hiddenProvenance_hashStep {D : C.Coalition} {w w' : StreamState hs C}
    (h : HashStep prims w w') (hw : HiddenProvenance prims D w) : HiddenProvenance prims D w' := by
  intro name key ρ idx position hname hcell
  rw [h.1] at hcell
  obtain ⟨kind, parts, hd⟩ := hw name key ρ idx position hname hcell
  exact ⟨kind, parts, by simp only [seedAt, h.2.1] at hd ⊢; exact hd⟩

omit [DecidableEq ι] in
/-- Wrong outputs read only PRF cells. -/
theorem wrongOutputs_sameOffHash (circuits : Circuits) (D' : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) (jobs : List Job) {c c' : hs.QueryCache}
    (h : ∀ seed x, c' (prims.prfCell seed x) = c (prims.prfCell seed x))
    (outputs : List (List Bit)) :
    WrongOutputs prims circuits D' keys jobs c' outputs ↔
      WrongOutputs prims circuits D' keys jobs c outputs := by
  unfold WrongOutputs
  rw [evalRun_eq, evalRun_eq]
  simp only [D_evalJob, hashOf, h]

end Facts

/-! ## The head as the first ceremony and the search -/

section Head

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The local search of the head of bottom tree `b` after a first ceremony with the outputs
`outputs`.
It gives the root of the bottom tree, the randomizer and the codeword. -/
def headSearchHash (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (outputs : List (List Bit)) :
    OracleComp (RoSpec hs C) (Option (Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V)) := do
  let root ← Tsig.treeRoot (roTsig prims) parameter .bottom (unsignedOf outputs).ends b.val
  let lanes ← (roTsig prims).lanes (thInput parameter (.rnd .top (topKey b))
      ((bottomOpened outputs).2.2.toArray ++ root.toArray))
  let g ← Internal.findCodeword (roTsig prims).lanes parameter .top (topKey b) root.toArray
      (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS
  pure (g.map fun g => (root, g.1, g.2))

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The search calls `H` only off the setup cells. -/
theorem allQueries_headSearchHash (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (outputs : List (List Bit)) :
    AllQueriesSatisfy (headSearchHash prims parameter b outputs) (SearchCall prims) := by
  have hL := lanesAgree_safeLanes prims
  have hmap : ∀ {β : Type} (x : β), GameCount.onlyVal (pure x : GameCount.Only
      (spec := RoSpec hs C) (SearchCall prims) β) = pure x := fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : GameCount.Only (spec := RoSpec hs C) (SearchCall prims) β)
      (g : β → GameCount.Only (spec := RoSpec hs C) (SearchCall prims) γ),
      GameCount.onlyVal (x >>= g) = GameCount.onlyVal x >>= fun b => GameCount.onlyVal (g b) :=
    fun _ _ => rfl
  unfold headSearchHash
  have hroot : Tsig.treeRoot (m := OracleComp (RoSpec hs C))
      { roTsig prims with lanes := safeLanes prims } =
      Tsig.treeRoot (mapHash GameCount.onlyVal (safeTsig prims)) := by
    have hlanes : (mapHash GameCount.onlyVal (safeTsig prims)).lanes = safeLanes prims := by
      funext x
      simp only [mapHash, safeTsig, GameCount.onlyVal]
    funext publicParam layer ends j
    simp only [Tsig.treeRoot, hlanes]
  rw [← treeRoot_withLanes hL, hroot,
    ← Reduction.MapMonad.treeRoot_map_monad (m := GameCount.Only (spec := RoSpec hs C)
      (SearchCall prims)) GameCount.onlyVal hmap hbind]
  refine allQueriesSatisfy_bind (GameCount.allQueries_onlyVal _) fun root => ?_
  rw [← hL.thInput_eq]
  refine allQueriesSatisfy_bind (allQueries_safeLanes prims _) fun lanes => ?_
  rw [← hL.findCodeword_eq]
  rw [show safeLanes prims = fun x => GameCount.onlyVal ((safeTsig prims).lanes x) from
      funext fun x => by simp only [safeTsig, GameCount.onlyVal],
    ← findCodeword_map_monad (m := GameCount.Only (spec := RoSpec hs C) (SearchCall prims))
      GameCount.onlyVal hmap hbind]
  exact allQueriesSatisfy_bind (GameCount.allQueries_onlyVal _)
    fun _ => allQueriesSatisfy_pure _ _

/-- The search of the head at one operator after the result `o` of the first ceremony. -/
def headSearch (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT)) (o : CeremonyResult) :
    PartyM (RoSpec hs C) C E RealSpec HeadResult :=
  oracleStep (headSearchHash prims parameter b o.1) >>= fun g =>
    g.elim failure fun y => pure ((o.1, y), o.2)

/-- The parameter of the keys of operator `i`. -/
def headParameter {σ : Type} (s : RealState C σ) (i : C.Party) : PublicParam :=
  ((s.operators i).keys.map (·.publicParam)).getD ⟨0, 0⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of the head is the program of the first ceremony and then the search. -/
theorem bottomHead_eq (b : Fin (2 ^ LAYER_HEIGHT)) {σ : Type} (s : RealState C σ) (i : C.Party) :
    CheckTiming.bottomHead prims K circuits settings i (s.operators i) b =
      ceremonyProgram prims K circuits settings i (firstStart b s) >>=
        headSearch prims (headParameter s i) b := by
  unfold CheckTiming.bottomHead ceremonyProgram firstStart aliveKeys headParameter
  rcases hk : (s.operators i).keys with
      _ | keys <;> rcases ht : (s.operators i).top with _ | top <;>
    simp only [hk, ht, failure_bind]
  simp only [CheckTiming.firstPart, StateT.run_bind, bind_assoc, Option.map_some,
    Option.getD_some]
  refine bind_congr fun p => ?_
  rcases p with ⟨_ | outputs, counters⟩
  · simp only [Option.elim, StateT.run_pure, pure_bind, failure_bind]
  simp -implicitDefEqProofs only [headSearch, headSearchHash, oracleStep_bind, oracleStep_pure,
    bind_assoc, StateT.run_bind, stepLift, StateT.run_lift, pure_bind, Option.elim_some]
  refine bind_congr fun root => bind_congr fun lanes => bind_congr fun g => ?_
  rcases g with _ | ⟨randomizer, x⟩
  · simp -implicitDefEqProofs only [StateT.run_pure, pure_bind, Option.map_none, Option.elim]
  · simp -implicitDefEqProofs only [StateT.run_pure, pure_bind, Option.map_some, Option.elim]

/-- The search of the head as a phase with no round, after the results `heads` of the first
ceremony.
An operator with no result is not alive. -/
def headPhase (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (st : net.State)
    (heads : C.Party → Option CeremonyResult) :
    StateT (StreamState hs C) ProbComp (net.State × (C.Party → Option HeadResult)) :=
  simulateQ (streamWorld prims D) (executePhase worldRoles D net 0 st fun i =>
    (heads i).elim failure (headSearch prims (headParameter s i) b))

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- The local work of the search of one operator in the stream world. -/
theorem headStep_support (D : C.Coalition) (parameter : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) (head : Option CeremonyResult) (w : StreamState hs C)
    (y : Step (RoSpec hs C) C E RealSpec HeadResult × StreamState hs C)
    (hy : y ∈ support ((simulateQ (streamWorld prims D)
      (free (advance (head.elim failure (headSearch prims parameter b)).run))).run w)) :
    HashStep prims w y.2 ∧ (head = none → y.1 = .done none) ∧
      ∀ o, head = some o → ∃ g, y.1 = .done (g.map fun v => ((o.1, v), o.2)) ∧
        ∀ w' : StreamState hs C, y.2.1 ≤ w'.1 →
          ∀ z' ∈ support (Ready.freeRun prims D (headSearchHash prims parameter b o.1) w'),
            z'.1 = g := by
  rcases head with _ | o
  · simp only [Option.elim, advance_run_failure, free_pure, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨HashStep.refl prims w, fun _ => rfl, fun o h => absurd h (by simp)⟩
  · have hk : (fun g : Option (Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) =>
        advance ((g.elim failure fun v => pure ((o.1, v), o.2)) : PartyM
            (RoSpec hs C) C E RealSpec HeadResult).run) =
        fun g => pure (.done (g.map fun v => ((o.1, v), o.2))) := by
      funext g
      rcases g with _ | v <;> rfl
    simp only [Option.elim] at hy
    rw [headSearch, advance_oracleStep_bind, hk, free_bind, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hy
    obtain ⟨p, hp, hy⟩ := hy
    simp only [free_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨h1, h2⟩ := freeRun_signCall prims D (headSearchHash prims parameter b o.1)
      (allQueries_headSearchHash prims parameter b o.1) w p hp
    refine ⟨h1, fun h => absurd h (by simp), fun o' ho => ?_⟩
    cases ho
    exact ⟨p.1, rfl, fun w' hle z' hz' => by rw [h2 w' hle z' hz']⟩

/-- Each computation of a sequence in `streamWorld` moves the world by a reflexive and transitive
relation.
Then the sequence moves the world by it. -/
theorem sequenceFin_streamWorld_rel (D : C.Coalition) {β : Type}
    (R : StreamState hs C → StreamState hs C → Prop)
    (hrefl : ∀ w, R w w) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {n : ℕ} (f : Fin n → OracleComp (WorldSpec (RoSpec hs C)) β),
      (∀ i s y, y ∈ support ((simulateQ (streamWorld prims D) (f i)).run s) → R s y.2) →
      ∀ s z, z ∈ support ((simulateQ (streamWorld prims D) (OverPermutation.sequenceFin f)).run s)
          → R s z.2
  | 0, _, _, s, z, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hrefl s
  | n + 1, f, hf, s, z, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, v, hv, rfl⟩ := hz
    exact htrans _ _ _ (hf 0 s y hy)
      (sequenceFin_streamWorld_rel D R hrefl htrans (fun i => f i.succ)
          (fun i => hf i.succ) y.2 v hv)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- The support of the search as a phase with no round.
The state of the adversary stays, the world moves only off the setup cells, an honest result keeps
the outputs and the counters of the first ceremony, and two honest operators with one result of
the first ceremony and one parameter end with one head result. -/
theorem headPhase_support (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (st : net.State)
    (heads : C.Party → Option CeremonyResult) (w : StreamState hs C) :
    ∀ z ∈ support ((headPhase prims D net b s st heads).run w),
      z.1.1 = st ∧ HashStep prims w z.2 ∧
        (∀ i, i ∉ D.1 → ∀ x, z.1.2 i = some x → ∃ o, heads i = some o ∧ x.1.1 = o.1 ∧ x.2 = o.2) ∧
        (∀ i j, i ∉ D.1 → j ∉ D.1 → heads i = heads j → headParameter s i = headParameter s j →
          z.1.2 i = z.1.2 j) := by
  intro z hz
  unfold headPhase executePhase at hz
  simp only [executeRounds, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  unfold startSteps at ha
  have hrel := sequenceFin_streamWorld_rel prims D (HashStep prims) (HashStep.refl prims)
      (fun _ _ _ => HashStep.trans prims) _
    (fun i s' y hy => by
      split_ifs at hy
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact HashStep.refl prims s'
      · exact (headStep_support prims D (headParameter s i) b (heads i) s' y hy).1) w a ha
  have hQ := sequenceFin_streamWorld prims D (fun i (v : Step
      (RoSpec hs C) C E RealSpec HeadResult) c =>
      i ∉ D.1 → (heads i = none → v = .done none) ∧
      ∀ o, heads i = some o → ∃ g : Option (Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V),
        v = .done (g.map fun v => ((o.1, v), o.2)) ∧ ∀ w' : StreamState hs C, c ≤ w'.1 →
          ∀ z' ∈ support (Ready.freeRun prims D (headSearchHash prims
              (headParameter s i) b o.1) w'),
            z'.1 = g) _
    (fun i v c c' h hle hi => ⟨(h hi).1, fun o ho => by
      obtain ⟨g, hg, hrep⟩ := (h hi).2 o ho
      exact ⟨g, hg, fun w' hw' => hrep w' (hle.trans hw')⟩⟩)
    (fun i s' y hy hi => by
      simp only [hi, ↓reduceIte] at hy
      have h := headStep_support prims D (headParameter s i) b (heads i) s' y hy
      exact ⟨h.2.1, h.2.2⟩) w a ha
  refine ⟨rfl, hrel, fun i hi x hx => ?_, fun i j hi hj hij hpar => ?_⟩
  · change (a.1 i).output = some x at hx
    obtain ⟨hnone, hsome⟩ := hQ i hi
    rcases hh : heads i with _ | o
    · rw [hnone hh] at hx
      exact absurd hx (by simp [Step.output])
    · obtain ⟨g, hg, -⟩ := hsome o hh
      rw [hg] at hx
      simp only [Step.output, Option.map_eq_some_iff] at hx
      obtain ⟨v, -, rfl⟩ := hx
      exact ⟨o, rfl, rfl, rfl⟩
  · change (a.1 i).output = (a.1 j).output
    obtain ⟨hni, hsi⟩ := hQ i hi
    obtain ⟨hnj, hsj⟩ := hQ j hj
    rcases hh : heads i with _ | o
    · rw [hni hh, hnj (hij ▸ hh)]
    · obtain ⟨gi, hgi, hri⟩ := hsi o hh
      obtain ⟨gj, hgj, hrj⟩ := hsj o (hij ▸ hh)
      obtain ⟨z', hz'⟩ := OracleComp.support_nonempty
        (Ready.freeRun prims D (headSearchHash prims (headParameter s i) b o.1) a.2)
      have e1 := hri a.2 le_rfl z' hz'
      have e2 := hrj a.2 le_rfl z' (hpar ▸ hz')
      rw [hgi, hgj, ← e1, ← e2]

omit [DecidableEq E] [Fintype E] in
/-- The law of the head.
When each honest first ceremony takes `n` rounds, the head of a bottom tree has the law of its
first ceremony and then the search as a phase with no round. -/
theorem bottomCut_split (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (world : StreamState hs C) (n : ℕ)
    (htimed : ∀ i ∉ D.1, Timed n
      (ceremonyProgram prims K circuits settings i (firstStart b s)).run) :
    (bottomCut prims K circuits settings D net b s n).run world =ᵈ
      ((ceremonyPhase prims K circuits settings D net n (firstStart b s)).run world >>= fun r =>
        (headPhase prims D net b s r.1.1 r.1.2).run r.2) := by
  unfold bottomCut ceremonyPhase headPhase
  rw [show (fun i => CheckTiming.bottomHead prims K circuits settings i (s.operators i) b) =
      fun i => ceremonyProgram prims K circuits settings i (firstStart b s) >>=
        headSearch prims (headParameter s i) b from
    funext fun i => bottomHead_eq prims K circuits settings b s i, ← Nat.add_zero n]
  let net' : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty :=
    { toNetAdversary := net, answer := fun _ l => l.elim }
  have h := WorldSplit.executePhase_split prims D net' n 0 s.adversary
    (fun i => ceremonyProgram prims K circuits settings i (firstStart b s))
    (fun i => headSearch prims (headParameter s i) b) htimed world
  simp only [hybridExecutePhase_real] at h
  simp only [simulateQ_bind, StateT.run_bind] at h ⊢
  exact h

end Head

/-! ## The game reads the honest keys only -/

section Congr

variable {C : Committee}

/-- The seeds of the game read the keys of the honest operators only. -/
theorem gameSeeds_congr (D : C.Coalition) {keys keys' : C.Party → Option (Tsig.Keys C)}
    (h : ∀ i, i ∉ D.1 → keys i = keys' i) : gameSeeds D keys = gameSeeds D keys' := by
  funext T
  unfold gameSeeds
  have hp : (fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys i).isSome = true)) =
      fun i => decide (i ∈ C.holders T ∧ i ∉ D.1 ∧ (keys' i).isSome = true) := funext fun i => by
    by_cases hi : i ∈ D.1
    · simp [hi]
    · simp [hi, h i hi]
  rw [hp]
  split
  · rename_i i hf
    have hi := List.find?_some hf
    simp only [decide_eq_true_eq] at hi
    rw [h i hi.2.1]
  · rfl

/-- The parameter of the game reads the keys of the honest operators only. -/
theorem gameParam_congr (D : C.Coalition) {keys keys' : C.Party → Option (Tsig.Keys C)}
    (h : ∀ i, i ∉ D.1 → keys i = keys' i) : gameParam D keys = gameParam D keys' := by
  unfold gameParam
  have hp : (fun i => decide (i ∉ D.1 ∧ (keys i).isSome = true)) =
      fun i => decide (i ∉ D.1 ∧ (keys' i).isSome = true) := funext fun i => by
    by_cases hi : i ∈ D.1
    · simp [hi]
    · simp [hi, h i hi]
  rw [hp]
  split
  · rename_i i hf
    have hi := List.find?_some hf
    simp only [decide_eq_true_eq] at hi
    rw [h i hi.1]
  · rfl

end Congr

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
