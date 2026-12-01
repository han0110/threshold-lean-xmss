module

public import ThresholdLeanXmssDkg.Proofs.DealerSearch
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGen
public import ThresholdLeanXmssDkg.Proofs.World.Prg
public import ThresholdLeanXmssDkg.Proofs.Completeness.TopRuns

/-!
# The keys of the seed generation and the abort of the dealer
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section SeedGenBind

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} (prims : Primitives hs C)

/-- The keys of every operator from the values of the derivations. -/
def valueKeys (values : List Seed) : C.Party → Option (Tsig.Keys C) :=
  fun i => some (keysFromValues values i)

/-- The honest seed generation before a continuation `K` gives the keys from the derivations to
`K`. -/
theorem evalDist_seedGen_bind {α : Type}
    (K : (C.Party → Option (Tsig.Keys C)) → OracleComp (LocalSpec hs C) α) :
    (simulateQ prims.localAnswer (honestStart (fun i =>
        (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) >>=
        honestRounds setupRounds >>= K)).run' ∅ =ᵈ
      (simulateQ prims.localAnswer (OverPermutation.sequenceFin
          (fun _ => liftComp sampleParts (LocalSpec hs C)) >>=
        fun parts => seedGenDerivations prims parts >>= fun values =>
          K (valueKeys values))).run' ∅ := by
  refine (((sameRun_seedGen (E := E) prims).bind fun keys =>
    SameRun.refl prims (K keys)).run'_eq).trans ?_
  rw [bind_assoc]
  refine (evalDist_run'_bind_congr prims _ (fun parts => seedGenRest (E := E) prims parts >>= K)
    (fun parts => seedGenDerivations prims parts >>= fun _ =>
      seedGenRest (E := E) prims parts >>= K)
      ∅ fun p _ => (evalDist_run'_prepend prims (seedGenDerivations prims p.1) _ _).symm).trans ?_
  refine evalDist_run'_bind_congr prims _ _ _ ∅ fun p hp => ?_
  refine evalDist_run'_bind_congr prims (seedGenDerivations prims p.1) _ _ p.2 fun q hq => ?_
  have hp0 := (localRun_support _ ∅ p hp).2.1 (noMpc_empty prims)
  obtain ⟨_, hq0, hqv⟩ := localRun_support _ p.2 q hq
  have hout : ∀ z ∈ support ((simulateQ prims.localAnswer
      (seedGenRest (E := E) prims p.1)).run q.2), z.1 = valueKeys q.1 := by
    intro z hz
    obtain ⟨hle, hz0, hzv⟩ := localRun_support _ q.2 z hz
    have hagree := agrees_hashOf prims (hz0 (hq0 hp0))
    have hk := hzv _ (good_hashOf prims z.2) hagree
    have hv := hqv _ (good_hashOf prims z.2) (hagree.mono hle)
    rw [simulateQ_fixedLocal_seedGenRest, support_pure, Set.mem_singleton_iff] at hk
    rw [simulateQ_fixedLocal_seedGenDerivations, support_pure, Set.mem_singleton_iff] at hv
    rw [hk, hv]
    funext i
    rw [valueKeys, keysFromValues_map]
  refine (evalDist_run'_bind_congr prims _ K (fun _ => K (valueKeys q.1)) q.2
    fun z hz => by rw [hout z hz]).trans ?_
  exact evalDist_run'_prepend prims _ _ _

end SeedGenBind

section Hop

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- Bottom tree `b` of the clear ceremony as a local computation. -/
def dealtBottomLocal (hash : Hash C (OracleComp (unifSpec + hs)))
    (keys : C.Party → Option (Tsig.Keys C)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) →
      OracleComp (unifSpec + hs) (Option Tsig.BottomTree)
  | some (top, leaves) => bottomOf <$> referenceTree hash.toHash
      (Tsig.F hash.toHash (gameSeeds noCoalition keys)) (gameParam noCoalition keys)
      ⟨leaves, top.root⟩ (.bottom b)
  | none => pure none

theorem dealtBottom_eq (hash : Hash C (OracleComp (unifSpec + hs)))
    (keys : C.Party → Option (Tsig.Keys C)) (b : Fin (2 ^ LAYER_HEIGHT))
    (top : Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))) :
    dealtBottom hash keys b top = free (dealtBottomLocal hash keys b top) := by
  rcases top with _ | ⟨top, leaves⟩ <;> simp [dealtBottom, dealtBottomLocal]

/-- The clear ceremonies of `referenceDkg` on the keys `keys`. -/
def referenceTrees (hash : Hash C (OracleComp (unifSpec + hs))) (b : Fin (2 ^ LAYER_HEIGHT))
    (keys : C.Party → Option (Tsig.Keys C)) : OracleComp (unifSpec + hs) (SetupOutputs C) := do
  let top ← dealtTopLocal hash keys
  let bottom ← dealtBottomLocal hash keys b top
  pure fun i => (keys i, top, bottom)

/-- `referenceDkg b` is the seed generation and the clear ceremonies on the free copy. -/
theorem referenceDkg_eq (hash : Hash C (OracleComp (unifSpec + hs))) (b : Fin (2 ^ LAYER_HEIGHT)) :
    referenceDkg (E := E) hash b = free (seedGenLocal (E := E) hash >>= referenceTrees hash b) := by
  let WM := OracleComp (WorldSpec hs)
  unfold referenceDkg seedGenLocal
  erw [executePhase_honestNet]
  rw [bind_map_left (m := WM)]
  conv_rhs => rw [free_bind]
  refine bind_congr (m := WM) fun keys => ?_
  simp only [referenceTrees, dealtTop_eq, dealtBottom_eq, free_bind, free_pure]

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- The clear ceremonies on the keys of the derivations of `parts`. -/
def realBranch (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Parts C) :
    ProbComp (SetupOutputs C) :=
  (simulateQ prims.localAnswer (seedGenDerivations prims parts >>= fun values =>
    referenceTrees prims.hash b (valueKeys values))).run' ∅

/-- The dealer on the local oracles. -/
def dealerBranch (b : Fin (2 ^ LAYER_HEIGHT)) : ProbComp (SetupOutputs C) :=
  (simulateQ prims.localAnswer (Dkg.dealerDkg prims.hash.toHash b)).run' ∅

/-- `referenceDkg` on the local oracles samples the parts and then runs `realBranch`. -/
theorem referenceDkg_branch (b : Fin (2 ^ LAYER_HEIGHT)) :
    Prod.fst <$> prims.runWorld (referenceDkg (E := E) prims.hash b) =ᵈ
      (OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) >>=
        realBranch prims b) := by
  rw [referenceDkg_eq, fst_runWorld_free]
  refine (evalDist_seedGen_bind (E := E) prims _).trans ?_
  rw [← liftComp_sequenceFin, run'_localAnswer_liftComp_bind]
  exact .rfl

/-- `dealerDkg` on the local oracles is `dealerBranch`. -/
theorem dealerDkg_local (b : Fin (2 ^ LAYER_HEIGHT)) :
    Prod.fst <$> prims.runWorld (World.dealerDkg prims.hash b) = dealerBranch prims b :=
  fst_runWorld_free prims _

/-- With distinct derivation inputs, the clear ceremonies on the derived keys have the distribution
of the dealer. -/
def RealBranchDealt : Prop :=
  ∀ (b : Fin (2 ^ LAYER_HEIGHT)) (parts : C.Party → Parts C), (seedGenInputs parts).Nodup →
    realBranch prims b parts =ᵈ dealerBranch prims b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `SeedGenHop` from `RealBranchDealt`. -/
theorem seedGenHop_of_realBranchDealt
    (hdealt : ∀ (Th : HashInput → HashOutput) (aes : Aes),
      RealBranchDealt (Primitives.typed (C := C) Th aes)) :
    SeedGenHop (C := C) (E := E) := by
  intro Th aes b
  let prims := Primitives.typed (C := C) Th aes
  let : MeasurableSpace (SetupOutputs C) := ⊤
  have hreal := referenceDkg_branch (E := E) prims b
  have hideal : Prod.fst <$> prims.runWorld (World.dealerDkg prims.hash b) =ᵈ
      (OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) >>= fun _ =>
        dealerBranch prims b) :=
    (EvalDistEq.of_eq (dealerDkg_local prims b)).trans (OracleComp.EvalDistEq.bind_const _ _).symm
  have hbound := probEvent_seedGen_collision (C := C)
  rw [ThresholdLeanXmssSecurity.card_seed] at hbound
  calc measureTVDist _ _ = measureTVDist
        (OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) >>=
          realBranch prims b)
        (OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) >>= fun _ =>
          dealerBranch prims b) := by
        unfold measureTVDist
        rw [hreal.evalDist_eq, hideal.evalDist_eq]
    _ ≤ (Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
          ¬ (seedGenInputs parts).Nodup]).toReal :=
        measureTVDist_bind_left_le_prEvent_of_evalDistEq _ _ _ _
          fun parts hnd => hdealt Th aes b parts (not_not.mp hnd)
    _ ≤ ((((Fintype.card C.Term ^ 2 + Fintype.card C.Pair ^ 2 : ℕ) : ℝ≥0∞) *
          ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (by exact_mod_cast hbound)
    _ = ((Fintype.card C.Term ^ 2 + Fintype.card C.Pair ^ 2 : ℕ) : ℝ) / 2 ^ 256 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          div_eq_mul_inv]
        norm_num
    _ ≤ derivedKeyCollision C := by
        unfold derivedKeyCollision termCount
        gcongr
        · rw [card_term]
        · exact card_pair_le C

end Hop

section DealerAbort

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee}

/-- A uniform draw at the start of a run in the lazy model from a table. -/
theorem runIn_lazyFrom_liftM_bind {α β : Type} (cache : hs.QueryCache) (pc : ProbComp α)
    (rest : α → OracleComp (unifSpec + hs) β) :
    runIn (lazyFrom cache) ((liftM pc : OracleComp (unifSpec + hs) α) >>= rest) =
      pc >>= fun a => runIn (lazyFrom cache) (rest a) := by
  simp only [runIn_lazyFrom, simulateQ_bind]
  exact roSim.run'_liftM_bind _ pc _ cache

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The dealer lacks an output only when bottom tree `b` fails. -/
theorem dealerDkg_event_eq (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    (fun r : SetupOutputs C => decide (∃ i, (r i).1 = none ∨ (r i).2.1 = none ∨
        (r i).2.2 = none)) <$> Dkg.dealerDkg hash b =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun p =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun _ =>
      (fun z => decide (z = none)) <$>
        (topWithLeaves hash (Tsig.lanes2 p) (fun T => Tsig.lanes4 (s T)) >>= fun w =>
          Tsig.bottomTree hash (Tsig.lanes2 p) (fun T => Tsig.lanes4 (s T)) w.1 b) := by
  have j : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
  unfold Dkg.dealerDkg Tsig.dealerKeyGen topWithLeaves
  simp only [map_bind, bind_assoc, pure_bind, map_pure]
  refine bind_congr fun p => bind_congr fun s => bind_congr fun _ => bind_congr fun top =>
    bind_congr fun _ => ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun z => ?_
  simp only [Function.comp_apply, reduceCtorEq, false_or]
  exact congrArg pure (decide_eq_decide.2 ⟨fun ⟨_, h⟩ => h, fun h => ⟨j, h⟩⟩)

theorem prEvent_dealerOutputs_typedCache (Th : HashInput → HashOutput) (aes : Aes)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Pr{let r ← dealerOutputs (typedHash C aes) (typedCache Th) b}[∃ i,
        (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none] ≤ Tsig.searchFailure := by
  unfold dealerOutputs
  have h1 : Pr{let r ← runIn (lazyFrom (typedCache Th)) (Dkg.dealerDkg (typedHash C aes).toHash b)}[
      ∃ i, (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none] =
      Pr{let z ← runIn (lazyFrom (typedCache Th)) ((fun r : SetupOutputs C => decide (∃ i,
        (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none)) <$>
          Dkg.dealerDkg (typedHash C aes).toHash b)}[z = true] := by
    rw [runIn_lazyFrom_map, prEvent_map]
    simp only [decide_eq_true_eq]
  rw [h1, dealerDkg_event_eq, runIn_lazyFrom_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun p => ?_
  rw [runIn_lazyFrom_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
  rw [runIn_lazyFrom_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun _ => ?_
  rw [runIn_lazyFrom_map, prEvent_map]
  simp only [decide_eq_true_eq]
  exact prEvent_bottomTree_none_typedCache (C := C) Th (Tsig.lanes2 p)
    (fun T => Tsig.lanes4 (s T)) b

/-- `DealerAbort` holds.
The top tree never fails, and bottom tree `b` fails with probability at most `searchFailure`. -/
theorem dealerAbort : DealerAbort (C := C) := by
  intro Th aes b
  have e := prEvent_map ((Primitives.typed (C := C) Th aes).runWorld
    (World.dealerDkg (Primitives.typed (C := C) Th aes).hash b)) (fun r => r.1)
    (fun r : SetupOutputs C => ∃ i, (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none)
  rw [(Primitives.typed (C := C) Th aes).fst_map_runWorld_dealerDkg b] at e
  refine (congrArg ENNReal.toReal e).symm.trans_le ?_
  rw [← toReal_searchFailure]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (pow_ne_zero _ two_ne_zero)))
    (prEvent_dealerOutputs_typedCache Th aes b)

end DealerAbort


section TreeCells

attribute [local instance] Classical.propDecidable

open Reduction.MapMonad (mapHash)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A cell of `H` that is no setup cell. -/
abbrev TreeCell : Type := {t : ι // ∀ q, t ≠ prims.setupCell q}

/-- The oracle of the tree cells. -/
abbrev TreeSpec : OracleSpec (TreeCell prims) := fun t => hs.Range t.1

/-- A tree cell as one query of `H` of the local oracles. -/
def treeImpl : QueryImpl (TreeSpec prims) (OracleComp (LocalSpec hs C)) := fun t =>
  (query (spec := LocalSpec hs C) (.inr (.inl t.1)) : OracleComp (LocalSpec hs C) _)

/-- The signing hash calls of `prims` on the tree cells, when no lanes cell is a setup cell. -/
def treeHash (hlanes : ∀ x q, prims.lanesCell x ≠ prims.setupCell q) :
    Tsig.Hash C (OracleComp (TreeSpec prims)) where
  lanes x := prims.lanesDecode x <$>
    (query (spec := TreeSpec prims) ⟨prims.lanesCell x, hlanes x⟩ : OracleComp (TreeSpec prims) _)
  prf seed x := prims.prfDecode seed x <$> (query (spec := TreeSpec prims)
    ⟨prims.prfCell seed x, prims.prfCell_ne_setupCell seed x⟩ : OracleComp (TreeSpec prims) _)
  mask key x message J := prims.maskDecode key x message J <$> (query (spec := TreeSpec prims)
    ⟨prims.maskCell key x message J, prims.maskCell_ne_setupCell key x message J⟩ :
      OracleComp (TreeSpec prims) _)

theorem mapHash_treeHash (hlanes : ∀ x q, prims.lanesCell x ≠ prims.setupCell q) :
    mapHash (fun {β} (oa : OracleComp (TreeSpec prims) β) => simulateQ (treeImpl prims) oa)
      (treeHash prims hlanes) = prims.hash.toHash := by
  have hl : ∀ x, simulateQ (treeImpl prims) ((treeHash prims hlanes).lanes x) =
      liftStreams (prims.real.lanes x) := fun x => by
    rw [prims.lanes_eq]
    simp [treeHash, treeImpl, liftStreams]
  have hp : ∀ seed x, simulateQ (treeImpl prims) ((treeHash prims hlanes).prf seed x) =
      liftStreams (prims.real.prf seed x) := fun seed x => by
    rw [prims.prf_eq]
    simp [treeHash, treeImpl, liftStreams]
  have hm : ∀ key x message J,
      simulateQ (treeImpl prims) ((treeHash prims hlanes).mask key x message J) =
        liftStreams (prims.real.mask key x message J) := fun key x message J => by
    rw [prims.mask_eq]
    simp [treeHash, treeImpl, liftStreams]
  simp only [mapHash, hl, hp, hm]
  rfl

/-- The signing hash calls of `prims` with `H` fixed to `h`. -/
def fixedSigningHash (h : (t : ι) → hs.Range t) : Tsig.Hash C Id where
  lanes x := pure (prims.lanesDecode x (h (prims.lanesCell x)))
  prf seed x := pure (prims.prfDecode seed x (h (prims.prfCell seed x)))
  mask key x message J :=
    pure (prims.maskDecode key x message J (h (prims.maskCell key x message J)))

theorem mapHash_fixedLocal (h : (t : ι) → hs.Range t) :
    mapHash (fun {β} (oa : OracleComp (LocalSpec hs C) β) => simulateQ (fixedLocal prims h) oa)
      prims.hash.toHash = mapHash Tsig.idProb (fixedSigningHash prims h) := by
  have hl : ∀ x, simulateQ (fixedLocal prims h) (liftStreams (C := C) (prims.real.lanes x)) =
      pure (prims.lanesDecode x (h (prims.lanesCell x))) := fun x => by
    rw [prims.lanes_eq]
    simp [liftStreams, fixedLocal, fixedImpl]
    rfl
  have hp : ∀ seed x,
      simulateQ (fixedLocal prims h) (liftStreams (C := C) (prims.real.prf seed x)) =
      pure (prims.prfDecode seed x (h (prims.prfCell seed x))) := fun seed x => by
    rw [prims.prf_eq]
    simp [liftStreams, fixedLocal, fixedImpl]
    rfl
  have hm : ∀ key x message J, simulateQ (fixedLocal prims h)
      (liftStreams (C := C) (prims.real.mask key x message J)) =
        pure (prims.maskDecode key x message J (h (prims.maskCell key x message J))) :=
    fun key x message J => by
    rw [prims.mask_eq]
    simp [liftStreams, fixedLocal, fixedImpl]
    rfl
  simp only [mapHash, Primitives.hash, prgHash, hl, hp, hm]
  rfl

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The tree cells of a cache. -/
def treePart (s : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if ∀ q, t ≠ prims.setupCell q then s t else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem treePart_apply (s : hs.QueryCache) (t : ι) :
    treePart prims s t = if ∀ q, t ≠ prims.setupCell q then s t else none := rfl

theorem treePart_step (t : TreeCell prims) (s : hs.QueryCache) :
    Prod.map id (treePart prims) <$> ((prims.localAnswer ∘ₛ treeImpl prims) t).run s =
      ((prims.localAnswer ∘ₛ treeImpl prims) t).run (treePart prims s) := by
  have e : (prims.localAnswer ∘ₛ treeImpl prims) t = prims.hashAnswer t.1 :=
    (simulateQ_query _ _).trans (id_map _)
  rw [e]
  by_cases hfix : IsFixed prims t.1
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hfix
    rw [hashAnswer_of_isFixed prims hu]
    simp
  · rw [hashAnswer_of_not_isFixed prims hfix, OracleSpec.randomOracle]
    have hpart : treePart prims s t.1 = s t.1 := by simp only [treePart_apply, t.2, implies_true,
      ne_eq, not_false_eq_true, ↓reduceIte]
    rcases hs : s t.1 with _ | u
    · rw [QueryImpl.withCaching_run_none _ hs, QueryImpl.withCaching_run_none _ (hpart.trans hs),
        Functor.map_map]
      congr 1
      funext u
      simp only [Prod.map, id]
      congr 1
      ext1 q
      by_cases hq : q = t.1
      · subst hq
        simp only [treePart_apply, t.2, ne_eq, not_false_eq_true, implies_true, ↓reduceIte,
          QueryCache.cacheQuery_self]
      · rw [treePart_apply, QueryCache.cacheQuery_of_ne _ _ hq, QueryCache.cacheQuery_of_ne _ _ hq,
          treePart_apply]
    · rw [QueryImpl.withCaching_run_some _ hs, QueryImpl.withCaching_run_some _ (hpart.trans hs)]
      simp

/-- A computation on the tree cells reads only the tree cells of the cache. -/
theorem run'_treePart {α : Type} (oa : OracleComp (TreeSpec prims) α) (s : hs.QueryCache) :
    (simulateQ prims.localAnswer (simulateQ (treeImpl prims) oa)).run' s =
      (simulateQ prims.localAnswer (simulateQ (treeImpl prims) oa)).run' (treePart prims s) := by
  rw [← QueryImpl.simulateQ_compose]
  exact run'_simulateQ_eq_of_query_map_eq _ _ (treePart prims) (treePart_step prims) oa s

omit [∀ t, SampleableType (hs.Range t)] in
theorem treePart_cacheQuery (s : hs.QueryCache) (q : SetupQuery C)
    (u : hs.Range (prims.setupCell q)) :
    treePart prims (s.cacheQuery (prims.setupCell q) u) = treePart prims s := by
  ext1 t
  by_cases e : t = prims.setupCell q
  · subst e
    have hn : ¬ ∀ q', prims.setupCell q ≠ prims.setupCell q' := fun h => h q rfl
    simp only [treePart_apply, hn, ↓reduceIte]
  · rw [treePart_apply, treePart_apply, QueryCache.cacheQuery_of_ne _ _ e]

/-- A fresh setup hash is a decoded fresh answer. -/
theorem setupHash_run_fresh (q : SetupQuery C) {s : hs.QueryCache}
    (hfresh : s (prims.setupCell q) = none) :
    (simulateQ prims.localAnswer (liftStreams (C := C)
        (prims.setupEquiv q <$> prims.setupQuery q))).run s =
      (fun u => (prims.setupEquiv q u, s.cacheQuery (prims.setupCell q) u)) <$>
        ($ᵗ hs.Range (prims.setupCell q)) := by
  have e : liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q) =
      prims.setupEquiv q <$> (query (spec := LocalSpec hs C) (.inr (.inl (prims.setupCell q))) :
        OracleComp (LocalSpec hs C) _) := by
    simp [liftStreams, Primitives.setupQuery]
  have hq : simulateQ prims.localAnswer (query (spec := LocalSpec hs C)
      (.inr (.inl (prims.setupCell q))) : OracleComp (LocalSpec hs C) _) =
        prims.hashAnswer (prims.setupCell q) :=
    (simulateQ_query _ _).trans (id_map _)
  rw [e, simulateQ_map, hq, StateT.run_map, prims.hashAnswer_setupCell_run_fresh q hfresh,
    Functor.map_map]

/-- Fresh distinct setup hashes, with a continuation on the tree cells. -/
theorem evalDist_fresh_mapM_bind {β : Type} (qs : List (SetupQuery C)) :
    ∀ (k : List Seed → OracleComp (TreeSpec prims) β) (s : hs.QueryCache), qs.Nodup →
      (∀ q ∈ qs, s (prims.setupCell q) = none) →
      (simulateQ prims.localAnswer (qs.mapM (fun q => liftStreams (C := C)
          (prims.setupEquiv q <$> prims.setupQuery q)) >>= fun v =>
          simulateQ (treeImpl prims) (k v))).run' s =ᵈ
        ((qs.mapM fun _ => $ᵗ Seed) >>= fun v =>
          (simulateQ prims.localAnswer (simulateQ (treeImpl prims) (k v))).run' s) := by
  induction qs with
  | nil => intro k s _ _; simp
  | cons q qs ih =>
    intro k s hnd hfresh
    rw [List.nodup_cons] at hnd
    have hne : ∀ q' ∈ qs, prims.setupCell q' ≠ prims.setupCell q := fun q' hq' e =>
      hnd.1 (prims.setupCell_injective e ▸ hq')
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      setupHash_run_fresh prims q (hfresh q (List.mem_cons_self ..)), bind_map_left, map_bind]
    have hstep : ∀ u : hs.Range (prims.setupCell q),
        (Prod.fst <$> (simulateQ prims.localAnswer (qs.mapM (fun q => liftStreams (C := C)
          (prims.setupEquiv q <$> prims.setupQuery q)) >>= fun v =>
            simulateQ (treeImpl prims) (k (prims.setupEquiv q u :: v)))).run
              (s.cacheQuery (prims.setupCell q) u)) =ᵈ
          ((qs.mapM fun _ => $ᵗ Seed) >>= fun v =>
            (simulateQ prims.localAnswer (simulateQ (treeImpl prims)
              (k (prims.setupEquiv q u :: v)))).run' s) := fun u => by
      have h := ih (fun v => k (prims.setupEquiv q u :: v)) (s.cacheQuery (prims.setupCell q) u)
        hnd.2 (fun q' hq' => by
          rw [QueryCache.cacheQuery_of_ne _ _ (hne q' hq')]
          exact hfresh q' (List.mem_cons_of_mem _ hq'))
      have hframe : ∀ v, (simulateQ prims.localAnswer (simulateQ (treeImpl prims)
          (k (prims.setupEquiv q u :: v)))).run' (s.cacheQuery (prims.setupCell q) u) =
          (simulateQ prims.localAnswer (simulateQ (treeImpl prims)
            (k (prims.setupEquiv q u :: v)))).run' s := fun v => by
        rw [run'_treePart prims _ (s.cacheQuery (prims.setupCell q) u), run'_treePart prims _ s,
          treePart_cacheQuery]
      simp only [hframe] at h
      rw [StateT.run'_eq] at h
      exact h
    refine (EvalDistEq.bind_right _ hstep).trans ?_
    refine (EvalDistEq.of_eq (bind_map_left (prims.setupEquiv q) _ (fun a =>
      (qs.mapM fun _ => $ᵗ Seed) >>= fun v => (simulateQ prims.localAnswer
        (simulateQ (treeImpl prims) (k (a :: v)))).run' s)).symm).trans ?_
    exact (prims.setupEquiv_uniform q).bind_left _

end TreeCells

section Dealt

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

open Reduction.MapMonad (mapHash)

variable {C : Committee}

/-- Bottom tree `b` of the clear ceremony on the held top tree, for the signing hash calls. -/
def clearBottom {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (b : Fin (2 ^ LAYER_HEIGHT))
    (keys : C.Party → Option (Tsig.Keys C)) :
    Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) → m (Option Tsig.BottomTree)
  | some (top, leaves) => bottomOf <$> referenceTree hash
      (Tsig.F hash (gameSeeds noCoalition keys)) (gameParam noCoalition keys)
      ⟨leaves, top.root⟩ (.bottom b)
  | none => pure none

/-- The top tree of the clear ceremony, for the signing hash calls. -/
def clearTop {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)
    (keys : C.Party → Option (Tsig.Keys C)) :
    m (Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT))) :=
  if ∀ i, (keys i).isSome then
    topPair <$> referenceTree hash (Tsig.F hash (gameSeeds noCoalition keys))
      (gameParam noCoalition keys) emptyHeld .top
  else pure none

/-- The clear ceremonies on the keys `keys`, for the signing hash calls `hash`. -/
def clearTrees {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (b : Fin (2 ^ LAYER_HEIGHT))
    (keys : C.Party → Option (Tsig.Keys C)) : m (SetupOutputs C) := do
  let top ← clearTop hash keys
  let bottom ← clearBottom hash b keys top
  pure fun i => (keys i, top, bottom)

/-- The trees of the dealer from `P`, the seeds and the pair keys. -/
def dealtTrees {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (b : Fin (2 ^ LAYER_HEIGHT))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    m (SetupOutputs C) := do
  let top ← Tsig.topTree hash publicParam seeds
  let leaves ← topLeaves hash publicParam top.chainEnds
  let bottom ← Tsig.bottomTree hash publicParam seeds top b
  pure fun i => (some (dealtKeys publicParam seeds pairKeys i), some (top, leaves), bottom)

section Map

open Reduction.MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Tsig.Hash C m)

include map_pure map_bind

theorem clearTrees_map_monad (b : Fin (2 ^ LAYER_HEIGHT))
    (keys : C.Party → Option (Tsig.Keys C)) :
    φ (clearTrees hash b keys) = clearTrees (mapHash φ hash) b keys := by
  unfold clearTrees clearTop
  rw [map_bind]
  by_cases hall : ∀ i, (keys i).isSome
  · simp only [hall, implies_true, ↓reduceIte, EthLib.Cryptography.HashSig.map_monad_map φ map_pure map_bind,
      referenceTree_map_monad φ map_pure map_bind]
    refine bind_congr fun top => ?_
    rcases top with _ | ⟨top, leaves⟩
    · simp only [clearBottom, map_bind, map_pure]
    · simp only [clearBottom, map_bind, map_pure, EthLib.Cryptography.HashSig.map_monad_map φ map_pure map_bind,
        referenceTree_map_monad φ map_pure map_bind]
  · simp only [hall, ↓reduceIte, map_pure, pure_bind, map_bind, clearBottom]

theorem dealtTrees_map_monad (b : Fin (2 ^ LAYER_HEIGHT)) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    φ (dealtTrees hash b publicParam seeds pairKeys) =
      dealtTrees (mapHash φ hash) b publicParam seeds pairKeys := by
  simp only [dealtTrees, map_bind, map_pure, topTree_map_monad φ map_pure map_bind,
    topLeaves_map_monad φ map_pure map_bind, bottomTree_map_monad φ map_pure map_bind]

end Map

theorem dealtKeys_eq_keys (publicParam : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (top : Tsig.TopTree) :
    (fun i => some (dealtKeys publicParam seeds pairKeys i)) =
      fun i => some ((⟨publicParam, seeds, pairKeys, top⟩ : Tsig.Dealer C).keys i) := rfl

/-- With a fixed hash, the clear ceremonies on the dealt keys give the trees of the dealer. -/
theorem clearTrees_dealt_run (hash : Tsig.Hash C Id) (b : Fin (2 ^ LAYER_HEIGHT))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    (clearTrees hash b fun i => some (dealtKeys publicParam seeds pairKeys i)).run =
      (dealtTrees hash b publicParam seeds pairKeys).run := by
  rw [dealtKeys_eq_keys publicParam seeds pairKeys (Tsig.topTree hash publicParam seeds).run]
  unfold clearTrees dealtTrees clearTop
  simp only [Option.isSome_some, implies_true, ↓reduceIte, gameSeeds_dealer, gameParam_dealer]
  rw [Id.run_bind, Id.run_map, referenceTree_top]
  dsimp only [topPair, clearBottom]
  rw [gameSeeds_dealer, gameParam_dealer, Id.run_bind, Id.run_map,
    referenceTree_bottom hash _ _ _ _ rfl rfl b, Id.run_bind, Id.run_bind, Id.run_bind]
  funext i
  rcases (Tsig.bottomTree hash publicParam seeds (Tsig.topTree hash publicParam seeds).run b).run
    with _ | tree <;> rfl

/-- `dealerDkg` samples `P`, the seeds and the pair keys, and then builds the trees of the
dealer. -/
theorem dealerDkg_eq_dealtTrees {κ : Type} {hs : OracleSpec κ}
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Dkg.dealerDkg hash b =
      (liftM ($ᵗ BitVec 128 : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun p =>
      (liftM ($ᵗ (C.Term → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun s =>
      (liftM ($ᵗ (C.Pair → BitVec 256) : ProbComp _) : OracleComp (unifSpec + hs) _) >>= fun k =>
        dealtTrees hash b (Tsig.lanes2 p) (fun T => Tsig.lanes4 (s T))
          (fun q => Tsig.lanes4 (k q)) := by
  unfold Dkg.dealerDkg Tsig.dealerKeyGen dealtTrees
  simp only [bind_assoc, pure_bind]
  rfl

end Dealt

section RealBranch

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} (prims : Primitives hs C)

open Reduction.MapMonad (mapHash)

/-- Two computations whose outputs agree with `H` fixed to any `h` of the table have the same
distribution from a cache with no cell of the table (lazy sampling). -/
theorem evalDist_run'_eq_of_fixedLocal {α : Type} (A B : OracleComp (LocalSpec hs C) α)
    (s : hs.QueryCache) (hn : NoMpc prims s)
    (h : ∀ hf, Good prims hf → ∀ x ∈ support (simulateQ (fixedLocal prims hf) A),
      ∀ y ∈ support (simulateQ (fixedLocal prims hf) B), x = y) :
    (simulateQ prims.localAnswer A).run' s =ᵈ (simulateQ prims.localAnswer B).run' s := by
  let AB := A >>= fun x => B >>= fun y => pure (x, y)
  have hmap : ∀ {β γ : Type} (f : β → γ) (oa : OracleComp (LocalSpec hs C) β),
      (simulateQ prims.localAnswer (f <$> oa)).run' s =
        f <$> (simulateQ prims.localAnswer oa).run' s := fun f oa => by
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  have hfst : (simulateQ prims.localAnswer (Prod.fst <$> AB)).run' s =ᵈ
      (simulateQ prims.localAnswer A).run' s := by
    have e : Prod.fst <$> AB = A >>= fun x => B >>= fun _ => pure x := by
      simp only [AB, map_bind, map_pure]
    rw [e]
    have hswap := (sameRun_swap prims A B (fun x _ => pure x) s).map Prod.fst
    rw [← StateT.run'_eq, ← StateT.run'_eq] at hswap
    refine hswap.trans ?_
    simp only [bind_pure]
    exact evalDist_run'_prepend prims B A s
  have hsnd : (simulateQ prims.localAnswer (Prod.snd <$> AB)).run' s =ᵈ
      (simulateQ prims.localAnswer B).run' s := by
    have e : Prod.snd <$> AB = A >>= fun _ => B := by
      simp only [AB, map_bind, map_pure, bind_pure]
    rw [e]
    exact evalDist_run'_prepend prims A B s
  have key : ∀ p ∈ support ((simulateQ prims.localAnswer AB).run s), p.1.1 = p.1.2 := by
    intro p hp
    obtain ⟨-, hn', hd⟩ := localRun_support AB s p hp
    have hmem := hd (hashOf prims p.2) (good_hashOf prims p.2) (agrees_hashOf prims (hn' hn))
    simp only [AB, simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hmem
    obtain ⟨x, hx, y, hy, he⟩ := hmem
    rw [he]
    exact h _ (good_hashOf prims p.2) x hx y hy
  have hmid : Prod.fst <$> (simulateQ prims.localAnswer AB).run' s =ᵈ
      Prod.snd <$> (simulateQ prims.localAnswer AB).run' s := by
    rw [StateT.run'_eq, Functor.map_map, Functor.map_map, map_eq_bind_pure_comp,
      map_eq_bind_pure_comp]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun p hp => ?_
    simp only [Function.comp_apply, key p hp]
    exact EvalDistEq.rfl
  rw [hmap] at hfst hsnd
  exact hfst.symm.trans (hmid.trans hsnd)

/-- With dealt keys, the clear ceremonies have the distribution of the trees of the dealer. -/
theorem evalDist_referenceTrees_dealt (b : Fin (2 ^ LAYER_HEIGHT)) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    (simulateQ prims.localAnswer (referenceTrees prims.hash b
        fun i => some (dealtKeys publicParam seeds pairKeys i))).run' ∅ =ᵈ
      (simulateQ prims.localAnswer
        (dealtTrees prims.hash.toHash b publicParam seeds pairKeys)).run' ∅ := by
  have href : ∀ keys, referenceTrees prims.hash b keys = clearTrees prims.hash.toHash b keys :=
    fun _ => rfl
  rw [href]
  refine evalDist_run'_eq_of_fixedLocal prims _ _ ∅ (noMpc_empty prims) fun hf _ x hx y hy => ?_
  have hφ := fun {β γ : Type} (x : OracleComp (LocalSpec hs C) β) f =>
    simulateQ_bind (fixedLocal prims hf) x (f : β → OracleComp (LocalSpec hs C) γ)
  rw [clearTrees_map_monad (fun {β} oa => simulateQ (fixedLocal prims hf) oa)
    (fun b => simulateQ_pure _ b) hφ, mapHash_fixedLocal,
    ← clearTrees_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind] at hx
  rw [dealtTrees_map_monad (fun {β} oa => simulateQ (fixedLocal prims hf) oa)
    (fun b => simulateQ_pure _ b) hφ, mapHash_fixedLocal,
    ← dealtTrees_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind] at hy
  simp only [Tsig.idProb, support_pure, Set.mem_singleton_iff] at hx hy
  rw [hx, hy, clearTrees_dealt_run]

/-- `RealBranchDealt` holds when no lanes cell is a setup cell. -/
theorem realBranchDealt_of_lanesCell (hlanes : ∀ x q, prims.lanesCell x ≠ prims.setupCell q) :
    RealBranchDealt prims := by
  intro b parts hnd
  let X : (C.Party → Option (Tsig.Keys C)) → ProbComp (SetupOutputs C) := fun keys =>
    (simulateQ prims.localAnswer (simulateQ (treeImpl prims)
      (clearTrees (treeHash prims hlanes) b keys))).run' ∅
  have href : ∀ keys, referenceTrees prims.hash b keys =
      simulateQ (treeImpl prims) (clearTrees (treeHash prims hlanes) b keys) := fun keys => by
    rw [clearTrees_map_monad (fun {β} oa => simulateQ (treeImpl prims) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_treeHash]
    rfl
  have step1 : realBranch prims b parts =ᵈ
      ((seedGenInputs parts).mapM (fun _ => $ᵗ Seed) >>= fun values => X (valueKeys values)) := by
    unfold realBranch seedGenDerivations
    simp only [href]
    exact evalDist_fresh_mapM_bind prims _
      (fun values => clearTrees (treeHash prims hlanes) b (valueKeys values)) ∅ hnd
      (fun _ _ => rfl)
  have step2 : ((seedGenInputs parts).mapM (fun _ => $ᵗ Seed) >>= fun values =>
      X (valueKeys values)) =ᵈ
      (($ᵗ BitVec 128 : ProbComp _) >>= fun p => ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>=
        fun s => ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun k =>
          X fun i => some (dealtKeys (Tsig.lanes2 p) (fun T => Tsig.lanes4 (s T))
            (fun q => Tsig.lanes4 (k q)) i)) := by
    have e : ((seedGenInputs parts).mapM (fun _ => $ᵗ Seed) >>= fun values =>
        X (valueKeys values)) = ((fun values (i : C.Party) => some (keysFromValues values i)) <$>
          (seedGenInputs parts).mapM (fun _ => $ᵗ Seed)) >>= X := by
      rw [bind_map_left]
      rfl
    rw [e]
    refine ((evalDist_keysFromValues parts).bind_left X).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have step3 : (($ᵗ BitVec 128 : ProbComp _) >>= fun p =>
      ($ᵗ (C.Term → BitVec 256) : ProbComp _) >>= fun s =>
        ($ᵗ (C.Pair → BitVec 256) : ProbComp _) >>= fun k =>
          X fun i => some (dealtKeys (Tsig.lanes2 p) (fun T => Tsig.lanes4 (s T))
            (fun q => Tsig.lanes4 (k q)) i)) =ᵈ dealerBranch prims b := by
    unfold dealerBranch
    rw [dealerDkg_eq_dealtTrees]
    erw [run'_localAnswer_liftComp_bind]
    refine EvalDistEq.bind_right _ fun p => ?_
    erw [run'_localAnswer_liftComp_bind]
    refine EvalDistEq.bind_right _ fun s => ?_
    erw [run'_localAnswer_liftComp_bind]
    refine EvalDistEq.bind_right _ fun k => ?_
    simp only [X, ← href]
    exact evalDist_referenceTrees_dealt prims b _ _ _
  exact step1.trans (step2.trans step3)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `RealBranchDealt` holds for the primitives of the typed model. -/
theorem realBranchDealt_typed (Th : HashInput → HashOutput) (aes : Aes) :
    RealBranchDealt (Primitives.typed (C := C) Th aes) :=
  realBranchDealt_of_lanesCell _ fun _ _ => Sum.inl_ne_inr

end RealBranch

/-- `SeedGenHop` holds. -/
theorem seedGenHop {C : Committee} {E : Type} : SeedGenHop (C := C) (E := E) :=
  seedGenHop_of_realBranchDealt fun Th aes => realBranchDealt_typed Th aes

end ThresholdLeanXmssSecurity.DkgCompletenessProof
