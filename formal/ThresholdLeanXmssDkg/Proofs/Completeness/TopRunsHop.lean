module

public import ThresholdLeanXmssDkg.Proofs.Completeness.DealerRun
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGen

/-!
# The hop of the top runs

A run of a tree on dealt keys is `realTree`, and the honest network of the hybrid model with no
functionality is the honest network (`hybridHonestRounds_real`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section Bridge

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The honest network of the hybrid model with no functionality is the honest network. -/
theorem hybridHonestRounds_real {α : Type} (reply : PEmpty → PEmpty) :
    ∀ (fuel : ℕ) (steps : C.Party → Step hs C E RealSpec α),
      hybridHonestRounds noFunctionality reply fuel steps = honestRounds fuel steps
  | 0, _ => rfl
  | fuel + 1, steps => by
    have hstep : hybridHonestStep noFunctionality reply steps = honestStep steps := by
      unfold hybridHonestStep honestStep
      split_ifs with h
      · exact absurd h (by simp [Step.callInput_real])
      · congr 1
        funext j
        cases steps j <;> rfl
    simp only [hybridHonestRounds, honestRounds, hstep]
    split_ifs
    · rfl
    · exact bind_congr fun s => hybridHonestRounds_real reply fuel s

variable [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- A run of the top tree with dealt keys at each operator is `realTree` of the top tree. -/
theorem localTreeRun_top (operators : C.Party → OperatorState C) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (hkeys : ∀ i, (operators i).keys = some (dealtKeys publicParam seeds pairKeys i)) :
    localTreeRun prims.hash K circuits settings operators .top =
      realTree prims K circuits settings emptyHeld .top publicParam seeds pairKeys := by
  unfold localTreeRun realTree treeFuel
  refine congrArg₂ (· >>= ·) ?_ (funext fun steps => (hybridHonestRounds_real _ _ steps).symm)
  congr 1
  funext i
  simp only [treeProgram, hkeys i]

/-- A run of bottom tree `b` with dealt keys and the held top tree `held` at each operator is
`realTree` of bottom tree `b`. -/
theorem localTreeRun_bottom (operators : C.Party → OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (held : HeldTop) (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (hkeys : ∀ i, (operators i).keys = some (dealtKeys publicParam seeds pairKeys i))
    (htop : ∀ i, (operators i).top = some held) :
    localTreeRun prims.hash K circuits settings operators (.bottom b) =
      realTree prims K circuits settings held (.bottom b) publicParam seeds pairKeys := by
  unfold localTreeRun realTree treeFuel
  refine congrArg₂ (· >>= ·) ?_ (funext fun steps => (hybridHonestRounds_real _ _ steps).symm)
  congr 1
  funext i
  simp only [treeProgram, hkeys i, htop i]

end Bridge

section Coupling

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The first real run of `tree` from a cache, followed by a continuation `f` that may read the
cache, is at distance `ε` from the dealer of the tree followed by `f`, when the joint run of the
dealer and the real run differ with probability at most `ε`. -/
theorem firstRun_coupling (top : HeldTop) (tree : Tree) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) (s : hs.QueryCache) (ε : ℝ)
    (hjoint : (Pr{let p ← jointTreeRun prims K circuits settings top tree publicParam seeds
                            pairKeys s}[p.1 ≠ p.2]).toReal ≤ ε) {α : Type}
    (f : (C.Party → Option TreeOutput) → OracleComp (LocalSpec hs C) α) :
    letI : MeasurableSpace α := ⊤
    measureTVDist
        ((simulateQ prims.localAnswer (realTree prims K circuits settings top tree publicParam
          seeds pairKeys >>= f)).run' s)
        ((simulateQ prims.localAnswer (idealTree prims circuits settings publicParam seeds top
          tree >>= f)).run' s) ≤ ε := by
  let : MeasurableSpace α := ⊤
  set I := idealTree prims circuits settings publicParam seeds top tree
  set R := realTree prims K circuits settings top tree publicParam seeds pairKeys
  set J := I >>= fun a => R >>= fun z => pure (z, a)
  have hL : (simulateQ prims.localAnswer (R >>= f)).run' s =ᵈ
      ((simulateQ prims.localAnswer J).run s >>= fun q =>
        (simulateQ prims.localAnswer (f q.1.1)).run' q.2) := by
    refine (evalDist_run'_prepend prims I (R >>= f) s).symm.trans ?_
    simp only [J, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, bind_assoc,
      StateT.run_pure, pure_bind, map_bind]
    exact .rfl
  have hR : (simulateQ prims.localAnswer (I >>= f)).run' s =ᵈ
      ((simulateQ prims.localAnswer J).run s >>= fun q =>
        (simulateQ prims.localAnswer (f q.1.2)).run' q.2) := by
    have hdrop := evalDist_run'_bind_congr prims I f (fun a => R >>= fun _ => f a) s
      fun p _ => (evalDist_run'_prepend prims R (f p.1) p.2).symm
    refine hdrop.trans ?_
    simp only [J, simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, bind_assoc,
      StateT.run_pure, pure_bind, map_bind]
    exact .rfl
  have hbad := measureTVDist_bind_left_le_prEvent_of_evalDistEq
    ((simulateQ prims.localAnswer J).run s)
    (fun q => (simulateQ prims.localAnswer (f q.1.1)).run' q.2)
    (fun q => (simulateQ prims.localAnswer (f q.1.2)).run' q.2) (fun q => q.1.1 ≠ q.1.2)
    fun q hq => by rw [not_not] at hq; rw [hq]
  have hevent : Pr{let q ← (simulateQ prims.localAnswer J).run s}[q.1.1 ≠ q.1.2] =
      Pr{let p ← (simulateQ prims.localAnswer J).run' s}[p.1 ≠ p.2] := by
    rw [StateT.run'_eq, prEvent_map]
  calc measureTVDist ((simulateQ prims.localAnswer (R >>= f)).run' s)
        ((simulateQ prims.localAnswer (I >>= f)).run' s)
      = measureTVDist ((simulateQ prims.localAnswer J).run s >>= fun q =>
          (simulateQ prims.localAnswer (f q.1.1)).run' q.2)
        ((simulateQ prims.localAnswer J).run s >>= fun q =>
          (simulateQ prims.localAnswer (f q.1.2)).run' q.2) := by
        unfold measureTVDist; rw [hL.evalDist_eq, hR.evalDist_eq]
    _ ≤ _ := hbad
    _ ≤ ε := by
        rw [hevent]
        exact hjoint

end Coupling

section TopRuns

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

open Reduction.MapMonad (mapHash)

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The joint run of the dealer of a tree and of its real run differ with probability at most
`treeAbortError`, from each cache with no cell of the table and no coin entry. -/
def JointTreeBound : Prop :=
  ∀ (top : HeldTop) (tree : Tree) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed), 0 < settings.batchSize → ∀ s : hs.QueryCache, NoMpc prims s →
      CacheOK prims ∅ 0 s →
      (Pr{let p ← jointTreeRun prims K circuits settings top tree publicParam seeds pairKeys
                    s}[p.1 ≠ p.2]).toReal ≤ treeAbortError (E := E) circuits settings tree

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The clear ceremony with `H` fixed to `h` is its value with the fixed signing hash. -/
theorem simulateQ_fixedLocal_referenceTree (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed)
    (publicParam : PublicParam) (held : HeldTop) (tree : Tree) :
    simulateQ (fixedLocal prims h) (referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds)
        publicParam held tree) =
      pure (referenceTree (fixedSigningHash prims h) (Tsig.F (fixedSigningHash prims h) seeds)
        publicParam held tree).run := by
  rw [referenceTree_map_monad (fun {β} oa => simulateQ (fixedLocal prims h) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_fixedLocal,
    ← referenceTree_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind]

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- The dealer of the top tree gives every operator one top tree with its leaves. -/
theorem idealTree_top_support (Th : HashInput → HashOutput) (hL : MpcLanes prims Th)
    (hc : CircuitsCompute C circuits Th) (hsize : 0 < settings.batchSize)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (s : hs.QueryCache) (hn : NoMpc prims s)
    (p) (hp : p ∈ support ((simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds emptyHeld .top)).run s)) :
    ∃ (top : Tsig.TopTree) (leaves : Vector Digest (2 ^ LAYER_HEIGHT)),
      p.1 = fun _ => some (.top top leaves) := by
  have hI : simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds emptyHeld .top) =
      (fun o (_ : C.Party) => o) <$> simulateQ prims.localAnswer
        (referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam emptyHeld
          .top) := by
    rw [← localAnswer_dealer Th hL hc settings hsize, ← simulateQ_map]
    unfold idealTree
    rw [Functor.map_map]
  rw [hI, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  obtain ⟨-, hn', hsupp⟩ := localRun_support _ s q hq
  have hv := hsupp (hashOf prims q.2) (good_hashOf prims q.2) (agrees_hashOf prims (hn' hn))
  rw [simulateQ_fixedLocal_referenceTree, referenceTree_top, support_pure,
    Set.mem_singleton_iff] at hv
  let H := fixedSigningHash prims (hashOf prims q.2)
  refine ⟨(Tsig.topTree H publicParam seeds).run,
    (topLeaves H publicParam (Tsig.topTree H publicParam seeds).run.chainEnds).run, ?_⟩
  rw [← hpq]
  funext _
  exact hv

omit [DecidableEq E] in
/-- For dealt keys and a start cache, the runs of the top tree and then of bottom tree `b` are at
distance `treeAbortError .top` from the clear top tree and then the runs of bottom tree `b`. -/
theorem topRuns_from (Th : HashInput → HashOutput) (hL : MpcLanes prims Th)
    (hc : CircuitsCompute C circuits Th) (hjoint : JointTreeBound prims K circuits settings)
    (hsize : 0 < settings.batchSize) (hlimit : 0 < runLimit) (b : Fin (2 ^ LAYER_HEIGHT))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (s : hs.QueryCache) (hst : StartInvariant prims s) (count : ℕ) (hcount : 0 < count) :
    letI : MeasurableSpace (SetupOutputs C) := ⊤
    measureTVDist
      ((simulateQ prims.localAnswer
        (localRuns prims.hash K circuits settings runLimit .top count
            (seedState noCoalition () (fun i => some (dealtKeys publicParam seeds pairKeys i))
              true) >>= fun st =>
          localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st >>= fun st =>
            pure (setupOutputsOf b st))).run' s)
      ((simulateQ prims.localAnswer
        (dealtTopLocal prims.hash (fun i => some (dealtKeys publicParam seeds pairKeys i)) >>=
          fun top => localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit
            (withTop () (fun i => some (dealtKeys publicParam seeds pairKeys i)) top) >>=
              fun st => pure (setupOutputsOf b st))).run' s) ≤
      treeAbortError (E := E) circuits settings .top := by
  let : MeasurableSpace (SetupOutputs C) := ⊤
  obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
  have i0 : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
  set keys : C.Party → Option (Tsig.Keys C) :=
    fun i => some (dealtKeys publicParam seeds pairKeys i) with hkeys
  set st0 : HonestState (RoSpec hs C) C E := seedState noCoalition () keys true with hst0
  have hmay : mayRun runLimit noCoalition st0 .top :=
    ⟨hlimit, i0, by simp [noCoalition], rfl⟩
  have hreal : localTreeRun prims.hash K circuits settings st0.operators .top =
      realTree prims K circuits settings emptyHeld .top publicParam seeds pairKeys :=
    localTreeRun_top prims K circuits settings _ publicParam seeds pairKeys fun _ => rfl
  set f : (C.Party → Option TreeOutput) → OracleComp (LocalSpec hs C) (SetupOutputs C) := fun z =>
    localVote (E := E) (fun i => (z i).bind (treeVote prims.hash .top)) >>= fun ok =>
      localRuns prims.hash K circuits settings runLimit .top n
          (afterRun noCoalition st0 st0.adversary z false ok .top) >>= fun st =>
        localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st >>= fun st =>
          pure (setupOutputsOf b st) with hf
  have hleft : (localRuns prims.hash K circuits settings runLimit .top (n + 1) st0 >>= fun st =>
      localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st >>= fun st =>
        pure (setupOutputsOf b st)) =
      realTree prims K circuits settings emptyHeld .top publicParam seeds pairKeys >>= f := by
    simp only [localRuns, hmay, ↓reduceIte, hreal, bind_assoc, hf]
  have hcouple := firstRun_coupling prims K circuits settings emptyHeld .top publicParam seeds
    pairKeys s _ (hjoint emptyHeld .top publicParam seeds pairKeys hsize s hst.1 hst.2) f
  set g : Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) →
      OracleComp (LocalSpec hs C) (SetupOutputs C) := fun top =>
    localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit (withTop () keys top) >>=
      fun st => pure (setupOutputsOf b st) with hg
  have hsupp : (simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds emptyHeld .top >>= f)).run' s =ᵈ
      (simulateQ prims.localAnswer (idealTree prims circuits settings publicParam seeds emptyHeld
        .top >>= fun a => g (topPair (a i0)))).run' s := by
    refine evalDist_run'_bind_congr prims _ _ _ s fun p hp => ?_
    obtain ⟨t, leaves, heq⟩ := idealTree_top_support prims circuits settings Th hL hc hsize
      publicParam seeds s hst.1 p hp
    rw [heq]
    have hnot : ¬ mayRun runLimit noCoalition
        (afterRun noCoalition st0 st0.adversary (fun _ => some (.top t leaves)) false true .top)
          .top := by
      simp [mayRun, afterRun, committed, OperatorState.keep]
    have hfg : (localRuns prims.hash K circuits settings runLimit .top n
        (afterRun noCoalition st0 st0.adversary (fun _ => some (.top t leaves)) false true .top)
          >>= fun st => localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st
            >>= fun st => pure (setupOutputsOf b st)) = g (some (t, leaves)) := by
      simp only [hg]
      rw [localRuns_of_not_mayRun prims.hash K circuits settings runLimit .top _ hnot, pure_bind]
      refine localRuns_outputs_congr prims.hash K circuits settings runLimit (.bottom b) b
        runLimit _ _ ?_ ?_ rfl ?_
      · funext i
        simp [afterRun, committed, withTop, OperatorState.keep, hst0, seedState]
      · funext i
        simp [afterRun, committed, withTop, recordTop, hst0, seedState]
      · simp [afterRun, withTop, hst0, seedState]
    have hx : (fun i => ((fun _ : C.Party => some (TreeOutput.top t leaves)) i).bind
        (treeVote prims.hash .top)) = fun _ => (some (roSetup prims (.voteTop leaves t.root))).map
          fun oa => liftComp oa (LocalSpec hs C) := by
      funext i
      simp only [Option.bind_some, treeVote, Option.map_some]
      exact congrArg some (liftStreams_setupCall prims (.voteTop leaves t.root) rfl)
    have hvote := run'_localVote_const (E := E) prims
      (some (roSetup prims (.voteTop leaves t.root)))
      (fun ok => localRuns prims.hash K circuits settings runLimit .top n
        (afterRun noCoalition st0 st0.adversary (fun _ => some (.top t leaves)) false ok .top)
        >>= fun st => localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st
          >>= fun st => pure (setupOutputsOf b st)) p.2
    simp only [Option.isSome_some, hfg] at hvote
    simp only [hf, hx]
    exact hvote
  have hD : (dealtTopLocal prims.hash keys >>= g) =
      referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam emptyHeld .top
        >>= fun o => g (topPair o) := by
    rw [hkeys, dealtKeys_eq_keys publicParam seeds pairKeys
      (Tsig.topTree (fixedHash C Th) publicParam seeds).run]
    simp only [dealtTopLocal, Option.isSome_some, implies_true, ↓reduceIte, gameSeeds_dealer,
      gameParam_dealer, bind_map_left]
  have hright := dealer_continuation Th hL hc settings hsize publicParam seeds emptyHeld .top i0
    (fun o => g (topPair o)) s
  rw [← hD] at hright
  rw [hleft]
  unfold measureTVDist
  rw [← hright, ← hsupp.evalDist_eq]
  exact hcouple

omit [DecidableEq E] in
/-- `TopRunsHop` from the bound of the joint tree run.
The seed generation gives dealt keys and a start cache, and then `topRuns_from` bounds the rest of
the game for each outcome. -/
theorem topRunsHop_of_joint
    (hjoint : ∀ (Th : HashInput → HashOutput) (aes : Aes),
      JointTreeBound (Primitives.typed (C := C) Th aes) K circuits settings) :
    TopRunsHop K circuits settings runLimit := by
  intro hsize hruns Th aes hc b
  let prims := Primitives.typed (C := C) Th aes
  let : MeasurableSpace (SetupOutputs C) := ⊤
  rw [honestDkg_eq, topDealtDkg_eq, fst_runWorld_free, fst_runWorld_free]
  unfold honestLocal topDealtLocal
  refine tvDist_bind_le_of_support prims _ _ _ ∅
    (by unfold treeAbortError coinFailure coinKeyCollision; positivity) fun p hp => ?_
  obtain ⟨h, parts, hkeys⟩ := seedGen_dealt prims p hp
  have hst : StartInvariant prims p.2 := seedGenEnd prims p hp
  set publicParam := halfOf 0 (seedOf prims h (parameterInput parts))
  have hd : (fun i => some (honestKeys prims h parts i)) = fun i => some (dealtKeys publicParam
      (fun T => seedOf prims h (termInput .seedGen parts T))
      (fun q => seedOf prims h (pairInput .seedGen parts q)) i) := rfl
  rw [hkeys, hd]
  have hx : (fun i => (some (dealtKeys publicParam
      (fun T => seedOf prims h (termInput .seedGen parts T))
      (fun q => seedOf prims h (pairInput .seedGen parts q)) i)).map
        fun k => prims.hash.voteSeed k.publicParam) =
      fun _ => (some (roSetup prims (.voteSeed publicParam))).map
        fun oa => liftComp oa (LocalSpec (DkgSpec C) C) := by
    funext i
    simp only [Option.map_some]
    exact congrArg some (liftStreams_setupCall prims (.voteSeed publicParam) rfl)
  rw [hx]
  have hvote := run'_localVote_const (E := E) prims (some (roSetup prims (.voteSeed publicParam)))
    (fun ok => localRuns prims.hash K circuits settings runLimit .top runLimit
      (seedState noCoalition () (fun i => some (dealtKeys publicParam
        (fun T => seedOf prims h (termInput .seedGen parts T))
        (fun q => seedOf prims h (pairInput .seedGen parts q)) i)) ok) >>= fun st =>
        localRuns prims.hash K circuits settings runLimit (.bottom b) runLimit st >>= fun st =>
          pure (setupOutputsOf b st)) p.2
  simp only [Option.isSome_some] at hvote
  have hbound := topRuns_from prims K circuits settings runLimit Th (mpcLanes_typed Th aes) hc
    (hjoint Th aes) hsize hruns b publicParam (fun T => seedOf prims h (termInput .seedGen parts T))
    (fun q => seedOf prims h (pairInput .seedGen parts q)) p.2 hst runLimit hruns
  unfold measureTVDist at hbound ⊢
  refine le_of_eq_of_le ?_ hbound
  congr 1
  exact hvote.evalDist_eq

end TopRuns

end ThresholdLeanXmssSecurity.DkgCompletenessProof
