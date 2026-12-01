module

public import ThresholdLeanXmssDkg.Proofs.Completeness.TopRunsHop
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Outputs

/-!
# The runs of bottom tree `b`

Both games run the honest seed generation and the clear top tree first.
Then the first run of bottom tree `b` couples with the dealer bottom tree by `firstRun_coupling`.
When the randomizer search fails, it fails in each later run too (`RealTreeAbortOrCorrect`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section BottomRuns

attribute [local instance] Classical.propDecidable
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The clear ceremony of a tree with `H` fixed to `h`. -/
def clearAt (h : (t : ι) → hs.Range t) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (held : HeldTop) (tree : Tree) : Option TreeOutput :=
  (referenceTree (fixedSigningHash prims h) (Tsig.F (fixedSigningHash prims h) seeds) publicParam
    held tree).run

/-- An honest run of a tree with `H` fixed to a function that is the table on its cells gives each
operator an abort or the output of the clear ceremony under that function. -/
def RealTreeAbortOrCorrect : Prop :=
  0 < settings.batchSize → ∀ (held : HeldTop) (tree : Tree) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) (h : (t : ι) → hs.Range t), Good prims h →
    ∀ o ∈ support (simulateQ (fixedLocal prims h)
        (realTree prims K circuits settings held tree publicParam seeds pairKeys)),
      ∀ i, o i = none ∨ o i = clearAt prims h publicParam seeds held tree

/-! ## The dealer of a tree on the local oracles -/

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- Each outcome of the dealer of a tree gives every operator one output, the clear ceremony
under each function of the table that agrees with the end cache. -/
theorem idealTree_support (Th : HashInput → HashOutput) (hL : MpcLanes prims Th)
    (hc : CircuitsCompute C circuits Th) (hsize : 0 < settings.batchSize)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree)
    (s : hs.QueryCache) (hn : NoMpc prims s) (p)
    (hp : p ∈ support ((simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds held tree)).run s)) :
    NoMpc prims p.2 ∧ ∃ o₀, p.1 = (fun _ => o₀) ∧
      ∀ h, Good prims h → Agrees h p.2 → o₀ = clearAt prims h publicParam seeds held tree := by
  have hI : simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds held tree) =
      (fun o (_ : C.Party) => o) <$> simulateQ prims.localAnswer
        (referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam held
          tree) := by
    rw [← localAnswer_dealer Th hL hc settings hsize, ← simulateQ_map]
    unfold idealTree
    rw [Functor.map_map]
  rw [hI, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  obtain ⟨-, hn', hsupp⟩ := localRun_support _ s q hq
  rw [← hpq]
  refine ⟨hn' hn, q.1, rfl, fun h hg ha => ?_⟩
  have hv := hsupp h hg ha
  rwa [simulateQ_fixedLocal_referenceTree, support_pure, Set.mem_singleton_iff] at hv

/-! ## A failed search fails again -/

omit [Fintype E] [DecidableEq E] in
/-- When the tree under each function that agrees with the cache has no bottom tree, an honest run
from that cache gives no bottom tree. -/
theorem realTree_bottom_none (hcorrect : RealTreeAbortOrCorrect prims K circuits settings)
    (hsize : 0 < settings.batchSize) (b : Fin (2 ^ LAYER_HEIGHT)) (held : HeldTop)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (s : hs.QueryCache) (hn : NoMpc prims s)
    (hfail : ∀ h, Good prims h → Agrees h s →
      bottomOf (clearAt prims h publicParam seeds held (.bottom b)) = none)
    (z : (C.Party → Option TreeOutput) × hs.QueryCache)
    (hz : z ∈ support ((simulateQ prims.localAnswer
      (realTree prims K circuits settings held (.bottom b) publicParam seeds pairKeys)).run s)) :
    ∀ i, bottomOf (z.1 i) = none := by
  obtain ⟨hle, hn', hsupp⟩ := localRun_support _ s z hz
  have hnz := hn' hn
  have hmem := hsupp _ (good_hashOf prims z.2) (agrees_hashOf prims hnz)
  intro i
  rcases hcorrect hsize held (.bottom b) publicParam seeds pairKeys _ (good_hashOf prims z.2) z.1
    hmem i with h | h
  · rw [h]; rfl
  · rw [h]
    exact hfail _ (good_hashOf prims z.2) ((agrees_hashOf prims hnz).mono hle)

omit [Fintype E] [DecidableEq E] in
/-- After a failed search at each function that agrees with the cache, the runs of bottom tree `b`
change no operator. -/
theorem localRuns_failed (hcorrect : RealTreeAbortOrCorrect prims K circuits settings)
    (hsize : 0 < settings.batchSize) (b : Fin (2 ^ LAYER_HEIGHT)) (held : HeldTop)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) :
    ∀ (count : ℕ) (st : HonestState (RoSpec hs C) C E) (s : hs.QueryCache),
      (∀ i, (st.operators i).keys = some (dealtKeys publicParam seeds pairKeys i)) →
      (∀ i, (st.operators i).top = some held) → (∀ i, (st.operators i).bottom b = none) →
      NoMpc prims s →
      (∀ h, Good prims h → Agrees h s →
        bottomOf (clearAt prims h publicParam seeds held (.bottom b)) = none) →
      ∀ z ∈ support ((simulateQ prims.localAnswer
        (localRuns prims.hash K circuits settings runLimit (.bottom b) count st)).run s),
        z.1.operators = st.operators ∧ z.1.topOutput = st.topOutput
  | 0, st, s, _, _, _, _, _, z, hz => by
    simp only [localRuns, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨rfl, rfl⟩
  | count + 1, st, s, hkeys, htop, hbot, hn, hfail, z, hz => by
    simp only [localRuns] at hz
    split_ifs at hz
    · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨v, hv, hz⟩ := hz
      rw [localTreeRun_bottom prims K circuits settings _ b held publicParam seeds pairKeys hkeys
        htop] at hy
      have hnone := realTree_bottom_none prims K circuits settings hcorrect hsize b held publicParam
        seeds pairKeys s hn hfail y hy
      have hc : ∀ i, bottomOf (committed v.1 y.1 i) = none := by
        intro i
        unfold committed
        split_ifs
        exacts [hnone i, rfl]
      have hops : (afterRun noCoalition st st.adversary y.1 false v.1 (.bottom b)).operators =
          st.operators := by
        funext i
        have hci := hc i
        have hu : Function.update (st.operators i).bottom b none = (st.operators i).bottom := by
          rw [← hbot i, Function.update_eq_self]
        simp only [afterRun]
        rcases hcomm : committed v.1 y.1 i with _ | (_ | tree)
        · simp [OperatorState.keep, hbot i, hu]
        · simp [OperatorState.keep, hbot i, hu]
        · rw [hcomm] at hci
          exact absurd hci (by simp [bottomOf])
      have htopo : (afterRun noCoalition st st.adversary y.1 false v.1 (.bottom b)).topOutput =
          st.topOutput := by
        funext i
        simp [afterRun, recordTop]
      obtain ⟨hle, hn', -⟩ := localRun_support _ s y hy
      obtain ⟨hle', hn'', -⟩ := localRun_support _ y.2 v hv
      have := localRuns_failed hcorrect hsize b held publicParam seeds pairKeys count _ v.2
        (by rw [hops]; exact hkeys) (by rw [hops]; exact htop) (by rw [hops]; exact hbot)
        (hn'' (hn' hn)) (fun h hg ha => hfail h hg (ha.mono (hle.trans hle'))) z hz
      rw [this.1, this.2, hops, htopo]
      exact ⟨rfl, rfl⟩
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨rfl, rfl⟩

/-! ## The clear top tree keeps the start cache -/

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- A computation on the tree cells keeps each setup cell of the cache. -/
theorem treeImpl_frame {α : Type} (oa : OracleComp (TreeSpec prims) α) :
    ∀ (s : hs.QueryCache) z, z ∈ support ((simulateQ prims.localAnswer
      (simulateQ (treeImpl prims) oa)).run s) →
        ∀ q, z.2 (prims.setupCell q) = s (prims.setupCell q) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz q
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    intro s z hz q
    have e : simulateQ prims.localAnswer (treeImpl prims t) = prims.hashAnswer t.1 :=
      (simulateQ_query _ _).trans (id_map _)
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, e, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [ih y.1 y.2 z hz q]
    have hne : prims.setupCell q ≠ t.1 := fun e => t.2 q e.symm
    by_cases hfix : IsFixed prims t.1
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hfix
      rw [hashAnswer_of_isFixed prims hu] at hy
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
    · rw [hashAnswer_of_not_isFixed prims hfix] at hy
      exact (randomOracle_support t.1 s y hy).2.2 _ hne

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- On dealt keys, the clear top tree gives a top tree and keeps `StartInvariant`. -/
theorem dealtTopLocal_support (hlanes : ∀ x q, prims.lanesCell x ≠ prims.setupCell q)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (s : hs.QueryCache) (hst : StartInvariant prims s)
    (p : Option (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) × hs.QueryCache)
    (hp : p ∈ support ((simulateQ prims.localAnswer (dealtTopLocal prims.hash
      (fun i => some (dealtKeys publicParam seeds pairKeys i)))).run s)) :
    StartInvariant prims p.2 ∧ ∃ t leaves, p.1 = some (t, leaves) := by
  have hD : dealtTopLocal prims.hash (fun i => some (dealtKeys publicParam seeds pairKeys i)) =
      topPair <$> simulateQ (treeImpl prims) (referenceTree (treeHash prims hlanes)
        (Tsig.F (treeHash prims hlanes) seeds) publicParam emptyHeld .top) := by
    rw [referenceTree_map_monad (fun {β} oa => simulateQ (treeImpl prims) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_treeHash,
      dealtKeys_eq_keys publicParam seeds pairKeys
        (Tsig.topTree (fixedSigningHash prims (fun t => Classical.arbitrary _)) publicParam
          seeds).run]
    simp only [dealtTopLocal, Option.isSome_some, implies_true, ↓reduceIte, gameSeeds_dealer,
      gameParam_dealer]
  rw [hD, simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  rw [← hpq]
  obtain ⟨-, hn', hsupp⟩ := localRun_support _ s q hq
  refine ⟨⟨hn' hst.1, cacheOK_of_frame hst.2 fun c hc => ?_⟩, ?_⟩
  · rcases hc with ⟨k, idx, rfl⟩ | ⟨tag, ρ, v, rfl⟩ <;> exact treeImpl_frame prims _ s q hq _
  · have hv := hsupp (hashOf prims q.2) (good_hashOf prims q.2) (agrees_hashOf prims (hn' hst.1))
    rw [referenceTree_map_monad (fun {β} oa => simulateQ (treeImpl prims) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_treeHash,
      simulateQ_fixedLocal_referenceTree, referenceTree_top, support_pure,
      Set.mem_singleton_iff] at hv
    exact ⟨_, _, by dsimp only; rw [hv]; rfl⟩

/-! ## The runs of bottom tree `b` from a start cache -/

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- An output with no bottom tree leaves the bottom trees of an operator as they are. -/
theorem keep_bottom_none (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (hb : operator.bottom b = none) (o : Option TreeOutput) (ho : bottomOf o = none) :
    operator.keep o (.bottom b) = operator := by
  have hu : Function.update operator.bottom b none = operator.bottom := by
    rw [← hb, Function.update_eq_self]
  rcases o with _ | (_ | tree)
  · simp [OperatorState.keep, hb, hu]
  · simp [OperatorState.keep, hb, hu]
  · exact absurd ho (by simp [bottomOf])

omit [DecidableEq E] in
/-- For dealt keys, the clear top tree and a start cache, the runs of bottom tree `b` are at
distance `treeAbortError (.bottom b)` from the clear bottom tree `b`. -/
theorem bottomRuns_from (Th : HashInput → HashOutput) (hL : MpcLanes prims Th)
    (hc : CircuitsCompute C circuits Th) (hjoint : JointTreeBound prims K circuits settings)
    (hcorrect : RealTreeAbortOrCorrect prims K circuits settings)
    (hsize : 0 < settings.batchSize) (hlimit : 0 < runLimit) (b : Fin (2 ^ LAYER_HEIGHT))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (t : Tsig.TopTree) (leaves : Vector Digest (2 ^ LAYER_HEIGHT))
    (s : hs.QueryCache) (hst : StartInvariant prims s) (count : ℕ) (hcount : 0 < count) :
    letI : MeasurableSpace (SetupOutputs C) := ⊤
    measureTVDist
      ((simulateQ prims.localAnswer
        (localRuns prims.hash K circuits settings runLimit (.bottom b) count
            (withTop () (fun i => some (dealtKeys publicParam seeds pairKeys i))
              (some (t, leaves))) >>= fun st => pure (setupOutputsOf b st))).run' s)
      ((simulateQ prims.localAnswer
        (dealtBottomLocal prims.hash (fun i => some (dealtKeys publicParam seeds pairKeys i)) b
            (some (t, leaves)) >>= fun bottom =>
          pure fun i => (some (dealtKeys publicParam seeds pairKeys i), some (t, leaves),
            bottom))).run' s) ≤
      treeAbortError (E := E) circuits settings (.bottom b) := by
  let : MeasurableSpace (SetupOutputs C) := ⊤
  obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
  have i0 : C.Party := ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩
  set keys : C.Party → Option (Tsig.Keys C) :=
    fun i => some (dealtKeys publicParam seeds pairKeys i) with hkeys
  set held : HeldTop := ⟨leaves, t.root⟩ with hheld
  set st1 : HonestState (RoSpec hs C) C E := withTop () keys (some (t, leaves)) with hst1
  have hmay : mayRun runLimit noCoalition st1 (.bottom b) :=
    ⟨rfl, hlimit, i0, by simp [noCoalition], rfl⟩
  have hreal : localTreeRun prims.hash K circuits settings st1.operators (.bottom b) =
      realTree prims K circuits settings held (.bottom b) publicParam seeds pairKeys :=
    localTreeRun_bottom prims K circuits settings _ b held publicParam seeds pairKeys
      (fun _ => rfl) (fun _ => rfl)
  set f : (C.Party → Option TreeOutput) → OracleComp (LocalSpec hs C) (SetupOutputs C) := fun z =>
    localVote (E := E) (fun i => (z i).bind (treeVote prims.hash (.bottom b))) >>= fun ok =>
      localRuns prims.hash K circuits settings runLimit (.bottom b) n
          (afterRun noCoalition st1 st1.adversary z false ok (.bottom b)) >>= fun st =>
        pure (setupOutputsOf b st) with hf
  have hleft : (localRuns prims.hash K circuits settings runLimit (.bottom b) (n + 1) st1 >>=
      fun st => pure (setupOutputsOf b st)) =
      realTree prims K circuits settings held (.bottom b) publicParam seeds pairKeys >>= f := by
    simp only [localRuns, hmay, ↓reduceIte, hreal, bind_assoc, hf]
  have hcouple := firstRun_coupling prims K circuits settings held (.bottom b) publicParam seeds
    pairKeys s _ (hjoint held (.bottom b) publicParam seeds pairKeys hsize s hst.1 hst.2) f
  set g : Option Tsig.BottomTree → OracleComp (LocalSpec hs C) (SetupOutputs C) := fun bottom =>
    pure fun i => (keys i, some (t, leaves), bottom) with hg
  have hsupp : (simulateQ prims.localAnswer
      (idealTree prims circuits settings publicParam seeds held (.bottom b) >>= f)).run' s =ᵈ
      (simulateQ prims.localAnswer (idealTree prims circuits settings publicParam seeds held
        (.bottom b) >>= fun a => g (bottomOf (a i0)))).run' s := by
    refine evalDist_run'_bind_congr prims _ _ _ s fun p hp => ?_
    obtain ⟨hn, o₀, heq, ho⟩ := idealTree_support prims circuits settings Th hL hc hsize
      publicParam seeds held (.bottom b) s hst.1 p hp
    rw [heq]
    have hfailed : bottomOf o₀ = none → ∀ ok,
        (simulateQ prims.localAnswer (localRuns prims.hash K circuits settings runLimit
          (.bottom b) n (afterRun noCoalition st1 st1.adversary (fun _ => o₀) false ok (.bottom b))
            >>= fun st => pure (setupOutputsOf b st))).run' p.2 =ᵈ
          (simulateQ prims.localAnswer (g (bottomOf o₀))).run' p.2 := by
      intro hob ok
      have hob' : ∀ i, bottomOf (committed ok (fun _ : C.Party => o₀) i) = none := by
        intro i
        cases ok
        exacts [rfl, hob]
      have hfail : ∀ h, Good prims h → Agrees h p.2 →
          bottomOf (clearAt prims h publicParam seeds held (.bottom b)) = none :=
        fun h hgood ha => by rw [← ho h hgood ha]; exact hob
      set st' := afterRun noCoalition st1 st1.adversary (fun _ => o₀) false ok (.bottom b) with hst'
      have hops : st'.operators = st1.operators := by
        funext i
        exact keep_bottom_none (st1.operators i) b rfl _ (hob' i)
      have htopo : st'.topOutput = st1.topOutput := by
        funext i
        simp [hst', afterRun, recordTop]
      have hout : ∀ z ∈ support ((simulateQ prims.localAnswer
          (localRuns prims.hash K circuits settings runLimit (.bottom b) n st' >>= fun st =>
            pure (setupOutputsOf b st))).run' p.2),
          z = fun i => (keys i, some (t, leaves), none) := by
        intro z hz
        simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind,
          StateT.run_pure, map_bind, map_pure, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        have hrun := localRuns_failed prims K circuits settings runLimit hcorrect hsize b held
          publicParam seeds pairKeys n st' p.2 (fun i => by rw [hops]; rfl)
          (fun i => by rw [hops]; rfl) (fun i => by rw [hops]; rfl) hn hfail w hw
        funext i
        simp only [setupOutputsOf, hrun.1, hrun.2, hops, htopo]
        simp [hst1, withTop, seedState, committed, hkeys]
      refine (evalDist_eq_pure_of_support _ _ hout).trans ?_
      simp only [hob, hg, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact .rfl
    rcases o₀ with _ | (⟨t', l'⟩ | tree)
    · have hvote := run'_localVote_const (E := E) prims none
        (fun ok => localRuns prims.hash K circuits settings runLimit (.bottom b) n
          (afterRun noCoalition st1 st1.adversary (fun _ => none) false ok (.bottom b)) >>=
            fun st => pure (setupOutputsOf b st)) p.2
      simp only [Option.map_none] at hvote
      exact hvote.trans (hfailed rfl _)
    · have hvote := run'_localVote_const (E := E) prims none
        (fun ok => localRuns prims.hash K circuits settings runLimit (.bottom b) n
          (afterRun noCoalition st1 st1.adversary (fun _ => some (.top t' l')) false ok (.bottom b))
            >>= fun st => pure (setupOutputsOf b st)) p.2
      simp only [Option.map_none] at hvote
      exact hvote.trans (hfailed rfl _)
    · have hx : (fun i => ((fun _ : C.Party => some (TreeOutput.bottom tree)) i).bind
          (treeVote prims.hash (.bottom b))) = fun _ =>
            (some (roSetup prims (.voteBottom b tree))).map
              fun oa => liftComp oa (LocalSpec hs C) := by
        funext i
        simp only [Option.bind_some, treeVote, Option.map_some]
        exact congrArg some (liftStreams_setupCall prims (.voteBottom b tree) rfl)
      have hvote := run'_localVote_const (E := E) prims (some (roSetup prims (.voteBottom b tree)))
        (fun ok => localRuns prims.hash K circuits settings runLimit (.bottom b) n
          (afterRun noCoalition st1 st1.adversary (fun _ => some (.bottom tree)) false ok
            (.bottom b)) >>= fun st => pure (setupOutputsOf b st)) p.2
      have hnot : ¬ mayRun runLimit noCoalition
          (afterRun noCoalition st1 st1.adversary (fun _ => some (.bottom tree)) false true
            (.bottom b)) (.bottom b) := by
        simp [mayRun, afterRun, committed, OperatorState.keep]
      have hfg : (localRuns prims.hash K circuits settings runLimit (.bottom b) n
          (afterRun noCoalition st1 st1.adversary (fun _ => some (.bottom tree)) false true
            (.bottom b)) >>= fun st => pure (setupOutputsOf b st)) = g (some tree) := by
        simp only [hg]
        rw [localRuns_of_not_mayRun prims.hash K circuits settings runLimit (.bottom b) _ hnot,
          pure_bind]
        congr 1
        funext i
        simp [setupOutputsOf, afterRun, committed, OperatorState.keep, recordTop, hst1, withTop,
          seedState, hkeys]
      simp only [Option.isSome_some, hfg] at hvote
      simp only [hf, hx]
      exact hvote
  have hD : (dealtBottomLocal prims.hash keys b (some (t, leaves)) >>= g) =
      referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam held (.bottom b)
        >>= fun o => g (bottomOf o) := by
    rw [hkeys, dealtKeys_eq_keys publicParam seeds pairKeys t]
    simp only [dealtBottomLocal, gameSeeds_dealer, gameParam_dealer, bind_map_left]
    rfl
  have hright := dealer_continuation Th hL hc settings hsize publicParam seeds held (.bottom b) i0
    (fun o => g (bottomOf o)) s
  rw [← hD] at hright
  rw [hleft]
  unfold measureTVDist
  rw [← hright, ← hsupp.evalDist_eq]
  exact hcouple

omit [DecidableEq E] in
/-- `BottomRunsHop` from the bound of the joint tree run and `RealTreeAbortOrCorrect`.
Both games share the seed generation and the clear top tree, and `bottomRuns_from` bounds the rest
for each outcome. -/
theorem bottomRunsHop_of
    (hjoint : ∀ (Th : HashInput → HashOutput) (aes : Aes),
      JointTreeBound (Primitives.typed (C := C) Th aes) K circuits settings)
    (hcorrect : ∀ (Th : HashInput → HashOutput) (aes : Aes), CircuitsCompute C circuits Th →
      RealTreeAbortOrCorrect (Primitives.typed (C := C) Th aes) K circuits settings) :
    BottomRunsHop K circuits settings runLimit := by
  intro hsize hruns Th aes hc b
  let prims := Primitives.typed (C := C) Th aes
  let : MeasurableSpace (SetupOutputs C) := ⊤
  have hnonneg : 0 ≤ treeAbortError (E := E) circuits settings (.bottom b) := by
    unfold treeAbortError coinFailure coinKeyCollision; positivity
  rw [topDealtDkg_eq, referenceDkg_eq, fst_runWorld_free, fst_runWorld_free]
  unfold topDealtLocal referenceTrees
  refine tvDist_bind_le_of_support prims _ _ _ ∅ hnonneg fun p hp => ?_
  obtain ⟨h, parts, hkeys⟩ := seedGen_dealt prims p hp
  have hst : StartInvariant prims p.2 := seedGenEnd prims p hp
  set publicParam := halfOf 0 (seedOf prims h (parameterInput parts))
  have hd : (fun i => some (honestKeys prims h parts i)) = fun i => some (dealtKeys publicParam
      (fun T => seedOf prims h (termInput .seedGen parts T))
      (fun q => seedOf prims h (pairInput .seedGen parts q)) i) := rfl
  rw [hkeys, hd]
  refine tvDist_bind_le_of_support prims _ _ _ p.2 hnonneg fun q hq => ?_
  obtain ⟨hst', t, leaves, ht⟩ := dealtTopLocal_support prims (fun _ _ => Sum.inl_ne_inr)
    publicParam _ _ p.2 hst q hq
  rw [ht]
  exact bottomRuns_from prims K circuits settings runLimit Th (mpcLanes_typed Th aes) hc
    (hjoint Th aes) (hcorrect Th aes hc) hsize hruns b publicParam _ _ t leaves q.2 hst' runLimit
    hruns

/-! ## An honest run of a tree aborts or gives the clear output -/

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- Under a good `h` that agrees with the cache, an answer of `H` is one of the random oracle. -/
theorem hashAnswer_mem (h : (t : ι) → hs.Range t) (hg : Good prims h) (q : ι) (s : hs.QueryCache)
    (ha : Agrees h s) :
    ∃ s', (h q, s') ∈ support ((prims.hashAnswer q).run s) ∧ s ≤ s' ∧ Agrees h s' := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    refine ⟨s, ?_, le_rfl, ha⟩
    rw [hashAnswer_of_isFixed prims hu, hg q u hu]
    simp
  · rw [hashAnswer_of_not_isFixed prims hq]
    rcases hs : s q with _ | v
    · refine ⟨s.cacheQuery q (h q), ?_, QueryCache.le_cacheQuery _ hs, fun q' v' hq' => ?_⟩
      · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hs]
        erw [support_map, Set.mem_image]
        exact ⟨h q, by simp, rfl⟩
      · by_cases e : q' = q
        · subst e
          simp at hq'
          exact hq'
        · rw [QueryCache.cacheQuery_of_ne _ _ e] at hq'
          exact ha q' v' hq'
    · refine ⟨s, ?_, le_rfl, ha⟩
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hs, ha q v hs]
      simp

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- Under a good `h` that agrees with the cache, each local answer is one of `localAnswer`. -/
theorem localAnswer_mem (h : (t : ι) → hs.Range t) (hg : Good prims h)
    (t : (LocalSpec hs C).Domain) (s : hs.QueryCache) (ha : Agrees h s)
    (u : (LocalSpec hs C).Range t) (hu : u ∈ support (fixedLocal prims h t)) :
    ∃ s', (u, s') ∈ support ((prims.localAnswer t).run s) ∧ s ≤ s' ∧ Agrees h s' := by
  rcases t with n | q | x
  · refine ⟨s, ?_, le_rfl, ha⟩
    change (u, s) ∈ support ((unifFwdImpl hs n).run s)
    simp [unifFwdImpl]
  · change u ∈ support (pure (h q) : ProbComp _) at hu
    have hu' : u = h q := by simpa using hu
    subst hu'
    exact hashAnswer_mem prims h hg q s ha
  · change u ∈ support (pure (prims.aes.eval (prims.decode x.1.2 (h (prims.streamCell x.1.2)))
      x.2) : ProbComp _) at hu
    have hu' : u = prims.aes.eval (prims.decode x.1.2 (h (prims.streamCell x.1.2))) x.2 := by
      simpa using hu
    subst hu'
    obtain ⟨s', hs', hle, ha'⟩ := hashAnswer_mem prims h hg (prims.streamCell x.1.2) s ha
    refine ⟨s', ?_, hle, ha'⟩
    change _ ∈ support ((prims.prgAnswer x).run s)
    unfold Primitives.prgAnswer
    rw [StateT.run_bind]
    simp only [support_bind, Set.mem_iUnion]
    exact ⟨_, hs', by simp⟩

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- With `H` fixed to a good `h`, every run is a run of the random oracle.
This holds from each cache that agrees with `h`, and the end cache also agrees with `h`. -/
theorem fixedLocal_support_run (h : (t : ι) → hs.Range t) (hg : Good prims h) {α : Type}
    (oa : OracleComp (LocalSpec hs C) α) :
    ∀ s, Agrees h s → ∀ a ∈ support (simulateQ (fixedLocal prims h) oa),
      ∃ s', (a, s') ∈ support ((simulateQ prims.localAnswer oa).run s) ∧ s ≤ s' ∧
        Agrees h s' := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s ha a hx
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨s, by simp, le_rfl, ha⟩
  | query_bind t k ih =>
    intro s ha a hx
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, support_bind, Set.mem_iUnion] at hx
    obtain ⟨u, hu, hx⟩ := hx
    obtain ⟨s₁, h₁, hle₁, ha₁⟩ := localAnswer_mem prims h hg t s ha u hu
    obtain ⟨s₂, h₂, hle₂, ha₂⟩ := ih u s₁ ha₁ a hx
    refine ⟨s₂, ?_, hle₁.trans hle₂, ha₂⟩
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion]
    exact ⟨(u, s₁), h₁, h₂⟩

/-- An honest run of a tree from a cache with no cell of the table and no coin entry gives, with
probability one, each operator the clear output or no operator an output. -/
def RealTreeAbortBound : Prop :=
  0 < settings.batchSize → ∀ (held : HeldTop) (tree : Tree) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) (o₀ : Option TreeOutput) (s : hs.QueryCache),
    NoMpc prims s → CacheOK prims ∅ 0 s →
    (∀ h s', Good prims h → s ≤ s' → Agrees h s' →
      o₀ = clearAt prims h publicParam seeds held tree) →
    Pr{let z ← (simulateQ prims.localAnswer
      (realTree prims K circuits settings held tree publicParam seeds pairKeys)).run' s}[
        z ≠ (fun _ => o₀) ∧ z ≠ fun _ => none] ≤ 0

omit [Fintype E] [DecidableEq E] in
/-- `RealTreeAbortOrCorrect` from `RealTreeAbortBound`.
The clear ceremony along `h` from the empty cache gives a start cache that fixes its output. -/
theorem realTreeAbortOrCorrect_of_bound (hlanes : ∀ x q, prims.lanesCell x ≠ prims.setupCell q)
    (hbound : RealTreeAbortBound prims K circuits settings) :
    RealTreeAbortOrCorrect prims K circuits settings := by
  intro hsize held tree publicParam seeds pairKeys h hg o ho i
  set R := referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam held tree
    with hR
  have hRt : R = simulateQ (treeImpl prims) (referenceTree (treeHash prims hlanes)
      (Tsig.F (treeHash prims hlanes) seeds) publicParam held tree) := by
    rw [hR, referenceTree_map_monad (fun {β} oa => simulateQ (treeImpl prims) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_treeHash]
  have ha : clearAt prims h publicParam seeds held tree ∈
      support (simulateQ (fixedLocal prims h) R) := by
    rw [hR, simulateQ_fixedLocal_referenceTree]
    simp [clearAt]
  obtain ⟨s₀, hs₀, -, ha₀⟩ := fixedLocal_support_run prims h hg R ∅ (fun _ _ hq => by cases hq) _ ha
  obtain ⟨-, hn₀', hsupp₀⟩ := localRun_support R ∅ _ hs₀
  have hn₀ := hn₀' (noMpc_empty prims)
  have hc₀ : CacheOK prims ∅ 0 s₀ := by
    refine cacheOK_of_frame (s := ∅) (fun _ hq => (hq rfl).elim) fun c hc => ?_
    rw [hRt] at hs₀
    rcases hc with ⟨k, idx, rfl⟩ | ⟨tag, ρ, v, rfl⟩ <;> exact treeImpl_frame prims _ ∅ _ hs₀ _
  have ho₀ : ∀ h' s', Good prims h' → s₀ ≤ s' → Agrees h' s' →
      clearAt prims h publicParam seeds held tree = clearAt prims h' publicParam seeds held tree :=
    fun h' s' hg' hle ha' => by
      have hv := hsupp₀ h' hg' (ha'.mono hle)
      rwa [hR, simulateQ_fixedLocal_referenceTree, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨s₁, hs₁, -, -⟩ := fixedLocal_support_run prims h hg _ s₀ ha₀ o ho
  have hzero := hbound hsize held tree publicParam seeds pairKeys _ s₀ hn₀ hc₀ ho₀
  have hnot : ¬ (o ≠ (fun _ => clearAt prims h publicParam seeds held tree) ∧
      o ≠ fun _ => none) := by
    intro hev
    refine (lt_of_lt_of_le ((OracleComp.prEvent_pos_iff _ _).2 ⟨o, ?_, hev⟩) hzero).false
    rw [StateT.run'_eq, support_map]
    exact ⟨(o, s₁), hs₁, rfl⟩
  by_cases e : o = fun _ => none
  · exact Or.inl (congrFun e i)
  · have : o = fun _ => clearAt prims h publicParam seeds held tree := by
      by_contra e'
      exact hnot ⟨e', e⟩
    exact Or.inr (by rw [this])

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- When the circuits compute `Th`, the clear ceremony under a good `h` evaluates each job by its
circuit on the PRF values under `h`. -/
theorem clearAt_eq_eval (Th : HashInput → HashOutput) (aes : Aes)
    (hc : CircuitsCompute C circuits Th) (h : (t : HashInput ⊕ SetupQuery C) → (DkgSpec C).Range t)
    (hg : Good (Primitives.typed (C := C) Th aes) h) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree) :
    clearAt (Primitives.typed (C := C) Th aes) h publicParam seeds held tree =
      ceremonyOutput (fixedSigningHash (Primitives.typed (C := C) Th aes) h) publicParam
        (fun jobs => some (jobs.map fun job => (circuits publicParam job.kind).eval
          ((job.points.map fun x => (Tsig.F (fixedSigningHash (Primitives.typed (C := C) Th aes) h)
            seeds x).run).flatMap bitsOfDigest))) held tree := by
  let H := fixedSigningHash (Primitives.typed (C := C) Th aes) h
  have hH : ∀ x, MpcInput (lanesBytes x) → H.lanes x = (fixedHash C Th).lanes x := by
    intro x hx
    have hfix : (Primitives.typed (C := C) Th aes).fixed (.inl (lanesBytes x)) =
        some (Th (lanesBytes x)) := by
      show typedCache Th (.inl (lanesBytes x)) = _
      simp [typedCache, QueryCache.ofFn_apply, hx]
    show (pure (ofOutputLanes (h (.inl (lanesBytes x)))) : Id _) =
      pure (ofOutputLanes (Th (lanesBytes x)))
    rw [hg _ _ hfix]
  unfold clearAt referenceTree
  refine ceremonyOutput_congr _ _ _ _ (fun jobs hjobs => ?_) held tree
  rw [mapM_congr_mem _ (fun job => (pure ((circuits publicParam job.kind).eval
      ((job.points.map fun x => (Tsig.F H seeds x).run).flatMap bitsOfDigest)) : Id _)) jobs
    fun job hjob => ?_, List.mapM_pure]
  · rfl
  rw [referenceJob_eq_jobCore, ThresholdLeanXmssSecurity.DkgCorrectnessProof.id_mapM_run', eval_eq_jobCore hc _ _ _ (by
    rw [List.length_map]; exact hjobs job hjob)]
  show (jobCore H publicParam job.kind _ : Id _) = _
  rw [jobCore_congr_mpc H (fixedHash C Th) hH]
  rfl

end BottomRuns

end ThresholdLeanXmssSecurity.DkgCompletenessProof
