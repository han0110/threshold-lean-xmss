module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.First
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Stream
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Glue

/-!
# The readiness and the flag of the game with the first record

`firstRunOf_keepsState` carries an invariant of the game through `firstRunOf`. With it,
`passReadyHop` states `PassReadyHop`, because a start recorded as not ready fails the downward
closed ledger or the provenance. `passFlagFirst` states `PassFlagFirst`, because the flag of
`passFirst` comes with a first record.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open Ready (Keeps keeps_pure keeps_bind keeps_get_bind keeps_get keeps_modify keeps_lift
  keeps_simulateQ)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## An invariant of the state through the game -/

section Walk

variable {σ : Type} (I : FirstState hs C σ → Prop)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem firstTreeRunsOf_keepsState (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (I : FirstState hs C net.State → Prop) (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree)
    (hrun : Keeps (fun s (_ : StreamState hs C) => I s) (firstTreeRunOf prims D net run ready
        tree)) :
    ∀ count, Keeps (fun s (_ : StreamState hs C) => I s) (firstTreeRunsOf prims runLimit D net run
        ready tree count)
  | 0 => keeps_pure _
  | count + 1 => by
    unfold firstTreeRunsOf
    refine keeps_get_bind fun s => ?_
    split_ifs
    · exact keeps_bind hrun fun _ => firstTreeRunsOf_keepsState D net I run ready tree hrun count
    · exact keeps_pure _

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem firstTreeRequestOf_keepsState (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (I : FirstState hs C net.State → Prop) (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT))
    (hrun : Keeps (fun s (_ : StreamState hs C) => I s) (firstTreeRunOf prims D net run ready
        (.bottom b))) :
    Keeps (fun s (_ : StreamState hs C) => I s) (firstTreeRequestOf prims runLimit D net run ready
        b) := by
  unfold firstTreeRequestOf
  refine keeps_bind (firstTreeRunsOf_keepsState prims runLimit D net I run ready _ hrun 1) fun _ =>
    keeps_get_bind fun s => ?_
  split
  · exact keeps_bind (keeps_lift (fun _ _ _ h _ => h) (Ready.simulateQ_le prims D _)) fun _ =>
      keeps_pure _
  · exact keeps_pure _

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem firstSignRequest_keepsState (D : C.Coalition) (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C)
    (hclosed : ∀ s : FirstState hs C σ, I s →
      I { s with real := { s.real with
        closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } })
    (hlog : ∀ (s : FirstState hs C σ) (log : SignLog C), I s →
      I { s with real := { s.real with log := log } }) :
    Keeps (fun s (_ : StreamState hs C) => I s)
      (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro s world hs z hz
  simp only [firstSignRequest, firstLift, inStream, StateT.run_bind, StateT.run_modify,
    StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact hlog _ _ (hclosed s hs)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem firstSigningOf_keepsState (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (I : FirstState hs C A.net.State → Prop)
    (hrun : ∀ tree, Keeps (fun s (_ : StreamState hs C) => I s)
        (firstTreeRunOf prims D A.net run ready tree))
    (hclosed : ∀ (s : FirstState hs C A.net.State) (leafIndex : LeafIndex), I s →
      I { s with real := { s.real with
        closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } })
    (hlog : ∀ (s : FirstState hs C A.net.State) (log : SignLog C), I s →
      I { s with real := { s.real with log := log } })
    (hadversary : ∀ (s : FirstState hs C A.net.State) (state : A.net.State), I s →
      I { s with real := { s.real with adversary := state } }) :
    Keeps (fun s (_ : StreamState hs C) => I s) (firstSigningOf prims runLimit D A run ready) := by
  unfold firstSigningOf
  refine keeps_get_bind fun s => ?_
  split
  · exact keeps_pure _
  · refine keeps_bind (keeps_simulateQ _ (fun t => ?_) _) fun _ => keeps_pure _
    rcases t with t | request | _ | state
    · exact keeps_lift (fun _ _ _ h _ => h) (Ready.simulateQ_le prims D _)
    · rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
      · exact keeps_pure _
      · exact firstTreeRequestOf_keepsState prims runLimit D A.net I run ready b (hrun _)
      · exact firstSignRequest_keepsState prims I D i leafIndex _ (fun s hs => hclosed s _ hs)
          hlog
      · exact firstSignRequest_keepsState prims I D i leafIndex _ (fun s hs => hclosed s _ hs)
          hlog
    · change Keeps _ ((fun s : FirstState hs C A.net.State => s.real.adversary) <$> get)
      rw [map_eq_bind_pure_comp]
      exact keeps_bind keeps_get fun _ => keeps_pure _
    · exact keeps_modify _ fun s _ hs => hadversary s state hs

end Walk

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- An invariant of the state of the game holds at each final state of `firstRunOf`, when it holds
at each start after the seed generation, each run of a tree keeps it, and the writes of the
signing phase keep it. -/
theorem firstRunOf_keepsState (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
        (I : FirstState hs C A.net.State → Prop)
    (hstart : ∀ (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool)
        (world : StreamState hs C),
      I ⟨seedState D state keys ok, if (seedState D state keys ok).flag then some
          (.seeds, world) else none⟩)
    (hrun : ∀ tree, Keeps (fun s (_ : StreamState hs C) => I s)
        (firstTreeRunOf prims D A.net run ready tree))
    (hclosed : ∀ (s : FirstState hs C A.net.State) (leafIndex : LeafIndex), I s →
      I { s with real := { s.real with
        closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } })
    (hlog : ∀ (s : FirstState hs C A.net.State) (log : SignLog C), I s →
      I { s with real := { s.real with log := log } })
    (hadversary : ∀ (s : FirstState hs C A.net.State) (state : A.net.State), I s →
      I { s with real := { s.real with adversary := state } }) :
    ∀ r ∈ support (firstRunOf prims runLimit D A run ready), I r.1 := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff, exists_eq_left,
      StateT.run_pure] at hr
  obtain ⟨t, -, x, ⟨z, hz, hx⟩, rfl⟩ := hr
  exact keeps_bind (firstTreeRunsOf_keepsState prims runLimit D A.net I run ready .top
      (hrun _) runLimit)
    (fun _ => firstSigningOf_keepsState prims runLimit D A run ready I hrun hclosed hlog
        hadversary) _
        t.2
    (hstart t.1.1 keys t.1.2 world) x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨z, hz, hx⟩)

/-! ## The readiness of each start -/

/-- With no record, the honest keys are consistent.
Each start that is recorded as not ready fails the ledger or the provenance. -/
def PassInv (budget : StartBudget) (D : C.Coalition) {σ : Type} (s : FirstState hs C σ) : Prop :=
  (s.first = none → seedsDiffer D (fun i => (s.real.operators i).keys) = false) ∧
    ∀ tree index w, s.first = some (.unready tree index, w) → ¬
        (LedgerFits prims budget w ∧ HiddenProvenance prims D w)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem firstTreeRunOf_passInv (budget : StartBudget) (D : C.Coalition) (net : NetAdversary
    (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (tree : Tree) :
    Keeps (fun s (_ : StreamState hs C) => PassInv prims budget D s)
      (firstTreeRunOf prims D net run (PassReady prims budget D) tree) := by
  intro s world hs z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      bind_assoc,
    StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
  obtain ⟨x, -, y, -, rfl⟩ := hz
  obtain ⟨hseeds, hunready⟩ := hs
  have hkeys : (fun j => ((s.real.operators j).keep (committed y.1.2
      (fun i => x.1.1.2 i) j) tree).keys) =
      fun j => (s.real.operators j).keys :=
    funext fun j => Ready.keep_keys _ _ _
  refine ⟨fun hn => ?_, fun tree' index w hw => ?_⟩
  · obtain ⟨hn₁, -⟩ := Ready.orElse_eq_none hn
    obtain ⟨hfirst, -⟩ := Ready.orElse_eq_none hn₁
    change seedsDiffer D (fun j => ((s.real.operators j).keep (committed y.1.2
        (fun i => x.1.1.2 i) j) tree).keys)
      = false
    rw [hkeys]
    exact hseeds hfirst
  · cases hfirst : s.first with
    | some v =>
      simp only [hfirst, Ready.some_orElse] at hw
      exact hunready tree' index w (hfirst.trans hw)
    | none =>
      simp only [hfirst, Ready.none_orElse] at hw
      by_cases hready : PassReady prims budget D s.real world
      · simp only [hready, ite_true, Ready.none_orElse] at hw
        split_ifs at hw
        simp at hw
      · simp only [hready, ite_false, Ready.some_orElse] at hw
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
        exact fun h => hready ⟨hseeds hfirst, h⟩

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
/-- The ledger is downward closed in the world. -/
theorem ledgerFits_of_le {budget : StartBudget} {w w' : StreamState hs C}
    (h : LedgerFits prims budget w') (hle : w ≤ w') :
    LedgerFits prims budget w := by
  obtain ⟨⟨S, hS, hcover⟩, ⟨seen, keys, ⟨hcoin, hexpand⟩, hseen, hkeys⟩, ⟨salts, hsalts, hcard⟩,
      hhidden⟩ := h
  refine ⟨⟨S, hS, fun x hx => hcover x ?_⟩, ⟨seen, keys, ⟨fun tag label bits hL hx =>
    hcoin tag label bits hL (Ready.cell_ne_none_of_le hle.1 hx), fun key idx hx =>
    hexpand key idx (Ready.cell_ne_none_of_le hle.1 hx)⟩, hseen, hkeys⟩,
    ⟨salts, fun salt x hx => hsalts salt x (Ready.cell_ne_none_of_le hle.1 hx), hcard⟩, fun name =>
        ?_⟩
  · simp only [splitRegionCache, QueryCache.ofFn_apply] at hx ⊢
    split_ifs at hx ⊢
    · exact Ready.cell_ne_none_of_le hle.1 hx
    · exact hx
  · obtain ⟨keys, hcard, hcover⟩ := hhidden name
    exact ⟨keys, hcard, fun key ρ idx position hx => hcover key ρ idx position
        (Ready.cell_ne_none_of_le hle.2 hx)⟩

omit [Fintype E] [DecidableEq E] in
/-- The cells of class `digest` at the end of `passFirst` lie within the class budget of the
adversary and the honest digest cells of the game. -/
theorem passFirst_digest (D : C.Coalition) (A : Adversary hs C E)
    (ready : RealState C A.liftStreams.net.State → StreamState hs C → Prop) (own : HashClass → ℕ)
    (hA : DkgTsigClassBounded prims circuits settings runLimit A own) :
    ∀ r ∈ support (passFirst prims K circuits settings runLimit D A.liftStreams ready),
      FirstCounts.Within prims .digest r.2.1
        (own .digest + gameBatches settings runLimit * termHashes C) := by
  intro r hr
  obtain ⟨start, step, forge, hsum, hs, hround, hf⟩ := hA .digest
  have hs' := FirstCounts.isQueryBoundP_liftStreams_inClass prims .digest _ _ hs
  have hround' := fun state sent =>
    FirstCounts.isQueryBoundP_liftStreams_inClass prims .digest _ _ (hround state sent)
  unfold passFirst at hr
  rw [passTreeRun_eq_blockRun] at hr
  have h := FirstCounts.firstRunOf_within prims runLimit .digest
    (fun tree => treeFuel circuits settings * step + treeBatches settings tree * termHashes C)
    (by decide) D A.liftStreams _ _ _ ready (start + setupRounds * step + 0) step forge
    (FirstCounts.seedBlock_bound prims .digest D A.liftStreams.net start step 0 hs' hround'
      (DigestBudgets.seedHonest_digest prims))
    (FirstCounts.voteRound_adds prims .digest (by decide) D A.liftStreams.net step hround')
    (fun out => FirstCounts.isQueryBoundP_forge_liftStreams prims .digest A out forge (hf out))
    (fun tree s => passBlock_adds prims K circuits settings .digest D A.liftStreams.net step
      hround' _ (DigestBudgets.treeHonest_digest prims K circuits settings) tree s)
    (DigestBudgets.signQuiet_digest prims) r hr
  have e : FirstCounts.remaining runLimit
      (fun tree => treeFuel circuits settings * step + treeBatches settings tree * termHashes C +
          step)
        (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings * step + runLimit *
          (1 + 2 ^ LAYER_HEIGHT) * step +
        gameBatches settings runLimit * termHashes C := by
    simp only [FirstCounts.remaining, Nat.sub_zero, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, gameBatches, ← Finset.sum_mul]
    ring
  have e' : gameRounds circuits settings runLimit * step =
      setupRounds * step + step + runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings *
          step +
        runLimit * (1 + 2 ^ LAYER_HEIGHT) * step := by
    unfold gameRounds
    ring
  rw [e] at h
  exact h.mono (by omega)

/-- The final world of `passFirst` is within the ledger `startBudget`, for each readiness test. -/
theorem passFirst_ledger (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q)
    (ready : RealState C A.liftStreams.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (passFirst prims K circuits settings runLimit D A.liftStreams ready),
      LedgerFits prims (startBudget circuits settings runLimit C q) r.2 := by
  intro r hr
  obtain ⟨cells, hcard, hcover⟩ := passFirst_digest prims K circuits settings runLimit D A ready _
    (dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded) r hr
  refine ⟨⟨cells, hcard, fun x hx => ?_⟩,
    soundAtEndOf prims circuits settings runLimit D A q bounded _
      (fun step hround => passTreeRun_sound prims K circuits settings D A.liftStreams.net step
        hround) ready r hr,
    ⟨cells.image (FirstCounts.saltOf prims), fun salt x hx =>
      Finset.mem_image.2 ⟨prims.setupCell (.digest salt x), hcover _
        ((FirstCounts.cellIn_digest_iff prims _).2 ⟨.digest salt x, trivial, rfl⟩) hx,
        FirstCounts.saltOf_digest prims salt x⟩,
      Finset.card_image_le.trans hcard⟩,
    firstRunOf_hiddenKeyBound prims runLimit D A.liftStreams _
      (passTreeRun_hidden prims K circuits settings D A.liftStreams.net) ready r hr⟩
  simp only [splitRegionCache, QueryCache.ofFn_apply] at hx
  split_ifs at hx with hd
  · exact hcover x ((FirstCounts.cellIn_digest_iff prims x).2 hd) hx
  · exact absurd rfl hx

/-- In the game that tests `PassReady` at each start, no start is recorded as not ready with no
global event. -/
theorem passReadyHop : PassReadyHop prims K circuits settings runLimit := by
  intro D A q bounded
  unfold passFirstProb
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_, ENNReal.toReal_zero]
  rintro ⟨tree, index, w, hw, -⟩
  have hinv := firstRunOf_keepsState prims runLimit D A.liftStreams _ _ (PassInv prims
      (startBudget circuits settings runLimit C q) D)
    (fun state keys ok world => ⟨fun hn => by
        have hf : (seedState D state keys ok).flag = false := by
          by_contra hflag
          simp only [Bool.not_eq_false] at hflag
          simp [hflag] at hn
        simp only [seedState, Bool.or_eq_false_iff] at hf
        cases ok
        · simp [seedsDiffer, committed, seedState]
        · exact hf.1,
      fun tree index w hw => by
        split_ifs at hw
        simp at hw⟩)
    (fun tree => firstTreeRunOf_passInv prims _ D A.liftStreams.net _ tree) (fun _ _ h => h)
        (fun _ _ h => h) (fun _ _ h => h) r hr
  have hle : w ≤ r.2 := RecordedCache.recordedBelowOf prims runLimit D A.liftStreams _
    (by rw [passTreeRun_eq_blockRun]; exact RecordedCache.blockRun_grows prims D _ _ _) _ r hr _ w
        hw
  have hprov : HiddenProvenance prims D w := (firstRunOf_provInv prims runLimit
      (provenanceSeedGen prims)
    (provenanceCounted prims) (provenanceSigning prims) D A.liftStreams _
        (passTreeRun_provenance prims K circuits settings D A.liftStreams.net)
    _ r hr).2 _ w hw
  exact hinv.2 tree index w hw ⟨ledgerFits_of_le prims (passFirst_ledger prims K circuits settings
      runLimit D A q bounded _ r hr)
    hle, hprov⟩

/-! ## The law of the flag -/

section PassTracks

variable {σ : Type}

/-- From the state `s`, the real game `x` in `streamWorld` has the law of the real state of `y`. -/
def PassTracksAt {α : Type} (x : SharedM C ProbComp (StreamState hs C) σ α) (y : FirstM hs C σ α)
    (s : FirstState hs C σ) :
    Prop :=
  x.run s.real = (fun r => (r.1, r.2.real)) <$> y.run s

/-- `PassTracksAt` from each state. -/
def PassTracks {α : Type} (x : SharedM C ProbComp (StreamState hs C) σ α)
    (y : FirstM hs C σ α) : Prop :=
  ∀ s, PassTracksAt x y s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_pure {α : Type} (a : α) :
    PassTracks (pure a : SharedM C ProbComp (StreamState hs C) σ α) (pure a : FirstM hs C σ α) := by
  intro s
  simp [PassTracksAt]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_bind {α β : Type} {x : SharedM C ProbComp (StreamState hs C) σ α}
    {y : FirstM hs C σ α}
    {f : α → SharedM C ProbComp (StreamState hs C) σ β} {g : α → FirstM hs C σ β}
        (hxy : PassTracks x y)
    (hfg : ∀ a, PassTracks (f a) (g a)) : PassTracks (x >>= f) (y >>= g) := by
  intro s
  have h : x.run s.real = (fun r => (r.1, r.2.real)) <$> y.run s := hxy s
  unfold PassTracksAt
  rw [StateT.run_bind, StateT.run_bind, h, bind_map_left, map_bind]
  congr 1
  funext r
  exact hfg r.1 r.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_lift {α : Type} (x : StateT (StreamState hs C) ProbComp α) :
    PassTracks (StateT.lift x : SharedM C ProbComp (StreamState hs C) σ α)
        (StateT.lift x : FirstM hs C σ α) := by
  intro s
  simp [PassTracksAt]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_get_bind {α : Type}
    {f : RealState C σ → SharedM C ProbComp (StreamState hs C) σ α}
    {g : FirstState hs C σ → FirstM hs C σ α} (h : ∀ s, PassTracksAt (f s.real) (g s) s) :
    PassTracks (get >>= f) (get >>= g) := by
  intro s
  simpa [PassTracksAt] using h s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_modify (f : RealState C σ → RealState C σ)
    (g : FirstState hs C σ → FirstState hs C σ)
    (real : ∀ s, (g s).real = f s.real) :
    PassTracks (modify f : SharedM C ProbComp (StreamState hs C) σ Unit)
        (modify g : FirstM hs C σ Unit) := by
  intro s
  simp [PassTracksAt, real]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_map_get {α : Type} (f : RealState C σ → α) :
    PassTracks (f <$> (get : SharedM C ProbComp (StreamState hs C) σ _)) ((fun s => f s.real) <$>
        (get : FirstM hs C σ _)) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact passTracks_get_bind fun s => passTracks_pure _ s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTracks_simulateQ {κ α : Type} {spec : OracleSpec κ}
    (implx : QueryImpl spec (SharedM C ProbComp (StreamState hs C) σ))
    (imply : QueryImpl spec (FirstM hs C σ))
    (h : ∀ t, PassTracks (implx t) (imply t)) (oa : OracleComp spec α) :
    PassTracks (simulateQ implx oa) (simulateQ imply oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using passTracks_pure (C := C) (σ := σ) a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query]
    exact passTracks_bind (by simpa using h t) ih

/-- A computation of the world, in the real game and in the game with the first record. -/
theorem passTracks_world (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) α) :
    PassTracks (inWorld (streamWorld prims D) oa : SharedM C ProbComp (StreamState hs C) σ α)
      (inStream prims D oa) :=
  passTracks_lift _

end PassTracks

/-! ## The runs and the signing phase -/

omit [Fintype E] [DecidableEq E] in
theorem passTracks_sharedRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    PassTracks (sharedRun prims K circuits settings (streamWorld prims D) id Mode.real D net
        publicParam seeds dealt emu tree)
      (firstTreeRunOf prims D net (passTreeRun prims K circuits settings D net) ready tree) := by
  intro s
  have hnot : ¬ s.real.runs tree < Mode.real.emulated tree := by simp [Mode.real]
  unfold PassTracksAt sharedRun
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ite_eq_right hnot]
  unfold sharedRunWith firstTreeRunOf passTreeRun
  simp [inWorld, inStream, StateT.run_lift]

omit [Fintype E] [DecidableEq E] in
theorem passTracks_sharedRuns (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree) :
    ∀ count, PassTracks (sharedRuns prims K circuits settings runLimit
        (streamWorld prims D) id Mode.real D net publicParam seeds
        dealt emu tree count)
      (firstTreeRunsOf prims runLimit D net (passTreeRun prims K circuits settings D net) ready
          tree count)
  | 0 => passTracks_pure ()
  | count + 1 => by
    unfold sharedRuns firstTreeRunsOf
    refine passTracks_get_bind fun s => ?_
    by_cases h : mayRun runLimit D s.real tree
    · simp only [h, ↓reduceIte]
      exact passTracks_bind (passTracks_sharedRun prims K circuits settings D net publicParam seeds
          dealt emu ready tree)
        (fun _ => passTracks_sharedRuns D net publicParam seeds dealt emu ready tree count) s
    · simp only [h, ↓reduceIte]
      exact passTracks_pure () s

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
theorem passTracks_signRequest (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    PassTracks
      (do
        modify fun s : RealState C σ =>
          { s with closed := Function.update s.closed (Tsig.treeOf leafIndex) true }
        let s ← get
        let (answer, log) ← sharedLift (streamWorld prims D)
          (heldAnswer prims.hash.toHash D (s.operators i) s.log request)
        set { s with log := log }
        pure answer : SharedM C ProbComp (StreamState hs C) σ (Tsig.OperatorSpec C request))
      (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro s
  simp [PassTracksAt, firstSignRequest, sharedLift, firstLift, inWorld, inStream, worldRoles,
    StateT.run_bind, StateT.run_lift]

omit [Fintype E] [DecidableEq E] in
theorem passTracks_oracles (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (ready : RealState C A.net.State → StreamState hs C → Prop) (request : Tsig.Request C) :
    PassTracks (sharedOwnOracles prims K circuits settings runLimit
        (streamWorld prims D) id Mode.real D A.net publicParam seeds
        dealt emu request)
      (firstOraclesOf prims runLimit D A.net (passTreeRun prims K circuits settings D A.net) ready
          request) := by
  unfold sharedOwnOracles
  rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
  · exact passTracks_pure _
  · dsimp only
    unfold firstOraclesOf firstTreeRequestOf
    refine passTracks_bind (passTracks_sharedRuns prims K circuits settings
        runLimit D A.net publicParam seeds dealt emu ready _ 1) fun _ =>
      passTracks_get_bind fun s => ?_
    rcases heldBottom D s.real.operators b with _ | tree
    · exact passTracks_pure _ s
    · exact passTracks_bind (passTracks_lift _) (fun _ => passTracks_pure _) s
  · exact passTracks_signRequest prims D i leafIndex _
  · exact passTracks_signRequest prims D i leafIndex _

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
/-- A computation of the real game followed by a computation that keeps the real state sets the flag
at most as likely as the tracked computation of the game with the first record. -/
theorem flag_le_of_passTracks {σ α β : Type} (fs : FirstState hs C σ) (w : StreamState hs C)
    (Y : SharedM C ProbComp (StreamState hs C) σ α) (Y' : FirstM hs C σ α)
        (f : α → SharedM C ProbComp (StreamState hs C) σ β)
    (hY : PassTracksAt Y Y' fs) (hf : ∀ a s w, ∀ z ∈ support (((f a).run s).run w), z.1.2 = s) :
    Pr{let z ← ((Y >>= f).run fs.real).run w}[z.1.2.flag = true] ≤
      Pr{let z ← ((Y' >>= fun _ => pure ()).run fs).run w}[z.1.2.real.flag = true] := by
  have hY' : Y.run fs.real = (fun r => (r.1, r.2.real)) <$> Y'.run fs := hY
  rw [StateT.run_bind, hY', bind_map_left, StateT.run_bind, StateT.run_bind, StateT.run_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a => ?_
  by_cases hflag : a.1.2.real.flag = true
  · simp [hflag]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_]
    · exact bot_le
    · rw [hf _ _ _ z hz]
      exact hflag

omit [Fintype E] [DecidableEq E] in
/-- The flag after the signing phase of the real game is at most as likely as the flag after the
signing phase of `passFirst`.
The win test at the end keeps the real state. -/
theorem signing_flag_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (ready : RealState C A.net.State → StreamState hs C → Prop) (fs : FirstState hs C A.net.State)
        (w : StreamState hs C) :
    Pr{let z ← ((sharedSigning prims K circuits settings runLimit (streamWorld prims D) id true
        Mode.real D A publicParam seeds dealt emu).run fs.real).run w}[z.1.2.flag = true] ≤
      Pr{let z ← ((firstSigningOf prims runLimit D A (passTreeRun prims K circuits settings D A.net)
        ready).run fs).run w}[z.1.2.real.flag = true] := by
  unfold sharedSigning firstSigningOf
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases topHolder D fs.real with _ | out
  · simp
  · simp only [↓reduceIte]
    refine flag_le_of_passTracks fs w _ _ _ (passTracks_simulateQ _ _
        (fun t => ?_) _ fs) fun p s₀ w₀ z hz => ?_
    · rcases t with t | request | _ | state
      · exact passTracks_world prims D _
      · exact passTracks_oracles prims K circuits settings runLimit D A publicParam seeds dealt
          emu ready request
      · exact passTracks_map_get (·.adversary)
      · exact passTracks_modify _ _ fun _ => rfl
    · simp only [sharedLift, inWorld, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
        mem_support_bind_iff] at hz
      obtain ⟨y, -, rfl⟩ := hz
      rfl

omit [Fintype E] [DecidableEq E] in
/-- The flag after the runs of the top tree and the signing phase of the real game is at most as
likely as the flag after those of `passFirst`. -/
theorem rest_flag_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (ready : RealState C A.net.State → StreamState hs C → Prop) (fs : FirstState hs C A.net.State)
        (w : StreamState hs C) :
    Pr{let z ← ((sharedRuns prims K circuits settings runLimit (streamWorld prims D) id Mode.real
        D A.net publicParam seeds dealt emu .top runLimit >>= fun _ =>
          sharedSigning prims K circuits settings runLimit (streamWorld prims D) id true
            Mode.real D A publicParam seeds dealt emu).run fs.real).run w}[z.1.2.flag = true] ≤
      Pr{let z ← ((firstTreeRunsOf prims runLimit D A.net
        (passTreeRun prims K circuits settings D A.net) ready .top runLimit >>=
        fun _ => firstSigningOf prims runLimit D A (passTreeRun prims K circuits settings D A.net)
            ready).run
          fs).run w}[z.1.2.real.flag = true] := by
  have h : (sharedRuns prims K circuits settings runLimit (streamWorld prims D) id Mode.real D A.net
      publicParam seeds dealt
      emu .top runLimit).run fs.real = (fun r => (r.1, r.2.real)) <$>
        (firstTreeRunsOf prims runLimit D A.net (passTreeRun prims K circuits settings D A.net)
            ready .top runLimit).run
          fs :=
    passTracks_sharedRuns prims K circuits settings runLimit D A.net publicParam seeds dealt emu
        ready .top runLimit fs
  rw [StateT.run_bind, h, bind_map_left, StateT.run_bind, StateT.run_bind, StateT.run_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a =>
    signing_flag_le prims K circuits settings runLimit D A publicParam seeds dealt emu ready a.1.2
      a.2

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] in
/-- Each run of a tree keeps `FlagRecorded`.
A run that sets the flag records itself when no record is there. -/
theorem firstTreeRunOf_flagRecorded (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
        (tree : Tree) :
    Keeps (fun s (_ : StreamState hs C) => FlagRecorded s) (firstTreeRunOf prims D net run ready
        tree) := by
  intro s world hs z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      bind_assoc,
    StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
  obtain ⟨x, -, y, hy, rfl⟩ := hz
  have hsplit := Vote.voteRound_split_run worldRoles D net x.1.1.1 x.1.1.2
      (treeVote prims.hash tree)
      (streamWorld prims D) x.2
    y hy
  intro hflag
  dsimp only at hflag ⊢
  simp only [afterRun, hsplit, Bool.or_false] at hflag
  cases hfirst : s.first with
  | some v => simp
  | none =>
    have hf : s.real.flag = false := by
      cases h : s.real.flag
      · rfl
      · exact absurd hfirst (hs h)
    rw [hf, Bool.false_or] at hflag
    simp [hflag]

omit [Fintype E] [DecidableEq E] in
/-- The flag of the real game with the shared event comes with a first record of `passFirst`, for
each readiness test. -/
theorem passFlagFirst : PassFlagFirst prims K circuits settings runLimit := by
  intro D A ready
  rw [realProb_eq_stream]
  unfold passFirstProb
  refine ENNReal.toReal_mono (prEvent_ne_top _) (le_trans ?_ (prEvent_mono_of_support _
    (fun r => r.1.real.flag = true) _ fun r hr hflag => ?_))
  · unfold sharedStream passFirst firstRunOf sharedRestOf sharedRest
    rw [StateT.run'_eq, StateT.run_bind, StateT.run_bind, map_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a => ?_
    rcases a with ⟨⟨state, keys⟩, world⟩
    simp only [inWorld, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        StateT.run_lift, StateT.run_set,
      map_bind, map_pure, bind_assoc, votedStart_startState]
    dsimp only [startState]
    refine prEvent_bind_mono_of_support _ _ _ fun p _ => ?_
    have h := rest_flag_le prims K circuits settings runLimit D A (gameParam D keys)
        (gameSeeds D keys)
      (fun i => (keys i).getD noKeys) (committed p.1.2 fun _ => none) ready
      ⟨seedState D p.1.1 keys p.1.2, if (seedState D p.1.1 keys p.1.2).flag then some
          (.seeds, world) else none⟩ p.2
    simp only [prEvent_norm, StateT.run_bind] at h ⊢
    exact h
  · exact firstRunOf_keepsState prims runLimit D A _ ready FlagRecorded
      (fun state keys ok world hstart => by
        change (seedState D state keys ok).flag = true at hstart
        simp [hstart])
      (fun tree => firstTreeRunOf_flagRecorded prims D A.net _ ready tree) (fun _ _ h => h)
          (fun _ _ h => h) (fun _ _ h => h) r hr
        hflag

end ThresholdLeanXmssSecurity.DkgSecurityProof
