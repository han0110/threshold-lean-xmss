module

public import ThresholdLeanXmssDkg.Proofs.World.Inline
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MapMonad

/-!
# Proofs: the honest programs under a change of the local oracles

Each honest program over a hash, after a change `φ` of the local oracles, is the program over the
image of the hash.
The generic steps of a ceremony commute with each map of lawful monads that keeps `pure` and `bind`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}

/-- The hash calls of the DKG over the image of a map of monads. -/
def Hash.map {m m' : Type → Type} (f : ∀ {β : Type}, m β → m' β) (hash : Hash C m) : Hash C m' where
  toHash := mapHash f hash.toHash
  commit phase i j reveal := f (hash.commit phase i j reveal)
  derive phase kind parts := f (hash.derive phase kind parts)
  sharedKeys phase keys := f (hash.sharedKeys phase keys)
  copy values := f (hash.copy values)
  history values := f (hash.history values)
  digest salt history := f (hash.digest salt history)
  coinKey tag label values := f (hash.coinKey tag label values)
  expand key index := f (hash.expand key index)
  voteSeed publicParam := f (hash.voteSeed publicParam)
  voteTop leaves root := f (hash.voteTop leaves root)
  voteBottom b tree := f (hash.voteBottom b tree)
  stream name key ρ idx position := f (hash.stream name key ρ idx position)

/-! ## Maps of monads -/

section MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] (f : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), f (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), f (x >>= g) = f x >>= fun b => f (g b))

include map_pure map_bind

theorem foldlM_map_monad {α β : Type} (g : β → α → m β) :
    ∀ (l : List α) (init : β), f (l.foldlM g init) = l.foldlM (fun b a => f (g b a)) init
  | [], init => map_pure init
  | a :: l, init => by
    simp only [List.foldlM_cons, map_bind]
    exact bind_congr fun b => foldlM_map_monad g l b

theorem flatMapM_map_monad {α β : Type} (g : α → m (List β)) (l : List α) :
    f (l.flatMapM g) = l.flatMapM fun a => f (g a) := by
  unfold List.flatMapM
  suffices h : ∀ acc, f (List.flatMapM.loop g l acc) =
      List.flatMapM.loop (fun a => f (g a)) l acc from h []
  induction l with
  | nil => exact fun acc => map_pure _
  | cons a l ih => exact fun acc => (map_bind _ _).trans (bind_congr fun b => ih (b :: acc))

theorem batched_map_monad (size : ℕ) (run : List Job → m (Option (List (List Bit))))
    (jobs : List Job) : f (batched size run jobs) = batched size (fun js => f (run js)) jobs := by
  simp only [batched, map_bind, map_pure, mapM_map_monad f map_pure map_bind]

variable (hash : Tsig.Hash C m)

theorem topLeaves_map_monad (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    f (topLeaves hash publicParam chainEnds) =
      topLeaves (mapHash f hash) publicParam chainEnds := by
  simp only [topLeaves, HashSig.ofFnInOrder_map_monad f map_pure map_bind, otsLeafHash,
    th_map_monad f map_pure map_bind]
  rfl

theorem heldPath_map_monad (publicParam : PublicParam) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    f (heldPath hash publicParam held b) = heldPath (mapHash f hash) publicParam held b := by
  simp only [heldPath, Merkle.path_map _ f map_pure map_bind, nodeHash,
    th_map_monad f map_pure map_bind, map_pure]
  rfl

theorem topOutputOf_map_monad (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    f (topOutputOf hash publicParam chainEnds) =
      topOutputOf (mapHash f hash) publicParam chainEnds := by
  simp only [topOutputOf, map_bind, map_pure, topLeaves_map_monad f map_pure map_bind,
    Merkle.root, Merkle.node_map _ f map_bind, nodeHash, th_map_monad f map_pure map_bind]
  rfl

theorem ceremonyOutput_map_monad [LawfulMonad m] [LawfulMonad m'] (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) (tree : Tree) :
    f (ceremonyOutput hash publicParam run held tree) =
      ceremonyOutput (mapHash f hash) publicParam (fun js => f (run js)) held tree := by
  cases tree with
  | top =>
    simp only [ceremonyOutput, map_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | outputs
    · exact map_pure _
    · simp only [HashSig.map_monad_map f map_pure map_bind,
        topOutputOf_map_monad f map_pure map_bind]
  | bottom b =>
    simp only [ceremonyOutput, map_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | outputs
    · exact map_pure _
    · simp only [map_bind, Reduction.MapMonad.treeRoot_map_monad f map_pure map_bind]
      refine bind_congr fun root => bind_congr fun base => ?_
      rw [findCodeword_map_monad f map_pure map_bind]
      refine bind_congr fun found => ?_
      rcases found with _ | ⟨randomizer, x⟩
      · exact map_pure _
      · simp only [map_bind]
        refine bind_congr fun o => ?_
        rcases o with _ | values
        · exact map_pure _
        · simp only [map_bind, heldPath_map_monad f map_pure map_bind,
            layerRoot_map_monad f map_pure map_bind]
          refine bind_congr fun path => bind_congr fun topRoot => ?_
          split <;> exact map_pure _

end MapMonad

/-! ## The building blocks -/

section BuildingBlocks

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
  (hash : Hash C (OracleComp (unifSpec + hs'))) [Field E] [Algebra Bit E] (K : Constants C E)
  (ctx : Context C)

omit [Field E] [Algebra Bit E] in
theorem mapM_simulateQ {α β : Type} (g : α → OracleComp (unifSpec + hs') β) (l : List α) :
    simulateQ φ (l.mapM g) = l.mapM fun a => simulateQ φ (g a) :=
  mapM_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ) g l

omit [Field E] [Algebra Bit E] in
theorem flatMapM_simulateQ {α β : Type} (g : α → OracleComp (unifSpec + hs') (List β))
    (l : List α) : simulateQ φ (l.flatMapM g) = l.flatMapM fun a => simulateQ φ (g a) :=
  flatMapM_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ) g l

omit [Field E] [Algebra Bit E] in
theorem mapM_mapParty {α β : Type} (g : α → PartyM hs' C E G β) (l : List α) :
    mapParty φ (l.mapM g) = l.mapM fun a => mapParty φ (g a) :=
  mapM_map_monad (mapParty φ) (mapParty_pure φ) (mapParty_bind φ) g l

omit [Field E] [Algebra Bit E] in
theorem foldlM_mapRun {σ α β : Type} (g : β → α → StateT σ (PartyM hs' C E G) β) (l : List α)
    (init : β) : mapRun φ (l.foldlM g init) = l.foldlM (fun b a => mapRun φ (g b a)) init :=
  foldlM_map_monad (mapRun φ) (mapRun_pure φ) (mapRun_bind φ) g l init

omit [Field E] [Algebra Bit E] in
theorem simulateQ_prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    simulateQ φ (prgBits hash name key ρ idx count) =
      prgBits (hash.map (simulateQ φ)) name key ρ idx count := by
  simp only [prgBits, simulateQ_bind, simulateQ_pure, mapM_simulateQ]
  rfl

/-- A codec whose stream comes after `φ`. -/
def Codec.mapImpl {R : Type} (codec : Codec hs' C E R) : Codec hs C E R :=
  ⟨codec.pack, codec.unpack,
    fun name key ρ idx count => simulateQ φ (codec.draw name key ρ idx count), codec.toBits⟩

omit [Field E] [Algebra Bit E] in
theorem bitCodec_mapImpl :
    (bitCodec hash : Codec hs' C E Bit).mapImpl φ = bitCodec (hash.map (simulateQ φ)) := by
  simp only [Codec.mapImpl, bitCodec, simulateQ_prgBits]

theorem elementCodec_mapImpl :
    (elementCodec hash K).mapImpl φ = elementCodec (hash.map (simulateQ φ)) K := by
  simp only [Codec.mapImpl, elementCodec, simulateQ_bind, simulateQ_pure, simulateQ_prgBits]

omit [Field E] [Algebra Bit E] in
@[simp] theorem mapRun_freshLabel :
    mapRun φ (freshLabel : RunM hs' C E G ℕ) = freshLabel :=
  mapRun_modifyGet φ _

omit [Field E] [Algebra Bit E] in
theorem mapRun_prssRandomness {R : Type} [Zero R] (codec : Codec hs' C E R) (idx count : ℕ) :
    mapRun (G := G) φ (prssRandomness ctx codec idx count) =
      prssRandomness ctx (codec.mapImpl φ) idx count := by
  simp only [prssRandomness, mapRun_bind, mapRun_lift, mapParty_localStep, mapM_simulateQ,
    mapRun_pure, mapRun_freshLabel, apply_ite (simulateQ φ), apply_dite (simulateQ φ),
    simulateQ_pure]
  rfl

theorem mapRun_record {R : Type} (codec : Codec hs' C E R) (mode : ReshareMode) (z : Shares C R)
    (count : ℕ) :
    mapRun (G := G) φ (record K ctx codec mode z count) =
      record K ctx (codec.mapImpl φ) mode z count :=
  mapRun_modify φ _

theorem mapRun_reshare {R : Type} [Field R] (codec : Codec hs' C E R)
    (randomness : PrssOutput C R) (v : ℕ → R) (count : ℕ) :
    mapRun (G := G) φ (reshare K ctx codec randomness v count) =
      reshare K ctx (codec.mapImpl φ) randomness v count := by
  obtain ⟨r, Z⟩ := randomness
  simp only [reshare, mapRun_bind, mapRun_lift, mapParty_exchange, mapRun_record, mapRun_pure]
  rfl

theorem mapRun_reshareCollector (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    mapRun (G := G) φ (reshareCollector hash K ctx randomness v count) =
      reshareCollector (hash.map (simulateQ φ)) K ctx randomness v count := by
  obtain ⟨r, Z⟩ := randomness
  simp only [reshareCollector, mapRun_bind, mapRun_lift, mapParty_exchange, mapRun_record,
    mapRun_pure, bitCodec_mapImpl]

theorem mapRun_reshareWith (mode : ReshareMode) (randomness : PrssOutput C Bit) (v : ℕ → Bit)
    (count : ℕ) :
    mapRun (G := G) φ (reshareWith hash K ctx mode randomness v count) =
      reshareWith (hash.map (simulateQ φ)) K ctx mode randomness v count := by
  cases mode
  · simp only [reshareWith, mapRun_reshare, bitCodec_mapImpl]
  · exact mapRun_reshareCollector φ hash K ctx randomness v count

theorem mapParty_openRep (v : Shares C Bit) (count : ℕ) :
    mapParty (G := G) φ (openRep hash K ctx v count) =
      openRep (hash.map (simulateQ φ)) K ctx v count := by
  simp only [openRep, mapParty_bind, mapParty_localStep, mapM_simulateQ, mapParty_exchange,
    mapParty_require, mapParty_pure]
  rfl

theorem mapParty_openSh (v : ℕ → E) (count : ℕ) :
    mapParty (G := G) φ (openSh (hs := hs') K ctx v count) = openSh K ctx v count := by
  simp only [openSh, mapParty_bind, mapParty_exchange, mapParty_require, mapParty_pure]

theorem mapRun_coinWith (randomness : PrssOutput C E) (count : ℕ) :
    mapRun (G := G) φ (coinWith (hs := hs') K ctx randomness count) =
      coinWith K ctx randomness count := by
  simp only [coinWith, mapRun_bind, mapRun_lift, mapParty_openSh, mapRun_pure]

omit [Field E] [Algebra Bit E] in
theorem mapRun_compareDigests (salts : Shares C Bit) :
    mapRun (G := G) φ (compareDigests (E := E) hash ctx salts) =
      compareDigests (hash.map (simulateQ φ)) ctx salts := by
  simp only [compareDigests, mapRun_bind, mapRun_get, mapRun_lift, mapParty_localStep,
    mapM_simulateQ, apply_ite (simulateQ φ), simulateQ_bind, simulateQ_pure, mapParty_exchange,
    mapParty_require]
  rfl

/-- Building blocks of the check after `φ`. -/
def CheckBuildingBlocks.mapImpl (buildingBlocks : CheckBuildingBlocks hs' C E G) :
    CheckBuildingBlocks hs C E G :=
  ⟨fun count => mapRun φ (buildingBlocks.coin count),
    fun products => mapRun φ (buildingBlocks.extendMult products),
    fun count => mapRun φ (buildingBlocks.randElements count),
    fun count => mapRun φ (buildingBlocks.randBits count)⟩

theorem mapRun_coinKey (buildingBlocks : CheckBuildingBlocks hs' C E G) :
    mapRun φ (coinKey hash K buildingBlocks) =
      coinKey (hash.map (simulateQ φ)) K (buildingBlocks.mapImpl φ) := by
  simp only [coinKey, mapRun_bind, mapRun_get, mapRun_lift, mapParty_localStep]
  rfl

theorem mapRun_expand (key : Seed) (count : ℕ) :
    mapRun (G := G) φ (expand hash K key count) = expand (hash.map (simulateQ φ)) K key count := by
  simp only [expand, mapRun_lift, mapParty_localStep, mapM_simulateQ, simulateQ_map]
  rfl

theorem simulateQ_findChallenge (key : Seed) (tries index : ℕ) :
    simulateQ φ (findChallenge hash K key tries index) =
      findChallenge (hash.map (simulateQ φ)) K key tries index := by
  induction tries generalizing index with
  | zero => simp [findChallenge]
  | succ tries ih =>
    simp only [findChallenge, simulateQ_bind]
    refine bind_congr fun h => ?_
    split <;> simp_all

theorem mapRun_challenge (buildingBlocks : CheckBuildingBlocks hs' C E G) :
    mapRun φ (challenge hash K buildingBlocks) =
      challenge (hash.map (simulateQ φ)) K (buildingBlocks.mapImpl φ) := by
  simp only [challenge, mapRun_bind, mapRun_coinKey, mapRun_lift, mapParty_localStep,
    simulateQ_findChallenge]
  refine bind_congr fun key => bind_congr fun r => ?_
  rcases r with _ | r
  · simp
  · simp

theorem mapRun_check (buildingBlocks : CheckBuildingBlocks hs' C E G) (tuples : List (Tuple C)) :
    mapRun φ (check hash K ctx buildingBlocks tuples) =
      check (hash.map (simulateQ φ)) K ctx (buildingBlocks.mapImpl φ) tuples := by
  unfold check
  dsimp only
  split_ifs
  · simp
  · simp only [mapRun_bind, mapRun_lift, mapParty_require, mapRun_coinKey, mapRun_expand]
    refine bind_congr fun key => bind_congr fun τ => bind_congr fun _ => ?_
    simp only [mapRun_bind, mapRun_pure, foldlM_mapRun, mapRun_challenge, mapParty_openSh,
      mapRun_compareDigests]
    rfl

theorem realCheckBuildingBlocks_mapImpl :
    (realCheckBuildingBlocks (G := G) hash K ctx).mapImpl φ =
      realCheckBuildingBlocks (hash.map (simulateQ φ)) K ctx := by
  simp only [CheckBuildingBlocks.mapImpl, realCheckBuildingBlocks, mapRun_bind,
    mapRun_prssRandomness, mapRun_coinWith, mapRun_reshare, elementCodec_mapImpl, bitCodec_mapImpl]

omit [Field E] [Algebra Bit E] in
theorem mapParty_inputShares (job : Job) :
    mapParty (G := G) φ (inputShares (E := E) hash ctx job) =
      inputShares (hash.map (simulateQ φ)) ctx job := by
  simp only [inputShares, mapParty_bind, mapParty_localStep, mapM_simulateQ,
    apply_ite (simulateQ φ), flatMapM_simulateQ, simulateQ_map, simulateQ_pure, mapParty_pure]
  rfl

/-- Building blocks of a run after `φ`. -/
def RunBuildingBlocks.mapImpl (buildingBlocks : RunBuildingBlocks hs' C E G) :
    RunBuildingBlocks hs C E G :=
  ⟨buildingBlocks.mode, fun x y count => mapRun φ (buildingBlocks.mult x y count),
    fun v count => mapRun φ (buildingBlocks.rerand v count),
    fun tuples => mapRun φ (buildingBlocks.verify tuples),
    fun v count => mapRun φ (buildingBlocks.output v count)⟩

theorem mapRun_runJobs (buildingBlocks : RunBuildingBlocks hs' C E G) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    mapRun φ (runJobs K buildingBlocks jobs inputs) =
      runJobs K (buildingBlocks.mapImpl φ) jobs inputs := by
  unfold runJobs
  dsimp only
  simp only [mapRun_bind, mapRun_pure, foldlM_mapRun]
  rfl

theorem realRunBuildingBlocks_mapImpl (mode : ReshareMode) :
    (realRunBuildingBlocks (G := G) hash K ctx mode).mapImpl φ =
      realRunBuildingBlocks (hash.map (simulateQ φ)) K ctx mode := by
  simp only [RunBuildingBlocks.mapImpl, realRunBuildingBlocks, mapRun_bind, mapRun_prssRandomness,
    mapRun_reshareWith, mapRun_reshare, bitCodec_mapImpl, mapRun_lift, mapParty_openRep]
  congr
  funext tuples
  rw [mapRun_check, realCheckBuildingBlocks_mapImpl]

/-! ## The setups -/

omit [Field E] [Algebra Bit E] in
theorem simulateQ_deriveKeys (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    simulateQ φ (deriveKeys hash phase i view) =
      deriveKeys (hash.map (simulateQ φ)) phase i view := by
  simp only [deriveKeys, simulateQ_bind, apply_ite (simulateQ φ), mapM_simulateQ,
    apply_dite (simulateQ φ), simulateQ_pure]
  rfl

omit [Field E] [Algebra Bit E] in
theorem mapParty_commitRevealEcho (phase : Phase) (i : C.Party) (own : Parts C) :
    mapParty (G := G) φ (commitRevealEcho (E := E) hash phase i own) =
      commitRevealEcho (hash.map (simulateQ φ)) phase i own := by
  simp only [commitRevealEcho, mapParty_bind, mapParty_localStep, mapM_simulateQ,
    mapParty_exchange, mapParty_require, simulateQ_deriveKeys, mapParty_pure]
  rfl

variable (hcoins : ∀ {β : Type} (oa : ProbComp β),
  simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))

include hcoins in
omit [Field E] [Algebra Bit E] in
theorem mapParty_seedGen (i : C.Party) :
    mapParty (G := G) φ (seedGen (E := E) hash i) = seedGen (hash.map (simulateQ φ)) i := by
  simp only [seedGen, seedGenWith, mapParty_bind, mapParty_localStep, hcoins,
    mapParty_commitRevealEcho, mapParty_pure]

include hcoins in
omit [Field E] [Algebra Bit E] in
theorem mapParty_prssSetup (i : C.Party) :
    mapParty (G := G) φ (prssSetup (E := E) hash i) = prssSetup (hash.map (simulateQ φ)) i := by
  simp only [prssSetup, prssSetupWith, mapParty_bind, mapParty_localStep, hcoins,
    mapParty_commitRevealEcho, mapParty_pure]

/-! ## The ceremonies and the trees -/

omit [Field E] [Algebra Bit E] in
theorem mapHash_ceremonyHash :
    mapHash (mapRun φ) (ceremonyHash (G := G) (E := E) hash) =
      ceremonyHash (hash.map (simulateQ φ)) := by
  simp only [mapHash, ceremonyHash, mapRun_lift, mapParty_localStep]
  rfl

variable (circuits : Circuits) (settings : Settings)

include hcoins in
theorem mapRun_ceremonyRun (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs' C E G)
    (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    mapRun φ (ceremonyRun hash K circuits settings buildingBlocks i keys jobs) =
      ceremonyRun (hash.map (simulateQ φ)) K circuits settings
        (fun ctx k jobs => (buildingBlocks ctx k jobs).mapImpl φ) i keys jobs := by
  simp only [ceremonyRun, mapRun_bind, mapRun_lift, mapParty_prssSetup φ hash hcoins,
    batched_map_monad (mapRun φ) (mapRun_pure φ) (mapRun_bind φ)]
  refine bind_congr fun prss => ?_
  congr 1
  funext jobs
  simp only [mapRun_get, mapM_mapParty, mapParty_inputShares, mapRun_set, mapRun_pure]
  refine bind_congr fun counters => bind_congr fun inputs => ?_
  rw [← run_mapRun, mapRun_runJobs]

include hcoins in
theorem mapParty_newTreeWith
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs' C E G) (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    mapParty φ (newTreeWith hash K circuits settings buildingBlocks i keys held tree) =
      newTreeWith (hash.map (simulateQ φ)) K circuits settings
        (fun ctx k jobs => (buildingBlocks ctx k jobs).mapImpl φ) i keys held tree := by
  simp only [newTreeWith, mapParty_bind, StateT.run'_eq,
    HashSig.map_monad_map (mapParty φ) (mapParty_pure φ) (mapParty_bind φ), ← run_mapRun,
    ceremonyOutput_map_monad (mapRun φ) (mapRun_pure φ) (mapRun_bind φ), mapHash_ceremonyHash,
    mapRun_ceremonyRun φ hash K hcoins]
  refine bind_congr fun o => ?_
  rcases o with _ | output <;> simp

include hcoins in
theorem mapParty_treeProgram (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    mapParty φ (treeProgram hash K circuits settings i operator tree) =
      treeProgram (hash.map (simulateQ φ)) K circuits settings i operator tree := by
  have h : ∀ keys held tree, mapParty φ (newTree hash K circuits settings i keys held tree) =
      newTree (G := RealSpec) (hash.map (simulateQ φ)) K circuits settings i keys held tree := by
    intro keys held tree
    simp only [newTree, mapParty_newTreeWith φ hash K hcoins, realRunBuildingBlocks_mapImpl]
  cases tree with
  | top =>
    simp only [treeProgram]
    split <;> simp [h]
  | bottom b =>
    simp only [treeProgram]
    split <;> simp [h]

end BuildingBlocks

end ThresholdLeanXmss.Dkg
