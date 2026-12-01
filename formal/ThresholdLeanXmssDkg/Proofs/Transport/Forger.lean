module

public import ThresholdLeanXmssDkg.Proofs.Transport

/-!
# Proofs: the forger of the byte world is the forger of the typed world

The typed forger of a routed adversary runs the routed programs (`typedReduction_toTyped`).
Its state maps to the state of the byte forger by `tableOf` at each step (`WorldSim.reductionIn`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (digestEquiv)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

attribute [local instance] Classical.propDecidable

/-! ## The executor with two roles under a change of the local oracles -/

section Roles

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
  (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
  {Ro₁ : Roles hs m} {Ro₂ : Roles hs' m}
  (hadversary : ∀ {β : Type} (oa : OracleComp (unifSpec + hs') β),
    Ro₂.adversary oa = Ro₁.adversary (simulateQ φ oa))
  (hhonest : ∀ {β : Type} (oa : OracleComp (unifSpec + hs') β),
    Ro₂.honest oa = Ro₁.honest (simulateQ φ oa))
  (hmap : ∀ {β γ : Type} (g : β → γ) (oa : OracleComp (unifSpec + hs) β),
    Ro₁.honest (g <$> oa) = g <$> Ro₁.honest oa)
  (D : C.Coalition) (A : NetAdversary hs' C E) {α : Type}

include hadversary hhonest hmap

theorem stepRound_mapImpl_roles (state : A.State) (steps : C.Party → Step hs' C E G α) :
    stepRound Ro₁ D (A.mapImpl φ) state (Step.mapImpl φ ∘ steps) =
      (fun r => (r.1, Step.mapImpl φ ∘ r.2.1, r.2.2)) <$> stepRound Ro₂ D A state steps := by
  simp only [stepRound, map_bind, map_pure, Function.comp_apply, outbox_mapImpl, hadversary,
    delivered_mapImpl]
  refine bind_congr fun x => ?_
  rw [← bind_map_left (fun a => Step.mapImpl φ ∘ a) _ (fun b => pure (x.1, b, x.2)),
    ← sequenceFin_map]
  congr 2
  funext j
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp [Step.mapImpl]
  · simp only [Step.mapImpl]
    split_ifs
    · simp [Step.mapImpl]
    · simp only [hhonest, advance_simulateQ_partyImpl, hmap]
  · simp [Step.mapImpl]

theorem executeRounds_mapImpl_roles (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step hs' C E G α) :
    executeRounds Ro₁ D (A.mapImpl φ) fuel state (Step.mapImpl φ ∘ steps) =
      executeRounds Ro₂ D A fuel state steps := by
  induction fuel generalizing state steps with
  | zero => simp [executeRounds]
  | succ fuel ih =>
    simp only [executeRounds, Function.comp_apply, isDone_mapImpl]
    split_ifs
    · simp
    · rw [stepRound_mapImpl_roles φ hadversary hhonest hmap, bind_map_left]
      exact bind_congr fun r => ih _ _

omit hadversary in
theorem startSteps_mapImpl_roles (program : C.Party → PartyM hs' C E G α) :
    startSteps Ro₁ D (fun i => mapParty φ (program i)) =
      (fun v => Step.mapImpl φ ∘ v) <$> startSteps Ro₂ D program := by
  rw [startSteps, startSteps, ← sequenceFin_map]
  congr 1
  funext i
  split_ifs
  · simp [Step.mapImpl]
  · simp only [mapParty, OptionT.run_mk, advance_simulateQ_partyImpl, hmap, hhonest]

theorem executePhase_mapImpl_roles (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs' C E G α) :
    executePhase Ro₁ D (A.mapImpl φ) fuel state (fun i => mapParty φ (program i)) =
      executePhase Ro₂ D A fuel state program := by
  unfold executePhase
  rw [startSteps_mapImpl_roles φ hhonest hmap, bind_map_left]
  exact bind_congr fun steps => executeRounds_mapImpl_roles φ hadversary hhonest hmap D A fuel
    state steps

omit [LawfulMonad m] hmap in
theorem voteRound_mapImpl_roles (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs') Seed)) :
    voteRound Ro₁ D (A.mapImpl φ) state (fun j => (vote j).map (simulateQ φ)) =
      voteRound Ro₂ D A state vote := by
  simp only [voteRound, hadversary]
  congr 1
  · congr 1
    funext j
    cases vote j with
    | none => rfl
    | some hashed => simp only [Option.map_some]; split_ifs <;> simp [hhonest]

end Roles

/-! ## The programs of the forger under a change of the local oracles -/

section Programs

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}
  {κ : Type} {G : OracleSpec κ}
  (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
  (hash : Hash C (OracleComp (unifSpec + hs')))

theorem mapParty_seedGenWith (i : C.Party) (own : Parts C) :
    mapParty (G := G) φ (seedGenWith (E := E) hash i own) =
      seedGenWith (hash.map (simulateQ φ)) i own := by
  simp only [seedGenWith, mapParty_bind, mapParty_commitRevealEcho, mapParty_pure]

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition)

omit [Field E] [Algebra Bit E] in
theorem simulateQ_evalJob (publicParam : PublicParam) (seeds : C.Term → Seed) (job : Job) :
    simulateQ φ (evalJob hash circuits publicParam seeds job) =
      evalJob (hash.map (simulateQ φ)) circuits publicParam seeds job := by
  simp only [evalJob, simulateQ_bind, simulateQ_pure, mapM_simulateQ,
    Reduction.MapMonad.F_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
  rfl

theorem shiftedBuildingBlocks_mapImpl (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) (ctx : Context C) (k : ℕ) (batch : List Job) :
    (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings ctx k
        batch).mapImpl φ =
      shiftedBuildingBlocks (hash.map (simulateQ φ)) K circuits settings D publicParam seeds
        openings ctx k batch := by
  have h := realRunBuildingBlocks_mapImpl (G := RealSpec) φ hash K (ctx := ctx) settings.mode
  unfold shiftedBuildingBlocks
  rw [← h]
  simp only [RunBuildingBlocks.mapImpl]
  congr 1
  funext v count
  simp only [mapRun_bind, mapRun_lift, mapParty_localStep, mapM_simulateQ, simulateQ_evalJob,
    mapParty_openRep]

section MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] (f : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), f (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), f (x >>= g) = f x >>= fun b => f (g b))
include map_pure map_bind

omit [Field E] [Algebra Bit E] in
theorem bottomOutputWith_map_monad (H : Tsig.Hash C m) (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (randomizer : Randomizer) :
    f (bottomOutputWith H publicParam run held b randomizer) =
      bottomOutputWith (mapHash f H) publicParam (fun js => f (run js)) held b randomizer := by
  simp only [bottomOutputWith, map_bind]
  refine bind_congr fun o => ?_
  rcases o with _ | outputs
  · exact map_pure _
  · simp only [map_bind, Reduction.MapMonad.treeRoot_map_monad f map_pure map_bind]
    refine bind_congr fun root => ?_
    simp only [messageDigest, th_map_monad f map_pure map_bind]
    refine bind_congr fun digest => ?_
    split
    · simp only [map_bind]
      refine bind_congr fun o => ?_
      rcases o with _ | values
      · exact map_pure _
      · simp only [map_bind, heldPath_map_monad f map_pure map_bind,
          layerRoot_map_monad f map_pure map_bind]
        refine bind_congr fun path => bind_congr fun topRoot => ?_
        split <;> exact map_pure _
    · exact map_pure _

end MapMonad

variable (hcoins : ∀ {β : Type} (oa : ProbComp β),
  simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))
include hcoins

theorem mapParty_newBottomWith
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs' C E RealSpec)
    (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (randomizer : Randomizer) :
    mapParty φ (newBottomWith hash K circuits settings buildingBlocks i keys held b randomizer) =
      newBottomWith (hash.map (simulateQ φ)) K circuits settings
        (fun ctx k jobs => (buildingBlocks ctx k jobs).mapImpl φ) i keys held b randomizer := by
  simp only [newBottomWith, mapParty_bind, StateT.run'_eq,
    HashSig.map_monad_map (mapParty φ) (mapParty_pure φ) (mapParty_bind φ), ← run_mapRun,
    bottomOutputWith_map_monad (mapRun φ) (mapRun_pure φ) (mapRun_bind φ), mapHash_ceremonyHash,
    mapRun_ceremonyRun φ hash K hcoins]
  refine bind_congr fun o => ?_
  rcases o with _ | output <;> simp

theorem mapParty_emulatedProgram
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs' C E RealSpec)
    (randomizer : Randomizer) (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    mapParty φ (emulatedProgram hash K circuits settings buildingBlocks randomizer i operator
        tree) =
      emulatedProgram (hash.map (simulateQ φ)) K circuits settings
        (fun ctx k jobs => (buildingBlocks ctx k jobs).mapImpl φ) randomizer i operator tree := by
  cases tree with
  | top =>
    simp only [emulatedProgram]
    split <;> simp [mapParty_newTreeWith φ hash K hcoins]
  | bottom b =>
    simp only [emulatedProgram]
    split <;> simp [mapParty_newBottomWith φ hash K circuits settings hcoins]

end Programs

variable {C : Committee}

/-- The state of the byte forger that a state of the typed forger gives. -/
def tableOf (s : TableState C) : TableState C :=
  { s with
    table := QueryCache.ofFn fun input => match setupQueryOf (C := C) input with
      | some q => s.typed q
      | none => s.table input
    typed := ∅
    log := s.typedLog.map fun entry => (setupBytes entry.1, entry.2)
    typedLog := [] }

theorem tableOf_cacheQuery (s : TableState C) {input : HashInput} {q : SetupQuery C}
    (h : setupQueryOf input = some q) (u : HashOutput) :
    (QueryCache.ofFn fun x => match setupQueryOf (C := C) x with
      | some q' => (s.typed.cacheQuery q u) q'
      | none => s.table x) =
      (QueryCache.ofFn fun x => match setupQueryOf (C := C) x with
        | some q' => s.typed q'
        | none => s.table x).cacheQuery input u := by
  ext x : 1
  by_cases hx : x = input
  · subst hx
    simp [h]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    simp only [QueryCache.ofFn_apply]
    cases hq : setupQueryOf (C := C) x with
    | some q' =>
        have hne : q' ≠ q := fun e => hx (by
          rw [← setupBytes_of_setupQueryOf hq, ← setupBytes_of_setupQueryOf h, e])
        exact QueryCache.cacheQuery_of_ne _ _ hne
    | none => rfl

/-- One call of the typed forger on a routed query is the call of the byte forger, on the
state that `tableOf` gives. -/
theorem streamCall_routeStreams (aes : Aes) (logged : Bool)
    (t : (unifSpec + StreamWorld HashSpec C).Domain) (s : TableState C) :
    Prod.map id tableOf <$>
        (simulateQ ((typedWorld (C := C) aes).streamCall logged) (routeStreams C t)).run s =
      ((byteWorld (C := C) aes).streamCall logged t).run (tableOf s) := by
  rcases t with n | x | x
  · simp [routeStreams, ForgerWorld.streamCall, typedWorld, byteWorld, typedCall, byteCall,
      forwardCall, tableOf]
  · cases hq : setupQueryOf (C := C) x with
    | none =>
        have hn : ¬ ∃ q : SetupQuery C, setupBytes q = x := fun he => by
          unfold setupQueryOf at hq
          simp [he] at hq
        simp [routeStreams, route, hq, liftStreams, ForgerWorld.streamCall, typedWorld, byteWorld,
          typedCall, byteCall, hn, forwardCall, tableOf]
    | some q =>
        have he : ∃ q : SetupQuery C, setupBytes q = x := ⟨q, setupBytes_of_setupQueryOf hq⟩
        simp [routeStreams, route, hq, liftStreams, ForgerWorld.streamCall, typedWorld, byteWorld,
          typedCall, byteCall, he, tableOf, tableCall]
        cases hc : s.typed.toFn q <;> cases logged <;>
          simp [tableOf, tableOf_cacheQuery s hq, setupBytes_of_setupQueryOf hq]
  · simp [routeStreams, ForgerWorld.streamCall, tableOf]

theorem decodeCommit_setupBytes (hn : C.n ≤ 256) (phase : Phase) (i j : C.Party)
    (q : SetupQuery C) :
    decodeCommit phase i j (setupBytes q) = match q with
      | .commit phase' i' j' reveal =>
          if phase' = phase ∧ i' = i ∧ j' = j then some reveal else none
      | _ => none := by
  by_cases h : ∃ reveal, q = .commit phase i j reveal
  · obtain ⟨reveal, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    exact decodeCommit_commitBytes phase i j reveal
  · rw [decodeCommit_eq_none phase i j _ fun reveal e => h ⟨reveal, setupBytes_injective hn e⟩]
    cases q <;> try rfl
    rename_i phase' i' j' reveal
    simp only
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      exact absurd ⟨reveal, rfl⟩ h
    · rfl

theorem extractReveal_tableOf (hn : C.n ≤ 256) (s : TableState C) (phase : Phase)
    (commitment : List Seed) (j i : C.Party) :
    extractReveal (tableOf s) phase commitment j i = extractTypedReveal s phase commitment j i := by
  simp only [extractReveal, extractTypedReveal, tableOf, List.findSome?_map]
  congr 2
  funext entry
  obtain ⟨q, y⟩ := entry
  simp only [Function.comp_apply, decodeCommit_setupBytes hn]
  have hy : seedOfOutput y = HashSig.ofOutputLanes y := read_digestEquiv y
  cases q <;> simp only [hy]
  split_ifs <;> simp_all

theorem ofOutputLanes_append (w0 w1 w2 w3 : UInt64) :
    HashSig.ofOutputLanes (w3.toBitVec ++ w2.toBitVec ++ w1.toBitVec ++ w0.toBitVec) =
      ⟨w0, w1, w2, w3⟩ := by
  simp only [HashSig.ofOutputLanes]
  congr 1 <;> apply UInt64.toBitVec_inj.mp
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self]
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    exact BitVec.extractLsb'_eq_self
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    exact BitVec.extractLsb'_eq_self
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_le (by omega)]
    exact BitVec.extractLsb'_eq_self

theorem ofOutputLanes_outputOfLanes (seed : Seed) :
    HashSig.ofOutputLanes (outputOfLanes seed) = seed :=
  ofOutputLanes_append seed.w0 seed.w1 seed.w2 seed.w3

theorem outputOfSeed_eq_outputOfLanes (seed : Seed) : outputOfSeed seed = outputOfLanes seed := by
  apply digestEquiv.injective
  rw [show digestEquiv (outputOfSeed seed) = seed.bytes from digestEquiv.apply_symm_apply _]
  rw [HashSig.digestEquiv_eq_ofOutput, ← HashSig.bytes_ofOutputLanes,
    ofOutputLanes_outputOfLanes]

theorem writeTable_tableOf (hn : C.n ≤ 256) (s : TableState C) (phase : Phase) (kind : KeyKind)
    (parts : List Seed) (value : Seed) :
    writeTable (tableOf s) phase kind parts value =
      tableOf (writeTyped s phase kind parts value) := by
  have hq : setupQueryOf (C := C) (deriveBytes phase kind parts) =
      some (.derive phase kind parts) :=
    setupQueryOf_setupBytes hn (.derive phase kind parts)
  simp only [writeTable, writeTyped]
  have hcell : (tableOf s).table (deriveBytes phase kind parts) =
      s.typed (.derive phase kind parts) := by
    simp [tableOf, hq]
  rw [hcell]
  split_ifs
  · rfl
  · simp only [tableOf, outputOfSeed_eq_outputOfLanes, tableOf_cacheQuery s hq]

/-! ## The programs of the forger under a change of the lanes calls -/

section Lanes

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

theorem bottomOutputWith_withLanes {m : Type → Type} [Monad m] {T : Tsig.Hash C m}
    {L : Array UInt64 → m Lanes4} (hL : LanesAgree T.lanes L) (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (randomizer : Randomizer) :
    bottomOutputWith { T with lanes := L } publicParam run held b randomizer =
      bottomOutputWith T publicParam run held b randomizer := by
  simp only [bottomOutputWith, treeRoot_withLanes hL, hL.messageDigest_eq, heldPath_withLanes hL,
    hL.layerRoot_eq]

variable {h : Hash C (OracleComp (unifSpec + hs))}
  {L : Array UInt64 → OracleComp (unifSpec + hs) Lanes4}
  [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition)

omit [Field E] [Algebra Bit E] in
theorem evalJob_withLanes : evalJob (h.withLanes L) circuits = evalJob h circuits := rfl

theorem shiftedBuildingBlocks_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) :
    shiftedBuildingBlocks (h.withLanes L) K circuits settings D publicParam seeds openings =
      shiftedBuildingBlocks h K circuits settings D publicParam seeds openings := by
  funext ctx k batch
  simp only [shiftedBuildingBlocks, realRunBuildingBlocks_withLanes, openRep_withLanes,
    evalJob_withLanes]

variable (hL : LanesAgree h.lanes L)
include hL

theorem emulatedProgram_withLanes
    (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs C E RealSpec)
    (randomizer : Randomizer) :
    emulatedProgram (h.withLanes L) K circuits settings buildingBlocks randomizer =
      emulatedProgram h K circuits settings buildingBlocks randomizer := by
  funext i operator tree
  have hc := ceremonyOutput_withLanes (hL.ceremonyHash (E := E) (G := RealSpec))
  have hb := bottomOutputWith_withLanes (hL.ceremonyHash (E := E) (G := RealSpec))
  cases tree <;> simp only [emulatedProgram, newTreeWith, newBottomWith, ceremonyHash_withLanes,
    hc, hb, ceremonyRun_withLanes]

end Lanes

/-! ## Two stateful computations through a map of their states -/

section StateSim

variable {σ ρ : Type} {M : Type → Type} [Monad M] [LawfulMonad M] {f : σ → σ}

variable (f) in
/-- `x` and `y` agree through the map `f` of their states. -/
def StateSim {α : Type} (x y : StateT σ M α) : Prop :=
  ∀ s, Prod.map id f <$> x.run s = y.run (f s)

theorem StateSim.pure {α : Type} (a : α) : StateSim f (pure a : StateT σ M α) (pure a) := by
  intro s
  simp

theorem StateSim.bind {α β : Type} {x y : StateT σ M α} {g g' : α → StateT σ M β}
    (hxy : StateSim f x y) (hg : ∀ a, StateSim f (g a) (g' a)) :
    StateSim f (x >>= g) (y >>= g') := by
  intro s
  simp only [StateT.run_bind, map_bind]
  rw [← hxy s, bind_map_left]
  exact bind_congr fun p => hg p.1 p.2

theorem StateSim.lift {α : Type} (x : M α) :
    StateSim f (StateT.lift x : StateT σ M α) (StateT.lift x) := by
  intro s
  simp

theorem StateSim.map {α β : Type} (g : α → β) {x y : StateT σ M α} (h : StateSim f x y) :
    StateSim f (g <$> x) (g <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => StateSim.pure _

theorem StateSim.get_bind {α : Type} {g g' : σ → StateT σ M α}
    (h : ∀ s, StateSim f (g s) (g' (f s))) :
    StateSim f (get >>= g) (get >>= g') := by
  intro s
  simpa using h s s

theorem StateSim.modify {g g' : σ → σ} (h : ∀ s, f (g s) = g' (f s)) :
    StateSim f (modify g : StateT σ M PUnit) (modify g') := by
  intro s
  simp [h]

theorem StateSim.sequenceFin {α : Type} : ∀ {k : ℕ} {c d : Fin k → StateT σ M α},
    (∀ i, StateSim f (c i) (d i)) →
    StateSim f (OverPermutation.sequenceFin c) (OverPermutation.sequenceFin d)
  | 0, _, _, _ => StateSim.pure _
  | k + 1, c, d, h => by
    simp only [OverPermutation.sequenceFin]
    exact (h 0).bind fun a => (StateSim.sequenceFin (c := fun i : Fin k => c i.succ)
      (d := fun i : Fin k => d i.succ) fun i => h i.succ).bind fun v => StateSim.pure _

theorem StateSim.mapM {α β : Type} {g g' : α → StateT σ M β} (h : ∀ a, StateSim f (g a) (g' a)) :
    ∀ l : List α, StateSim f (l.mapM g) (l.mapM g') := by
  intro l
  unfold List.mapM
  suffices hl : ∀ acc, StateSim f (List.mapM.loop g l acc) (List.mapM.loop g' l acc) from hl []
  induction l with
  | nil => exact fun acc => StateSim.pure _
  | cons a l ih => exact fun acc => (h a).bind fun b => ih (b :: acc)

variable (f) in
/-- `x` and `y` agree through the map `f` of their inner states, for each outer state. -/
def RealSim {α : Type} (x y : StateT ρ (StateT σ M) α) : Prop :=
  ∀ r, StateSim f (x.run r) (y.run r)

theorem RealSim.pure {α : Type} (a : α) :
    RealSim f (pure a : StateT ρ (StateT σ M) α) (pure a) := fun _ => StateSim.pure _

theorem RealSim.bind {α β : Type} {x y : StateT ρ (StateT σ M) α}
    {g g' : α → StateT ρ (StateT σ M) β}
    (hxy : RealSim f x y) (hg : ∀ a, RealSim f (g a) (g' a)) :
    RealSim f (x >>= g) (y >>= g') := fun r => by
  simp only [StateT.run_bind]
  exact (hxy r).bind fun p => hg p.1 p.2

theorem RealSim.lift {α : Type} {x y : StateT σ M α} (h : StateSim f x y) :
    RealSim f (StateT.lift x : StateT ρ (StateT σ M) α) (StateT.lift y) := fun r => by
  simp only [StateT.run_lift]
  exact h.bind fun a => StateSim.pure _

theorem RealSim.map {α β : Type} (g : α → β) {x y : StateT ρ (StateT σ M) α}
    (h : RealSim f x y) : RealSim f (g <$> x) (g <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => RealSim.pure _

theorem RealSim.get : RealSim f (get : StateT ρ (StateT σ M) ρ) get := fun _ => StateSim.pure _

theorem RealSim.set (r' : ρ) : RealSim f (set r' : StateT ρ (StateT σ M) PUnit) (set r') :=
  fun _ => StateSim.pure _

theorem RealSim.modify (g : ρ → ρ) :
    RealSim f (modify g : StateT ρ (StateT σ M) PUnit) (modify g) := fun _ => StateSim.pure _

theorem RealSim.simulateQ {κ₀ : Type} {spec : OracleSpec κ₀}
    {so so' : QueryImpl spec (StateT ρ (StateT σ M))} (h : ∀ t, RealSim f (so t) (so' t)) {α : Type}
    (oa : OracleComp spec α) : RealSim f (simulateQ so oa) (simulateQ so' oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact RealSim.pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact (h t).bind ih

end StateSim

/-! ## The executor with two roles through a map of their states -/

section Executor

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}
  {σ : Type} {M : Type → Type} [Monad M] [LawfulMonad M] {f : σ → σ}
  {Ro₁ Ro₂ : Roles hs (StateT σ M)}
  (hadversary : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
    StateSim f (Ro₁.adversary oa) (Ro₂.adversary oa))
  (hhonest : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
    StateSim f (Ro₁.honest oa) (Ro₂.honest oa))
  (D : C.Coalition) (A : NetAdversary hs C E) {α : Type}

include hadversary hhonest

theorem StateSim.stepRound (state : A.State) (steps : C.Party → Step hs C E G α) :
    StateSim f (stepRound Ro₁ D A state steps) (stepRound Ro₂ D A state steps) := by
  unfold ThresholdLeanXmss.Dkg.stepRound
  refine (hadversary _).bind fun x => ?_
  obtain ⟨state', sent⟩ := x
  refine (StateSim.sequenceFin fun j => ?_).bind fun _ => StateSim.pure _
  rcases steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · exact StateSim.pure _
  · dsimp only
    split_ifs
    · exact StateSim.pure _
    · exact hhonest _
  · exact StateSim.pure _

theorem StateSim.executeRounds (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α) :
    StateSim f (executeRounds Ro₁ D A fuel state steps)
      (executeRounds Ro₂ D A fuel state steps) := by
  induction fuel generalizing state steps with
  | zero => exact StateSim.pure _
  | succ fuel ih =>
    simp only [ThresholdLeanXmss.Dkg.executeRounds]
    split_ifs
    · exact StateSim.pure _
    · exact (StateSim.stepRound hadversary hhonest D A state steps).bind fun r => ih _ _

omit hadversary in
theorem StateSim.startSteps (program : C.Party → PartyM hs C E G α) :
    StateSim f (startSteps Ro₁ D program) (startSteps Ro₂ D program) := by
  unfold ThresholdLeanXmss.Dkg.startSteps
  refine StateSim.sequenceFin fun i => ?_
  split_ifs
  · exact StateSim.pure _
  · exact hhonest _

theorem StateSim.executePhase (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs C E G α) :
    StateSim f (executePhase Ro₁ D A fuel state program)
      (executePhase Ro₂ D A fuel state program) :=
  (StateSim.startSteps hhonest D program).bind fun steps =>
    StateSim.executeRounds hadversary hhonest D A fuel state steps

theorem StateSim.voteRound (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    StateSim f (voteRound Ro₁ D A state vote) (voteRound Ro₂ D A state vote) := by
  unfold ThresholdLeanXmss.Dkg.voteRound
  refine (StateSim.sequenceFin fun j => ?_).bind fun honest =>
    (hadversary _).bind fun x => StateSim.pure _
  cases vote j with
  | none => exact StateSim.pure _
  | some hashed =>
    dsimp only
    split_ifs
    · exact StateSim.pure _
    · exact hhonest _

end Executor

/-! ## Two worlds of the forger through a map of the state -/

section Worlds

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

theorem foldl_comm {α β : Type} (f : α → α) {g₁ g₂ : α → β → α}
    (h : ∀ x y, f (g₁ x y) = g₂ (f x) y) (l : List β) (init : α) :
    f (l.foldl g₁ init) = l.foldl g₂ (f init) :=
  (List.foldl_hom f fun x y => (h x y).symm).symm

/-- Two worlds of the forger with the same hash calls, whose calls, reads and writes agree through
the map `f` of the state. -/
structure WorldSim (f : TableState C → TableState C) (w₁ w₂ : ForgerWorld hs C) : Prop where
  hash : w₁.hash = w₂.hash
  call : ∀ logged t, StateSim f (w₁.call logged t) (w₂.call logged t)
  streamCall : ∀ logged t, StateSim f (w₁.streamCall logged t) (w₂.streamCall logged t)
  extract : ∀ s phase commitment j i,
    w₁.extract s phase commitment j i = w₂.extract (f s) phase commitment j i
  write : ∀ s phase kind parts value,
    f (w₁.writeDerived s phase kind parts value) = w₂.writeDerived (f s) phase kind parts value

variable {f : TableState C → TableState C} {w₁ w₂ : ForgerWorld hs C} (h : WorldSim f w₁ w₂)
include h

theorem WorldSim.adversary {β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) β) :
    StateSim f (w₁.roles.adversary oa) (w₂.roles.adversary oa) := fun s =>
  map_run_simulateQ_eq_of_query_map_eq _ _ f (fun t s => h.streamCall true t s) oa s

theorem WorldSim.honest {β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) β) :
    StateSim f (w₁.roles.honest oa) (w₂.roles.honest oa) := fun s =>
  map_run_simulateQ_eq_of_query_map_eq _ _ f (fun t s => h.streamCall false t s) oa s

theorem WorldSim.programKeys (D : C.Coalition) (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (high : Seed) (view : C.Party → C.Party → Parts C)
    (s : TableState C) :
    f (programKeys w₁ D publicParam corrupt high view s) =
      programKeys w₂ D publicParam corrupt high view (f s) := by
  simp only [ThresholdLeanXmss.Dkg.programKeys]
  rw [foldl_comm f (fun x j => ?_), foldl_comm f (fun x T => ?_), h.write]
  · split <;> simp only [h.write]
  · rw [foldl_comm f (fun y i => ?_)]
    split_ifs <;> simp only [h.write]

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)

omit h in
theorem RealSim.emulatedRuns {σ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    {g : σ → σ} {Ro₁ Ro₂ : Roles (StreamWorld hs C) (StateT σ M)}
    (hadversary : ∀ {β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) β),
      StateSim g (Ro₁.adversary oa) (Ro₂.adversary oa))
    (hhonest : ∀ {β : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) β),
      StateSim g (Ro₁.honest oa) (Ro₂.honest oa))
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (A : NetAdversary (StreamWorld hs C) C E) (openings : List (List (List Bit)))
    (randomizer : Randomizer) (tree : Tree) (count : ℕ) :
    RealSim g
      (emulatedRuns hash K circuits settings D Ro₁ runLimit A openings randomizer tree count)
      (emulatedRuns hash K circuits settings D Ro₂ runLimit A openings randomizer tree count) := by
  induction count with
  | zero => exact RealSim.pure _
  | succ count ih =>
    simp only [ThresholdLeanXmss.Dkg.emulatedRuns]
    refine RealSim.get.bind fun s => ?_
    split_ifs
    · refine RealSim.bind ?_ fun _ => ih
      unfold emulatedRun
      refine RealSim.get.bind fun s => ?_
      refine (RealSim.lift (StateSim.executePhase hadversary hhonest D A _ _ _)).bind fun x => ?_
      obtain ⟨state, outputs⟩ := x
      refine (RealSim.lift (StateSim.voteRound hadversary hhonest D A _ _)).bind fun y => ?_
      obtain ⟨state', ok⟩ := y
      exact RealSim.set _
    · exact RealSim.pure _

omit [Field E] [Algebra Bit E] in
theorem WorldSim.seedGenEmulation (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld hs C) C E)
    (state : A.State) :
    StateSim f (seedGenEmulation w₁ D publicParam corrupt A state)
      (seedGenEmulation w₂ D publicParam corrupt A state) := by
  unfold ThresholdLeanXmss.Dkg.seedGenEmulation ForgerWorld.emulatedHash
  rw [h.hash]
  refine (h.honest _).bind fun parts => ?_
  refine (StateSim.startSteps h.honest D _).bind fun steps => ?_
  refine (StateSim.stepRound h.adversary h.honest D A _ _).bind fun x => ?_
  obtain ⟨state', steps', sent⟩ := x
  refine StateSim.get_bind fun s => ?_
  simp only [h.extract]
  refine (h.honest _).bind fun high => ?_
  refine (StateSim.modify fun s => h.programKeys D _ _ _ _ s).bind fun _ => ?_
  exact StateSim.executeRounds h.adversary h.honest D A _ _ _

theorem WorldSim.setupPhase (A : NetAdversary (StreamWorld hs C) C E) (out : Tsig.PublicOutput)
    (corrupt : C.Party → Option (Tsig.Keys C)) :
    StateSim f (setupPhase w₁ D K circuits settings runLimit A out corrupt)
      (setupPhase w₂ D K circuits settings runLimit A out corrupt) := by
  unfold ThresholdLeanXmss.Dkg.setupPhase
  refine (h.adversary _).bind fun state => ?_
  refine (h.seedGenEmulation D _ _ A state).bind fun x => ?_
  obtain ⟨state', keys⟩ := x
  unfold ForgerWorld.emulatedHash
  rw [h.hash]
  refine (StateSim.voteRound h.adversary h.honest D A _ _).bind fun y => ?_
  obtain ⟨state'', ok⟩ := y
  exact StateSim.map _ (RealSim.emulatedRuns K circuits settings D runLimit h.adversary h.honest
    _ A _ _ _ _ _)

omit h in
theorem StateSim.liftSetup {α : Type} {x y : SetupM C α} (hxy : StateSim f x y) :
    StateSim f (liftSetup x) (liftSetup y) := fun s => by
  change Prod.map id f <$> simulateQ toForger (x.run s) = simulateQ toForger (y.run (f s))
  rw [← hxy s, simulateQ_map]

omit h in
theorem RealSim.liftRuns {σ : Type} {x y : RealM C σ (SetupM C) Unit} (hxy : RealSim f x y) :
    RealSim f (liftRuns x) (liftRuns y) := fun r => StateSim.liftSetup (hxy r)

theorem WorldSim.emulatedTreeRequest (A : NetAdversary (StreamWorld hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    RealSim f (emulatedTreeRequest w₁ D K circuits settings runLimit A b)
      (emulatedTreeRequest w₂ D K circuits settings runLimit A b) := by
  unfold ThresholdLeanXmss.Dkg.emulatedTreeRequest ForgerWorld.emulatedHash operatorCall
  rw [h.hash]
  refine (RealSim.lift (StateSim.lift _)).bind fun dealt => ?_
  rcases dealt with _ | ⟨tree, ρ⟩
  · dsimp only
    refine RealSim.get.bind fun s => ?_
    cases heldBottom D s.operators b <;> exact RealSim.pure _
  · dsimp only
    refine (RealSim.liftRuns (RealSim.emulatedRuns K circuits settings D runLimit h.adversary
      h.honest _ A _ _ _ _)).bind fun _ => ?_
    refine RealSim.get.bind fun s => ?_
    cases heldBottom D s.operators b <;> exact RealSim.pure _

omit h in
theorem RealSim.emulatedSignRequest {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    RealSim f (emulatedSignRequest (σ := σ) i leafIndex request)
      (emulatedSignRequest i leafIndex request) := by
  unfold ThresholdLeanXmss.Dkg.emulatedSignRequest operatorCall
  refine (RealSim.modify _).bind fun _ => RealSim.get.bind fun s => ?_
  split
  · exact RealSim.lift (StateSim.lift _)
  · exact RealSim.pure _

theorem WorldSim.forgeOracles (A : NetAdversary (StreamWorld hs C) C E)
    (t : ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)).Domain) :
    RealSim f (forgeOracles w₁ D K circuits settings runLimit A t)
      (forgeOracles w₂ D K circuits settings runLimit A t) := by
  rcases t with t | ((i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩) |
    (_ | state))
  · exact RealSim.lift (StateSim.liftSetup (h.call true t))
  · exact RealSim.pure _
  · exact h.emulatedTreeRequest K circuits settings D runLimit A b
  · exact RealSim.emulatedSignRequest i leafIndex _
  · exact RealSim.emulatedSignRequest i leafIndex _
  · exact RealSim.map _ RealSim.get
  · exact RealSim.modify _

omit h [Field E] [Algebra Bit E] in
theorem StateSim.corruptPhase :
    StateSim f (corruptPhase (C := C) D) (corruptPhase D) := by
  unfold ThresholdLeanXmss.Dkg.corruptPhase
  refine StateSim.bind ?_ fun _ => ?_
  · refine StateSim.mapM (fun i => ?_) _
    by_cases hi : i ∈ D.1 <;> simp only [hi, ↓reduceIte]
    · exact StateSim.lift (M := OracleComp (ForgerSpec C)) _
    · exact StateSim.pure (M := OracleComp (ForgerSpec C)) _
  · exact StateSim.pure _

/-- Two worlds that agree through a map of the state that keeps the empty state give the same
forger. -/
theorem WorldSim.reductionIn (hinit : f ⟨∅, ∅, ∅, [], []⟩ = ⟨∅, ∅, ∅, [], []⟩)
    (A : Adversary hs C E) :
    reductionIn w₁ D K circuits settings runLimit A =
      reductionIn w₂ D K circuits settings runLimit A := by
  unfold ThresholdLeanXmss.Dkg.reductionIn
  congr 1
  funext out
  have hsim := (StateSim.corruptPhase (f := f) D).bind fun corrupt =>
    (StateSim.liftSetup (h.setupPhase K circuits settings D runLimit A.liftStreams.net out
      corrupt)).bind fun s => (show StateSim f (match topHolder D s with
        | none => pure idleForgery
        | some _ => (simulateQ (ThresholdLeanXmss.Dkg.forgeOracles w₁ D K circuits settings runLimit
            A.liftStreams.net) (A.forge out)).run' s)
        (match topHolder D s with
        | none => pure idleForgery
        | some _ => (simulateQ (ThresholdLeanXmss.Dkg.forgeOracles w₂ D K circuits settings runLimit
            A.liftStreams.net) (A.forge out)).run' s) from by
      split
      · exact StateSim.pure _
      · simp only [StateT.run'_eq]
        exact StateSim.map _ (RealSim.simulateQ
          (h.forgeOracles K circuits settings D runLimit A.liftStreams.net) _ s))
  have h₀ := hsim ⟨∅, ∅, ∅, [], []⟩
  rw [hinit] at h₀
  have h₁ := congrArg (fun z => Prod.fst <$> z) h₀
  simp only [Functor.map_map] at h₁
  exact h₁

end Worlds

/-! ## The routed typed world -/

section Routed

variable {C : Committee}

/-- The world of the typed forger seen from a byte adversary.
Each call goes through `route` to the typed world. -/
def routedWorld (aes : Aes) : ForgerWorld HashSpec C :=
  ⟨romHash C aes, fun logged t => simulateQ ((typedWorld (C := C) aes).call logged) (route C t),
    extractTypedReveal, writeTyped⟩

theorem streamCall_routedWorld (aes : Aes) (logged : Bool) :
    (routedWorld (C := C) aes).streamCall logged =
      (typedWorld (C := C) aes).streamCall logged ∘ₛ routeStreams C := by
  funext t
  rcases t with n | x | x
  · simp [ForgerWorld.streamCall, routedWorld, route, routeStreams, QueryImpl.apply_compose]
  · cases hq : setupQueryOf (C := C) x <;>
      simp [ForgerWorld.streamCall, routedWorld, route, routeStreams, liftStreams,
        QueryImpl.apply_compose, hq]
  · simp [ForgerWorld.streamCall, routeStreams, QueryImpl.apply_compose]

theorem tableOf_empty : tableOf (C := C) ⟨∅, ∅, ∅, [], []⟩ = ⟨∅, ∅, ∅, [], []⟩ := by
  simp only [tableOf, List.map_nil, TableState.mk.injEq, and_true]
  ext x : 1
  simp only [QueryCache.ofFn_apply]
  split <;> rfl

theorem worldSim_routedWorld (hn : C.n ≤ 256) (aes : Aes) :
    WorldSim tableOf (routedWorld (C := C) aes) (byteWorld aes) := by
  have hstream : ∀ logged t, StateSim tableOf ((routedWorld (C := C) aes).streamCall logged t)
      ((byteWorld aes).streamCall logged t) := fun logged t s => by
    rw [streamCall_routedWorld, QueryImpl.apply_compose]
    exact streamCall_routeStreams aes logged t s
  refine ⟨rfl, fun logged t => ?_, hstream, fun s phase commitment j i =>
    (extractReveal_tableOf hn s phase commitment j i).symm, fun s phase kind parts value =>
    (writeTable_tableOf hn s phase kind parts value).symm⟩
  rcases t with n | x
  · exact hstream logged (.inl n)
  · exact hstream logged (.inr (.inl x))

end Routed

/-! ## The typed forger of a routed adversary -/

section Typed

variable {C : Committee} {E : Type} (aes : Aes)

theorem routedWorld_adversary {β : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    (routedWorld (C := C) aes).roles.adversary oa =
      (typedWorld aes).roles.adversary (simulateQ (routeStreams C) oa) := by
  simp only [ForgerWorld.roles]
  rw [streamCall_routedWorld, QueryImpl.simulateQ_compose]

theorem routedWorld_honest {β : Type} (oa : OracleComp (unifSpec + StreamWorld HashSpec C) β) :
    (routedWorld (C := C) aes).roles.honest oa =
      (typedWorld aes).roles.honest (simulateQ (routeStreams C) oa) := by
  simp only [ForgerWorld.roles]
  rw [streamCall_routedWorld, QueryImpl.simulateQ_compose]

theorem typedWorld_honest_map {β γ : Type} (g : β → γ)
    (oa : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) β) :
    (typedWorld (C := C) aes).roles.honest (g <$> oa) =
      g <$> (typedWorld aes).roles.honest oa := by
  simp only [ForgerWorld.roles, simulateQ_map]

variable {aes} (hn : C.n ≤ 256) (D : C.Coalition)
include hn

theorem map_hiddenHash_romHash :
    (hiddenHash (romHash C aes) D).map (simulateQ (routeStreams C)) =
      (hiddenHash (typedHash C aes) D).withLanes fun input =>
        liftStreams (simulateQ (route C) ((romHash C aes).lanes input)) := by
  rw [map_hiddenHash_routeStreams, map_romHash C hn, hiddenHash_withLanes]

omit hn in
theorem lanesAgree_hiddenHash :
    LanesAgree (hiddenHash (typedHash C aes) D).lanes fun input =>
      liftStreams (C := C) (simulateQ (route C) ((romHash C aes).lanes input)) :=
  (lanesAgree_route aes).liftStreams

theorem seedGenWith_routed (i : C.Party) (own : Parts C) :
    seedGenWith (G := RealSpec) (E := E) (hiddenHash (typedHash C aes) D) i own =
      mapParty (routeStreams C) (seedGenWith (hiddenHash (romHash C aes) D) i own) := by
  rw [mapParty_seedGenWith, map_hiddenHash_romHash hn]
  rfl

theorem treeVote_routed (tree : Tree) (output : Option TreeOutput) :
    output.bind (treeVote (hiddenHash (typedHash C aes) D) tree) =
      (output.bind (treeVote (hiddenHash (romHash C aes) D) tree)).map
        (simulateQ (routeStreams C)) := by
  rw [map_bind_treeVote, map_hiddenHash_romHash hn]
  rfl

theorem voteSeed_routed (publicParam : PublicParam) (keys : Option (Tsig.Keys C)) :
    keys.map (fun _ => (hiddenHash (typedHash C aes) D).voteSeed publicParam) =
      (keys.map fun _ => (hiddenHash (romHash C aes) D).voteSeed publicParam).map
        (simulateQ (routeStreams C)) := by
  rw [Option.map_map]
  congr 1
  funext _
  change _ = ((hiddenHash (romHash C aes) D).map (simulateQ (routeStreams C))).voteSeed publicParam
  rw [map_hiddenHash_romHash hn]
  rfl

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

theorem emulatedProgram_routed (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) (randomizer : Randomizer) (i : C.Party)
    (operator : OperatorState C) (tree : Tree) :
    emulatedProgram (hiddenHash (typedHash C aes) D) K circuits settings
        (shiftedBuildingBlocks (hiddenHash (typedHash C aes) D) K circuits settings D publicParam
          seeds openings) randomizer i operator tree =
      mapParty (routeStreams C) (emulatedProgram (hiddenHash (romHash C aes) D) K circuits
        settings (shiftedBuildingBlocks (hiddenHash (romHash C aes) D) K circuits settings D
          publicParam seeds openings) randomizer i operator tree) := by
  rw [mapParty_emulatedProgram _ _ K circuits settings simulateQ_routeStreams_liftComp]
  simp only [shiftedBuildingBlocks_mapImpl]
  rw [map_hiddenHash_romHash hn, emulatedProgram_withLanes K circuits settings
    (lanesAgree_hiddenHash D), shiftedBuildingBlocks_withLanes]

theorem emulatedRuns_routed (A : NetAdversary (StreamWorld HashSpec C) C E)
    (openings : List (List (List Bit))) (randomizer : Randomizer) (tree : Tree) (count : ℕ) :
    emulatedRuns (hiddenHash (typedHash C aes) D) K circuits settings D (typedWorld aes).roles
        runLimit (A.mapImpl (routeStreams C)) openings randomizer tree count =
      emulatedRuns (hiddenHash (romHash C aes) D) K circuits settings D (routedWorld aes).roles
        runLimit A openings randomizer tree count := by
  have hrun : emulatedRun (hiddenHash (typedHash C aes) D) K circuits settings D
      (typedWorld aes).roles (A.mapImpl (routeStreams C)) openings randomizer tree =
      emulatedRun (hiddenHash (romHash C aes) D) K circuits settings D (routedWorld aes).roles A
        openings randomizer tree := by
    unfold emulatedRun
    simp only [emulatedProgram_routed hn D K circuits settings,
      executePhase_mapImpl_roles (routeStreams C) (routedWorld_adversary aes)
        (routedWorld_honest aes) (typedWorld_honest_map aes) D A,
      treeVote_routed hn D, voteRound_mapImpl_roles (routeStreams C) (routedWorld_adversary aes)
        (routedWorld_honest aes) D A]
  induction count with
  | zero => rfl
  | succ count ih => simp only [emulatedRuns, hrun, ih]

omit [Field E] [Algebra Bit E] in
theorem seedGenEmulation_routed (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (state : A.State) :
    seedGenEmulation (typedWorld aes) D publicParam corrupt (A.mapImpl (routeStreams C)) state =
      seedGenEmulation (routedWorld aes) D publicParam corrupt A state := by
  unfold seedGenEmulation ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (routedWorld (C := C) aes).hash = romHash C aes from rfl]
  simp only [routedWorld_honest aes, simulateQ_routeStreams_liftComp, seedGenWith_routed hn D,
    startSteps_mapImpl_roles (routeStreams C) (routedWorld_honest aes)
      (typedWorld_honest_map aes), bind_map_left,
    stepRound_mapImpl_roles (routeStreams C) (routedWorld_adversary aes) (routedWorld_honest aes)
      (typedWorld_honest_map aes),
    executeRounds_mapImpl_roles (routeStreams C) (routedWorld_adversary aes)
      (routedWorld_honest aes) (typedWorld_honest_map aes)]
  rfl

theorem setupPhase_routed (A : NetAdversary (StreamWorld HashSpec C) C E)
    (out : Tsig.PublicOutput) (corrupt : C.Party → Option (Tsig.Keys C)) :
    setupPhase (typedWorld aes) D K circuits settings runLimit (A.mapImpl (routeStreams C)) out
        corrupt =
      setupPhase (routedWorld aes) D K circuits settings runLimit A out corrupt := by
  unfold setupPhase ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (routedWorld (C := C) aes).hash = romHash C aes from rfl]
  simp only [routedWorld_adversary aes, seedGenEmulation_routed hn D, voteSeed_routed hn D,
    voteRound_mapImpl_roles (routeStreams C) (routedWorld_adversary aes) (routedWorld_honest aes)
      D A, emulatedRuns_routed hn D K circuits settings runLimit]

theorem emulatedTreeRequest_routed (A : NetAdversary (StreamWorld HashSpec C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    emulatedTreeRequest (typedWorld aes) D K circuits settings runLimit
        (A.mapImpl (routeStreams C)) b =
      emulatedTreeRequest (routedWorld aes) D K circuits settings runLimit A b := by
  unfold emulatedTreeRequest ForgerWorld.emulatedHash
  rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl,
    show (routedWorld (C := C) aes).hash = romHash C aes from rfl]
  simp only [emulatedRuns_routed hn D K circuits settings runLimit]

omit hn in
theorem liftSetup_pure {α : Type} (a : α) : liftSetup (C := C) (pure a : SetupM C α) = pure a := by
  apply StateT.ext
  intro s
  simp [liftSetup]

omit hn in
theorem liftSetup_bind {α β : Type} (x : SetupM C α) (g : α → SetupM C β) :
    liftSetup (x >>= g) = liftSetup x >>= fun a => liftSetup (g a) := by
  apply StateT.ext
  intro s
  simp [liftSetup, StateT.run_bind, simulateQ_bind]

omit hn in
theorem lift_liftSetup_bind {σ α β : Type} (x : SetupM C α) (g : α → SetupM C β) :
    (StateT.lift (liftSetup (x >>= g)) : RealM C σ (TableM C) β) =
      StateT.lift (liftSetup x) >>= fun a => StateT.lift (liftSetup (g a)) := by
  apply StateT.ext
  intro s
  simp [liftSetup_bind, StateT.run_bind, StateT.run_lift]

omit hn in
theorem simulateQ_forgeOracles_liftComp {ι : Type} {hs : OracleSpec ι} (w : ForgerWorld hs C)
    (A : NetAdversary (StreamWorld hs C) C E) {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (forgeOracles w D K circuits settings runLimit A)
        (liftComp oa ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State))) =
      StateT.lift (liftSetup (simulateQ (w.call true) oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [liftComp_pure, simulateQ_pure, liftSetup_pure]
    apply StateT.ext
    intro s
    simp [StateT.run_lift]
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, simulateQ_bind,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, ih, lift_liftSetup_bind]
    have hq : (liftM (OracleSpec.query t) :
        OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)) _) =
        OracleComp.lift (OracleSpec.query
          (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)) (.inl t)) := by
      rcases t with n | x <;> rfl
    rw [hq, simulateQ_lift_query]
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rfl

theorem simulateQ_forgeOracles_routed (A : NetAdversary (StreamWorld HashSpec C) C E) {α : Type}
    (oa : OracleComp ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + StateSpec A.State)) α) :
    simulateQ (forgeOracles (typedWorld aes) D K circuits settings runLimit
        (A.mapImpl (routeStreams C))) (simulateQ (forgeMap (route C) A.State) oa) =
      simulateQ (forgeOracles (routedWorld aes) D K circuits settings runLimit A) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rw [QueryImpl.apply_compose]
  rcases t with t | request | _ | state <;> simp only [forgeMap]
  · rw [simulateQ_forgeOracles_liftComp]
    unfold forgeOracles routedWorld
    rfl
  · rw [simulateQ_lift_query]
    rcases request with i | b | _ | _ <;> unfold forgeOracles
    · rfl
    · exact emulatedTreeRequest_routed hn D K circuits settings runLimit A b
    · rfl
    · rfl
  · rw [simulateQ_lift_query]
    unfold forgeOracles
    rfl
  · rw [simulateQ_lift_query]
    unfold forgeOracles
    rfl

/-- The typed forger of the routed adversary is the forger in the routed world. -/
theorem typedReduction_toTyped (A : Adversary HashSpec C E) :
    typedReduction D K circuits settings runLimit aes A.toTyped =
      reductionIn (routedWorld aes) D K circuits settings runLimit A := by
  obtain ⟨⟨S, start, round⟩, forge⟩ := A
  have hnet : ∀ (start₁ : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) S)
      (round₁ : S → (C.Party → C.Party → Option (Msg E)) →
        OracleComp (unifSpec + StreamWorld (DkgSpec C) C)
          (S × (C.Party → C.Party → Option (Msg E)))),
      start₁ = simulateQ (routeStreams C) (liftStreams start) →
      (∀ st sent, round₁ st sent = simulateQ (routeStreams C) (liftStreams (round st sent))) →
      (∀ out corrupt, setupPhase (typedWorld aes) D K circuits settings runLimit
          ⟨S, start₁, round₁⟩ out corrupt =
        setupPhase (routedWorld aes) D K circuits settings runLimit
          ⟨S, liftStreams start, fun st sent => liftStreams (round st sent)⟩ out corrupt) ∧
      ∀ {α : Type}
        (oa : OracleComp ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + StateSpec S)) α),
        simulateQ (forgeOracles (typedWorld aes) D K circuits settings runLimit
            ⟨S, start₁, round₁⟩) (simulateQ (forgeMap (route C) S) oa) =
          simulateQ (forgeOracles (routedWorld aes) D K circuits settings runLimit
            ⟨S, liftStreams start, fun st sent => liftStreams (round st sent)⟩) oa := by
    intro start₁ round₁ h₁ h₂
    subst h₁
    obtain rfl : round₁ = fun st sent => simulateQ (routeStreams C) (liftStreams (round st sent)) :=
      funext fun st => funext fun sent => h₂ st sent
    exact ⟨setupPhase_routed hn D K circuits settings runLimit
      ⟨S, liftStreams start, fun st sent => liftStreams (round st sent)⟩,
      fun oa => simulateQ_forgeOracles_routed hn D K circuits settings runLimit
        ⟨S, liftStreams start, fun st sent => liftStreams (round st sent)⟩ oa⟩
  obtain ⟨hsetup, hforge⟩ := hnet _ _ (simulateQ_routeStreams_liftStreams start).symm
    fun st sent => (simulateQ_routeStreams_liftStreams _).symm
  dsimp only [typedReduction, reductionIn, Adversary.liftStreams, Adversary.toTyped,
    Adversary.mapImpl, NetAdversary.mapImpl]
  congr 1
  funext out
  congr 1
  refine bind_congr fun corrupt => ?_
  refine (congrArg (fun x => liftSetup x >>= _) (hsetup out corrupt)).trans ?_
  refine bind_congr fun st => ?_
  split
  · rfl
  · exact congrArg (fun x => StateT.run' x st) (hforge (forge out))

end Typed

/-! ## The forger and the security claim at the byte world -/

section Claims

variable {C : Committee} {E : Type} [Field E] [Fintype E] [Algebra Bit E]
  {aes : Aes} {K : Constants C E} {circuits : Circuits} {settings : Settings} {runLimit : ℕ}

omit [Fintype E] in
/-- The forger of the byte world for an adversary is the forger of the typed world for the routed
adversary. -/
theorem forgerRoutes : ForgerRoutes aes K circuits settings runLimit := fun hn D A =>
  (((worldSim_routedWorld hn aes).reductionIn K circuits settings D runLimit tableOf_empty
    A).symm.trans (typedReduction_toTyped hn D K circuits settings runLimit A).symm)

variable (Th : HashInput → HashOutput)

/-- `dkgSecurityPreservation` at the byte world follows from the claim at the typed world, with the
same hop. -/
theorem dkgSecurityPreservation_of_typed (SharedStep : (Tree → ℕ → ℝ) → Prop)
    (htyped : TypedSecurityPreservationStatement aes Th K circuits settings runLimit SharedStep) :
    DkgSecurityPreservationStatement aes Th K circuits settings runLimit SharedStep := by
  intro hcircuits
  obtain ⟨hjoint, hrest⟩ := htyped hcircuits
  have hred : C.n ≤ 32 → ∀ (D : C.Coalition) (A : Adversary HashSpec C E),
      reductionIn (byteWorld aes) D K circuits settings runLimit A =
        reductionIn (typedWorld aes) D K circuits settings runLimit A.toTyped := fun hn =>
    forgerRoutes (by omega)
  refine ⟨fun hn hbatch D A q hq out => ?_, fun hn hbatch D A => ?_⟩
  · rw [hred hn]
    exact hjoint hn hbatch D A.toTyped q (hq.toTyped circuits settings runLimit) out
  · obtain ⟨hhash, hrequest, hwin⟩ := hrest hn hbatch D A.toTyped
    refine ⟨fun q hq out => ?_, fun r hr out => ?_, fun hstep q hq => ?_⟩
    · rw [hred hn]
      exact hhash q (hq.toTyped circuits settings runLimit) out
    · rw [hred hn]
      exact hrequest r hr.toTyped out
    · have h := hwin hstep q (hq.toTyped circuits settings runLimit)
      obtain ⟨hplain, hstream⟩ := gameRoutes gameLanesCongr (by omega) D A
      rw [show (typedWorld (C := C) aes).hash = typedHash C aes from rfl] at h
      rw [hplain, accepts_route, ← hred hn] at h
      unfold streamAdvantage at h ⊢
      beta_reduce at h ⊢
      rw [hstream, prgReduction_routeStreams] at h
      exact h

end Claims

end ThresholdLeanXmss.Dkg
