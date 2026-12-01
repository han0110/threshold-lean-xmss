module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation
public import ThresholdLeanXmssDkg.Proofs.Correctness
public import ThresholdLeanXmssDkg.Proofs.Completeness
public import EthLib.Cryptography.Proofs.HashSig.Permutation
public import ThresholdLeanXmssDkg.Proofs.Transport.Lanes

/-!
# Proofs: from the typed setup oracle to the byte oracle

A byte query at `setupBytes q` goes to the typed cell of `q`, and each other byte query goes to the
byte oracle.
The lazy typed world of a routed computation is the lazy byte world of the computation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 Lanes2 digestEquiv lanesBytes)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}

/-! ## The route of a byte query -/

/-- The setup input with the bytes `input`, if there is one. -/
def setupQueryOf (input : HashInput) : Option (SetupQuery C) :=
  open Classical in if h : ∃ q : SetupQuery C, setupBytes q = input then some h.choose else none

theorem setupBytes_of_setupQueryOf {input : HashInput} {q : SetupQuery C}
    (h : setupQueryOf input = some q) : setupBytes q = input := by
  unfold setupQueryOf at h
  split_ifs at h with hq
  cases h
  exact hq.choose_spec

theorem setupQueryOf_setupBytes (hn : C.n ≤ 256) (q : SetupQuery C) :
    setupQueryOf (setupBytes q) = some q := by
  have hq : ∃ q' : SetupQuery C, setupBytes q' = setupBytes q := ⟨q, rfl⟩
  unfold setupQueryOf
  simp only [hq, ↓reduceDIte]
  exact congrArg some (setupBytes_injective hn hq.choose_spec)

theorem setupQueryOf_eq_none {input : HashInput} (h : ∀ q : SetupQuery C, setupBytes q ≠ input) :
    setupQueryOf (C := C) input = none := by
  have hq : ¬ ∃ q : SetupQuery C, setupBytes q = input := fun ⟨q, hq⟩ => h q hq
  unfold setupQueryOf
  simp only [hq, ↓reduceDIte]

variable (C) in
/-- A byte query at `setupBytes q` goes to the typed cell of `q`.
Each other query goes to the coins or to the byte oracle. -/
def route : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + DkgSpec C)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + DkgSpec C) (.inl n)
  | .inr input => match setupQueryOf (C := C) input with
    | some q => query (spec := unifSpec + DkgSpec C) (.inr (.inr q))
    | none => query (spec := unifSpec + DkgSpec C) (.inr (.inl input))

/-- The adversary of the byte world in the typed world. -/
abbrev Adversary.toTyped (A : Adversary HashSpec C E) : Adversary (DkgSpec C) C E :=
  A.mapImpl (route C)

theorem simulateQ_route_liftComp {β : Type} (oa : ProbComp β) :
    simulateQ (route C) (liftComp oa (unifSpec + HashSpec)) =
      liftComp oa (unifSpec + DkgSpec C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

/-! ## The law of the routed world -/

variable (C) in
/-- The byte table that a typed table gives.
At the bytes of a setup input it is the typed cell, and elsewhere the byte cell. -/
def byteTable (cache : (DkgSpec C).QueryCache) : HashSpec.QueryCache :=
  QueryCache.ofFn fun input => match setupQueryOf (C := C) input with
    | some q => cache (.inr q)
    | none => cache (.inl input)

theorem byteTable_cacheQuery_inr (cache : (DkgSpec C).QueryCache) {input : HashInput}
    {q : SetupQuery C} (h : setupQueryOf input = some q) (u : HashOutput) :
    byteTable C (cache.cacheQuery (.inr q) u) = (byteTable C cache).cacheQuery input u := by
  ext x : 1
  by_cases hx : x = input
  · subst hx
    simp [byteTable, h]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    simp only [byteTable, QueryCache.ofFn_apply]
    cases hq : setupQueryOf (C := C) x with
    | some q' =>
        have hne : q' ≠ q := fun e => hx (by
          rw [← setupBytes_of_setupQueryOf hq, ← setupBytes_of_setupQueryOf h, e])
        exact QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)
    | none => exact QueryCache.cacheQuery_of_ne _ _ (by simp)

theorem byteTable_cacheQuery_inl (cache : (DkgSpec C).QueryCache) {input : HashInput}
    (h : setupQueryOf (C := C) input = none) (u : HashOutput) :
    byteTable C (cache.cacheQuery (.inl input) u) = (byteTable C cache).cacheQuery input u := by
  ext x : 1
  by_cases hx : x = input
  · subst hx
    simp [byteTable, h]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    simp only [byteTable, QueryCache.ofFn_apply]
    cases setupQueryOf (C := C) x with
    | some q' => exact QueryCache.cacheQuery_of_ne _ _ (by simp)
    | none => exact QueryCache.cacheQuery_of_ne _ _ (by simpa using hx)

theorem byteTable_randomOracle_inr (cache : (DkgSpec C).QueryCache) {input : HashInput}
    {q : SetupQuery C} (h : setupQueryOf input = some q) :
    Prod.map id (byteTable C) <$> ((DkgSpec C).randomOracle (.inr q)).run cache =
      (HashSpec.randomOracle input).run (byteTable C cache) := by
  have hb : byteTable C cache input = cache (.inr q) := by
    simp only [byteTable, QueryCache.ofFn_apply, h]
  cases hc : cache (.inr q) with
  | some u =>
      rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ (hb.trans hc)]
      simp
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ (hb.trans hc)]
      simp [byteTable_cacheQuery_inr cache h]

theorem byteTable_randomOracle_inl (cache : (DkgSpec C).QueryCache) {input : HashInput}
    (h : setupQueryOf (C := C) input = none) :
    Prod.map id (byteTable C) <$> ((DkgSpec C).randomOracle (.inl input)).run cache =
      (HashSpec.randomOracle input).run (byteTable C cache) := by
  have hb : byteTable C cache input = cache (.inl input) := by
    simp only [byteTable, QueryCache.ofFn_apply, h]
  cases hc : cache (.inl input) with
  | some u =>
      rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ (hb.trans hc)]
      simp
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ (hb.trans hc)]
      simp [byteTable_cacheQuery_inl cache h]

/-- One routed query in the lazy typed world is one query in the lazy byte world. -/
theorem byteTable_route (t : (unifSpec + HashSpec).Domain) (cache : (DkgSpec C).QueryCache) :
    Prod.map id (byteTable C) <$> (simulateQ (DkgSpec C).romImpl (route C t)).run cache =
      (HashSpec.romImpl t).run (byteTable C cache) := by
  rcases t with n | input
  · simp only [route, simulateQ_HasQuery_query]
    change Prod.map id (byteTable C) <$> (unifFwdImpl (DkgSpec C) n).run cache =
      (unifFwdImpl HashSpec n).run (byteTable C cache)
    simp [unifFwdImpl]
  · unfold route
    rw [OracleSpec.romImpl_apply_inr]
    cases hq : setupQueryOf (C := C) input with
    | some q =>
        simp only [hq, simulateQ_HasQuery_query]
        exact byteTable_randomOracle_inr cache hq
    | none =>
        simp only [hq, simulateQ_HasQuery_query]
        exact byteTable_randomOracle_inl cache hq

theorem isSetupInput_setupBytes (q : SetupQuery C) : IsSetupInput (setupBytes q) := by
  obtain ⟨rest, h⟩ := setupBytes_tag q
  refine ⟨Tsig.tag (setupTagName q), ?_, h ▸ List.prefix_append _ _⟩
  cases q <;> simp [setupTags, setupTagName]

theorem byteTable_typedCache (Th : HashInput → HashOutput) :
    byteTable C (typedCache Th) = thCache Th := by
  ext x : 1
  simp only [byteTable, QueryCache.ofFn_apply]
  cases hq : setupQueryOf (C := C) x with
  | some q =>
      have hmpc : ¬ MpcInput x := fun h => not_isSetupInput_of_mpcInput x h
        (setupBytes_of_setupQueryOf hq ▸ isSetupInput_setupBytes q)
      simp [typedCache, thCache, hmpc]
  | none => simp [typedCache, thCache]

/-- The lazy typed world from `typedCache Th` of a routed computation is the lazy byte world from
`thCache Th` of the computation. -/
theorem runIn_route {α : Type} (Th : HashInput → HashOutput)
    (oa : OracleComp (unifSpec + HashSpec) α) :
    runIn (lazyFrom (typedCache (C := C) Th)) (simulateQ (route C) oa) =
      runIn (lazyFrom (thCache Th)) oa := by
  change pure (typedCache (C := C) Th) >>= (fun s =>
      (simulateQ (DkgSpec C).romImpl (simulateQ (route C) oa)).run' s) =
    pure (thCache Th) >>= fun s => (simulateQ HashSpec.romImpl oa).run' s
  simp only [pure_bind]
  rw [← QueryImpl.simulateQ_compose,
    run'_simulateQ_eq_of_query_map_eq ((DkgSpec C).romImpl ∘ₛ route C) _ (byteTable C)
      (fun t s => byteTable_route t s) oa,
    byteTable_typedCache]

variable (C) in
/-- `route` in the world with the stream oracle.
A query to the stream oracle passes unchanged. -/
def routeStreams :
    QueryImpl (unifSpec + StreamWorld HashSpec C)
      (OracleComp (unifSpec + StreamWorld (DkgSpec C) C)) :=
  fun t => match t with
  | .inl n => query (spec := unifSpec + StreamWorld (DkgSpec C) C) (.inl n)
  | .inr (.inl input) => liftStreams (route C (.inr input))
  | .inr (.inr x) => query (spec := unifSpec + StreamWorld (DkgSpec C) C) (.inr (.inr x))

/-- The reduction to the streams from `typedCache Th` on a routed game is the reduction from
`thCache Th` on the game. -/
theorem prgReduction_routeStreams (Th : HashInput → HashOutput)
    (game : OracleComp (unifSpec + StreamWorld HashSpec C) Bool) :
    prgReduction (typedCache (C := C) Th) (simulateQ (routeStreams C) game) =
      prgReduction (thCache Th) game := by
  unfold prgReduction
  simp only
  rw [← QueryImpl.simulateQ_compose]
  refine (run'_simulateQ_eq_of_query_map_eq _ _ (byteTable C) (fun t cache => ?_) game _).trans
    (by rw [byteTable_typedCache])
  rcases t with n | input | x
  · simp [routeStreams]
  · simp only [routeStreams, route, liftStreams, QueryImpl.apply_compose]
    cases hq : setupQueryOf (C := C) input with
    | some q =>
        simp only [simulateQ_HasQuery_query, StateT.run_mk]
        rw [← byteTable_randomOracle_inr cache hq]
        simp
    | none =>
        simp only [simulateQ_HasQuery_query, StateT.run_mk]
        rw [← byteTable_randomOracle_inl cache hq]
        simp
  · simp [routeStreams]

/-! ## The budgets of the routed adversary -/

/-- A routed computation makes as many hash calls as the computation. -/
theorem isQueryBoundP_simulateQ_route {α : Type} {oa : OracleComp (unifSpec + HashSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    IsQueryBoundP (simulateQ (route C) oa) (IsNetHash (DkgSpec C)) n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with n | input
    · exact ht.elim
    · simp only [route]
      split <;> simp [IsNetHash]
  · rcases t with n | input
    · simp [route, IsNetHash]
    · exact (ht trivial).elim

theorem forgeMap_route_inl (σ : Type) (t : (unifSpec + HashSpec).Domain) :
    forgeMap (C := C) (route C) σ (.inl t) = simulateQ (fun u =>
      query (spec := (unifSpec + DkgSpec C) + (Tsig.OperatorSpec C + StateSpec σ)) (.inl u))
      (route C t) := by
  rcases t with n | input
  · simp [forgeMap, route]
    rfl
  · simp only [forgeMap, route]
    split <;> simp <;> rfl

/-- A routed forger keeps each count of queries that sees a hash call, a coin and a query to the
operators or to the state in the same way in both worlds. -/
theorem isQueryBoundP_simulateQ_forgeMap_route {σ α : Type}
    {P : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop}
    {P' : ((unifSpec + DkgSpec C) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop}
    {_ : DecidablePred P} {_ : DecidablePred P'}
    (hcoin : ∀ n, ¬ P (.inl (.inl n)) → ¬ P' (.inl (.inl n)))
    (hhash : ∀ x y, ¬ P (.inl (.inr x)) → ¬ P' (.inl (.inr y)))
    (hother : ∀ t, ¬ P (.inr t) → ¬ P' (.inr t))
    {oa : OracleComp ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + StateSpec σ)) α} {n : ℕ}
    (h : IsQueryBoundP oa P n) :
    IsQueryBoundP (simulateQ (forgeMap (route C) σ) oa) P' n := by
  refine h.simulateQ_of_step (fun t _ => ?_) (fun t ht => ?_)
  · rcases t with (n | input) | t
    · simp [forgeMap_route_inl, route]
    · simp only [forgeMap_route_inl, route]
      split <;> simp
    · simp [forgeMap]
  · rcases t with (n | input) | t
    · simpa [forgeMap_route_inl, route, simulateQ_HasQuery_query] using hcoin n ht
    · simp only [forgeMap_route_inl, route]
      split <;> simpa [simulateQ_HasQuery_query] using hhash input _ ht
    · simpa [forgeMap] using hother t ht

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The routed adversary has the hash budget of the adversary. -/
theorem HashBounded.toTyped {A : Adversary HashSpec C E} {q : ℕ}
    (h : HashBounded circuits settings runLimit A q) :
    HashBounded circuits settings runLimit A.toTyped q := by
  obtain ⟨start, step, forge, hsum, hstart, hstep, hforge⟩ := h
  refine ⟨start, step, forge, hsum, isQueryBoundP_simulateQ_route hstart,
    fun state sent => isQueryBoundP_simulateQ_route (hstep state sent), fun out => ?_⟩
  exact isQueryBoundP_simulateQ_forgeMap_route (by simp [IsForgeHash]) (by simp [IsForgeHash])
    (by simp [IsForgeHash]) (hforge out)

/-- The routed adversary has the request budget of the adversary. -/
theorem RequestBounded.toTyped {A : Adversary HashSpec C E} {r : ℕ}
    (h : RequestBounded A r) : RequestBounded A.toTyped r := fun out =>
  isQueryBoundP_simulateQ_forgeMap_route (by simp [IsForgeRequest]) (by simp [IsForgeRequest])
    (by rintro (_ | _) <;> simp [IsForgeRequest]) (h out)

/-- The routed adversary has the joint budget of the adversary. -/
theorem JointBounded.toTyped {A : Adversary HashSpec C E} {q : ℕ}
    (h : JointBounded circuits settings runLimit A q) :
    JointBounded circuits settings runLimit A.toTyped q := by
  obtain ⟨start, step, forge, hsum, hstart, hstep, hforge⟩ := h
  refine ⟨start, step, forge, hsum, isQueryBoundP_simulateQ_route hstart,
    fun state sent => isQueryBoundP_simulateQ_route (hstep state sent), fun out => ?_⟩
  exact isQueryBoundP_simulateQ_forgeMap_route (by simp [IsForgeCharged])
    (by simp [IsForgeCharged]) (by rintro ((_ | _ | _ | _) | _) <;> simp [IsForgeCharged])
    (hforge out)

/-! ## The hash calls in the routed world -/

/-- The answer of the byte oracle read as 32 bytes is the typed reading of the answer. -/
theorem read_digestEquiv (y : HashOutput) :
    Lanes4.read ⟨(digestEquiv y).toArray⟩ 0 = ofOutputLanes y := by
  apply Lanes4.bytes_injective
  have h := Lanes4.bytes_read_packBytes (digestEquiv y)
  rw [HashSig.digestEquiv_eq_ofOutput, ← HashSig.bytes_ofOutputLanes] at h ⊢
  exact h

/-- The answer of the byte oracle read as 16 bytes is the low half of the typed reading. -/
theorem read2_digestEquiv (y : HashOutput) :
    Lanes2.read ⟨(digestEquiv y).toArray⟩ 0 = halfOf 0 (ofOutputLanes y) := by
  rw [← read_digestEquiv]
  rfl

theorem simulateQ_route_map_setupBytes (hn : C.n ≤ 256) (q : SetupQuery C) {β : Type}
    (g : HashOutput → β) :
    simulateQ (route C) (g <$> (liftM (HashSpec.query (setupBytes q)) :
      OracleComp (unifSpec + HashSpec) HashOutput)) =
      g <$> query (spec := unifSpec + DkgSpec C) (.inr (.inr q)) := by
  rw [simulateQ_map]
  simp [simulateQ_liftM_query, route, setupQueryOf_setupBytes hn]

theorem simulateQ_route_map_of_none {input : HashInput} (h : setupQueryOf (C := C) input = none)
    {β : Type} (g : HashOutput → β) :
    simulateQ (route C) (g <$> (liftM (HashSpec.query input) :
      OracleComp (unifSpec + HashSpec) HashOutput)) =
      g <$> query (spec := unifSpec + DkgSpec C) (.inr (.inl input)) := by
  rw [simulateQ_map]
  simp [simulateQ_liftM_query, route, h]

theorem liftTyped_map_query {input : HashInput} {β : Type} (g : HashOutput → β) :
    liftTyped (C := C) (g <$> (liftM (HashSpec.query input) :
      OracleComp (unifSpec + HashSpec) HashOutput)) =
      g <$> query (spec := unifSpec + DkgSpec C) (.inr (.inl input)) := by
  simp [liftTyped, simulateQ_liftM_query]

/-- A routed setup hash on bytes is the typed setup hash, with the same reading of the answer. -/
theorem simulateQ_route_read (hn : C.n ≤ 256) (q : SetupQuery C) :
    simulateQ (route C) ((fun v => Lanes4.read ⟨v.toArray⟩ 0) <$>
      (digestEquiv <$> liftM (HashSpec.query (setupBytes q)) :
        OracleComp (unifSpec + HashSpec) (Vector UInt8 32))) = setupHash q := by
  refine (simulateQ_route_map_setupBytes hn q
    fun y => Lanes4.read ⟨(digestEquiv y).toArray⟩ 0).trans ?_
  simp only [read_digestEquiv]
  rfl

theorem setupQueryOf_tag_append (name : String) (hname : name.toUTF8.size ≤ 32)
    (hne : ∀ q : SetupQuery C, Tsig.tag (setupTagName q) ≠ Tsig.tag name) (rest : List UInt8) :
    setupQueryOf (C := C) (Tsig.tag name ++ rest) = none := by
  refine setupQueryOf_eq_none fun q h => hne q ?_
  obtain ⟨rest', hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  exact (List.append_inj (hq ▸ h) (by rw [hsize, Tsig.length_tag _ hname])).1

/-- Lanes whose fourth lane has a low byte other than `_` have no setup bytes.
Byte 24 of each setup tag is `_`. -/
theorem setupQueryOf_lanesBytes (a b c d : UInt64) (rest : List UInt64) (hd : d.toUInt8 ≠ 95) :
    setupQueryOf (C := C) (lanesBytes ⟨a :: b :: c :: d :: rest⟩) = none := by
  refine setupQueryOf_eq_none fun q h => hd ?_
  obtain ⟨rest', hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have hmem : Tsig.tag (setupTagName q) ∈ setupTags := by
    cases q <;> simp [setupTags, setupTagName]
  have h95 : (setupBytes q)[24]? = some 95 := by
    rw [hq, List.getElem?_append_left (by omega)]
    exact setupTags_byte _ hmem
  rw [h, lanesBytes_byte] at h95
  exact Option.some_inj.mp h95

variable (C) in
/-- The hash calls of the typed world as routed hash calls on bytes.
Each field but `lanes` is the field of `typedHash`. -/
theorem map_romHash (hn : C.n ≤ 256) (aes : Aes) :
    (romHash C aes).map (simulateQ (route C)) =
      (typedHash C aes).withLanes fun input =>
        simulateQ (route C) ((romHash C aes).lanes input) := by
  have hprf : ∀ seed x, setupQueryOf (C := C)
      (listEquivByteArray.symm (Tsig.prfInput seed x)) = none := fun seed x => by
    simp only [listEquivByteArray, Equiv.coe_fn_symm_mk, Tsig.prfInput, List.append_assoc]
    exact setupQueryOf_tag_append _ (by decide)
      (fun q => by cases q <;> simp only [setupTagName] <;> decide +kernel) _
  have hmask : ∀ key x message (J : C.Quorum), setupQueryOf (C := C)
      (listEquivByteArray.symm (Tsig.maskInput key x message J)) = none := fun _ _ _ _ => by
    simp only [listEquivByteArray, Equiv.coe_fn_symm_mk, Tsig.maskInput, List.append_assoc]
    exact setupQueryOf_tag_append _ (by decide)
      (fun q => by cases q <;> simp only [setupTagName] <;> decide +kernel) _
  simp only [Hash.map, Hash.withLanes, typedHash, mapHash]
  congr 1
  · congr 1
    · funext seed x
      refine (simulateQ_route_map_of_none (hprf seed x)
        fun y => Lanes2.read ⟨(digestEquiv y).toArray⟩ 0).trans ?_
      exact (liftTyped_map_query _).symm
    · funext key x message J
      refine (simulateQ_route_map_of_none (hmask key x message J)
        fun y => Lanes2.read ⟨(digestEquiv y).toArray⟩ 0).trans ?_
      exact (liftTyped_map_query _).symm
  · funext phase i j reveal
    exact simulateQ_route_read hn (.commit phase i j reveal)
  · funext phase kind parts
    exact simulateQ_route_read hn (.derive phase kind parts)
  · funext phase keys
    exact simulateQ_route_read hn (.sharedKeys phase keys)
  · funext values
    exact simulateQ_route_read hn (.copy values)
  · funext values
    exact simulateQ_route_read hn (.history values)
  · funext salt history
    exact simulateQ_route_read hn (.digest salt history)
  · funext tag label values
    exact simulateQ_route_read hn (.coinKey tag label values)
  · funext key index
    exact simulateQ_route_read hn (.expand key index)
  · funext publicParam
    exact simulateQ_route_read hn (.voteSeed publicParam)
  · funext leaves root
    exact simulateQ_route_read hn (.voteTop leaves root)
  · funext b tree
    exact simulateQ_route_read hn (.voteBottom b tree)
  · funext name key ρ idx position
    refine (simulateQ_route_map_setupBytes hn (.streamKey key) fun y =>
      aes.eval (keyOfDigest (Lanes2.read ⟨(digestEquiv y).toArray⟩ 0)) (ρ, idx, position)).trans ?_
    simp only [setupHash, Functor.map_map]
    exact congrArg (· <$> _) (funext fun y => by simp only [read2_digestEquiv])

/-- A routed signing hash on the bytes of lanes that are no setup bytes is the signing hash of the
typed world. -/
theorem simulateQ_route_lanes (aes : Aes) {input : Array UInt64}
    (h : setupQueryOf (C := C) (lanesBytes input) = none) :
    simulateQ (route C) ((romHash C aes).lanes input) = (typedHash C aes).lanes input := by
  have hl : (liftM (liftM (HashSpec.query (lanesBytes input)) :
      OracleComp HashSpec HashOutput) : OracleComp (unifSpec + HashSpec) HashOutput) =
      liftM (HashSpec.query (lanesBytes input)) :=
    liftComp_liftM_query _ _
  simp [romHash, Hash.ofBytes, typedHash, signingHash, Tsig.romHash, Tsig.Hash.ofBytes,
    HashSig.queryLanes, HashSig.oracleHash, liftTyped, hl, simulateQ_liftM_query, route, h]

/-! ## The routed games -/

theorem lanesAgree_route (aes : Aes) :
    LanesAgree (typedHash C aes).lanes fun input =>
      simulateQ (route C) ((romHash C aes).lanes input) :=
  fun a b c d rest hd => simulateQ_route_lanes aes (setupQueryOf_lanesBytes a b c d rest hd)

theorem simulateQ_routeStreams_liftStreams {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) :
    simulateQ (routeStreams C) (liftStreams oa) = liftStreams (simulateQ (route C) oa) := by
  simp only [liftStreams, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | input
  · simp [routeStreams, route, QueryImpl.apply_compose]
  · simp only [QueryImpl.apply_compose, simulateQ_HasQuery_query, routeStreams, liftStreams]

theorem simulateQ_routeStreams_liftComp {β : Type} (oa : ProbComp β) :
    simulateQ (routeStreams C) (liftComp oa (unifSpec + StreamWorld HashSpec C)) =
      liftComp oa (unifSpec + StreamWorld (DkgSpec C) C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

theorem map_hiddenHash_routeStreams (hash : Hash C (OracleComp (unifSpec + HashSpec)))
    (D : C.Coalition) :
    (hiddenHash hash D).map (simulateQ (routeStreams C)) =
      hiddenHash (hash.map (simulateQ (route C))) D := by
  simp only [Hash.map, hiddenHash, mapHash, simulateQ_routeStreams_liftStreams,
    apply_ite (simulateQ _), simulateQ_HasQuery_query, routeStreams]

theorem hiddenHash_withLanes {ι : Type} {hs : OracleSpec ι}
    (hash : Hash C (OracleComp (unifSpec + hs)))
    (L : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
    (D : C.Coalition) :
    hiddenHash (hash.withLanes L) D =
      (hiddenHash hash D).withLanes fun input => liftStreams (L input) :=
  rfl

theorem LanesAgree.liftStreams {ι : Type} {hs : OracleSpec ι}
    {H L : Array UInt64 → OracleComp (unifSpec + hs) Lanes4} (h : LanesAgree H L) :
    LanesAgree (fun input => liftStreams (C := C) (H input)) fun input =>
      liftStreams (C := C) (L input) :=
  fun a b c d rest hd => by simp only [h a b c d rest hd]

theorem simulateQ_simulateQ_congr {κ κ₁ κ₂ κ' : Type} {spec : OracleSpec κ}
    {spec₁ : OracleSpec κ₁} {spec₂ : OracleSpec κ₂} {spec' : OracleSpec κ'}
    (g₁ : QueryImpl spec (OracleComp spec₁)) (f₁ : QueryImpl spec₁ (OracleComp spec'))
    (g₂ : QueryImpl spec (OracleComp spec₂)) (f₂ : QueryImpl spec₂ (OracleComp spec'))
    (h : ∀ t, simulateQ f₁ (g₁ t) = simulateQ f₂ (g₂ t)) {α : Type} (oa : OracleComp spec α) :
    simulateQ f₁ (simulateQ g₁ oa) = simulateQ f₂ (simulateQ g₂ oa) := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl) oa,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => (h t).symm) oa]

variable (C) in
/-- The oracles of a forger in the world with the stream oracle, as `Adversary.liftStreams` maps
them. -/
def forgeLift {ι : Type} (hs : OracleSpec ι) (σ : Type) :
    QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ))
      (OracleComp ((unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ))) := fun t =>
  match t with
  | .inl (.inl n) => query
      (spec := (unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ)) (.inl (.inl n))
  | .inl (.inr x) => query
      (spec := (unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ))
        (.inl (.inr (.inl x)))
  | .inr t => query
      (spec := (unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ)) (.inr t)

theorem forgeMap_routeStreams_forgeLift (σ : Type)
    (t : ((unifSpec + HashSpec) + (Tsig.OperatorSpec C + StateSpec σ)).Domain) :
    simulateQ (forgeMap (routeStreams C) σ) (forgeLift C HashSpec σ t) =
      simulateQ (forgeLift C (DkgSpec C) σ) (forgeMap (route C) σ t) := by
  rcases t with (n | x) | t
  · simp [forgeLift, forgeMap, routeStreams, route]
    rfl
  · rcases hq : setupQueryOf (C := C) x with _ | q <;>
      simp [forgeLift, forgeMap, routeStreams, route, hq, liftStreams] <;> rfl
  · simp [forgeLift, forgeMap]

theorem liftStreams_eq_forgeLift {ι : Type} {hs : OracleSpec ι} (A : Adversary hs C E) :
    A.liftStreams =
      { net :=
          { State := A.net.State
            start := liftStreams A.net.start
            round := fun state sent => liftStreams (A.net.round state sent) }
        forge := fun out => simulateQ (forgeLift C hs A.net.State) (A.forge out) } := by
  simp only [Adversary.liftStreams]
  congr 1
  funext out
  congr 1
  funext t
  rcases t with (n | x) | t <;> rfl

theorem mapImpl_routeStreams_liftStreams (A : Adversary HashSpec C E) :
    A.liftStreams.mapImpl (routeStreams C) = A.toTyped.liftStreams := by
  rw [liftStreams_eq_forgeLift, liftStreams_eq_forgeLift]
  obtain ⟨⟨State, start, round⟩, forge⟩ := A
  simp only [Adversary.mapImpl, NetAdversary.mapImpl, Adversary.toTyped]
  congr 1
  · congr 1
    · exact simulateQ_routeStreams_liftStreams start
    · funext state sent
      exact simulateQ_routeStreams_liftStreams _
  · funext out
    exact simulateQ_simulateQ_congr _ _ _ _ (forgeMap_routeStreams_forgeLift State) _

theorem simulateQ_dealerDkg {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'}
    (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
    (hcoins : ∀ {β : Type} (oa : ProbComp β),
      simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs'))) (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ φ (dealerDkg hash b) = dealerDkg (mapHash (simulateQ φ) hash) b := by
  simp only [dealerDkg, simulateQ_bind, simulateQ_pure,
    ThresholdLeanXmss.Reduction.MapMonad.dealerKeyGen_map_monad (simulateQ φ) (simulateQ_pure φ)
      (simulateQ_bind φ) hash (fun x => hcoins x),
    topLeaves_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ),
    ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad (simulateQ φ) (simulateQ_pure φ)
      (simulateQ_bind φ)]

/-! ## From the claims at the typed world to the claims at the byte world -/

section Claims

variable {E : Type} [Field E] [Fintype E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

variable (C E) in
/-- The games and the honest run do not change when the lanes calls change only on arrays that no
step of the scheme hashes. -/
def GameLanesCongr : Prop :=
  ∀ {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (L : Array UInt64 → OracleComp (unifSpec + hs) Lanes4), LanesAgree hash.lanes L →
    ∀ (circuits : Circuits) (settings : Settings) (D : C.Coalition) (runLimit : ℕ)
      (K : Constants C E) (A : Adversary hs C E) (b : Fin (2 ^ LAYER_HEIGHT)),
    dkgGame (hash.withLanes L) circuits settings D runLimit K A =
        dkgGame hash circuits settings D runLimit K A ∧
      dkgTreeGame (hash.withLanes L) circuits settings D runLimit K A =
        dkgTreeGame hash circuits settings D runLimit K A ∧
      honestDkg (hash.withLanes L) circuits settings runLimit K b =
        honestDkg hash circuits settings runLimit K b ∧
      dealerDkg (hash.withLanes L).toHash b = dealerDkg hash.toHash b

omit [Fintype E] in
theorem gameLanesCongr : GameLanesCongr C E :=
  fun _ _ hL circuits settings D runLimit K A b =>
    ⟨dkgGame_withLanes hL K circuits settings D runLimit A,
      dkgTreeGame_withLanes hL K circuits settings D runLimit A,
      honestDkg_withLanes hL K circuits settings runLimit b,
      dealerDkg_withLanes hL b⟩

/-- The signing game with the real DKG in the typed world, for the routed adversary, is the routed
game of the byte world, also with the streams under the hidden keys. -/
def GameRoutes : Prop :=
  C.n ≤ 256 → ∀ (D : C.Coalition) (A : Adversary HashSpec C E),
    dkgGame (typedHash C aes) circuits settings D runLimit K A.toTyped =
      simulateQ (route C) (dkgGame (romHash C aes) circuits settings D runLimit K A) ∧
    dkgGame (hiddenHash (typedHash C aes) D) circuits settings D runLimit K A.toTyped.liftStreams =
      simulateQ (routeStreams C)
        (dkgGame (hiddenHash (romHash C aes) D) circuits settings D runLimit K A.liftStreams)

/-- The game of the tree outputs in the typed world, for the routed adversary, is the routed game
of the byte world, also with the streams under the hidden keys. -/
def TreeGameRoutes : Prop :=
  C.n ≤ 256 → ∀ (D : C.Coalition) (A : Adversary HashSpec C E),
    dkgTreeGame (typedHash C aes) circuits settings D runLimit K A.toTyped =
      simulateQ (route C) (dkgTreeGame (romHash C aes) circuits settings D runLimit K A) ∧
    dkgTreeGame (hiddenHash (typedHash C aes) D) circuits settings D runLimit K
        A.toTyped.liftStreams =
      simulateQ (routeStreams C)
        (dkgTreeGame (hiddenHash (romHash C aes) D) circuits settings D runLimit K A.liftStreams)

/-- The honest run and the dealer in the typed world are the routed runs of the byte world. -/
def HonestRoutes : Prop :=
  C.n ≤ 256 → ∀ b : Fin (2 ^ LAYER_HEIGHT),
    honestDkg (E := E) (typedHash C aes) circuits settings runLimit K b =
      simulateQ (route C) (honestDkg (romHash C aes) circuits settings runLimit K b) ∧
    dealerDkg (typedHash C aes).toHash b = simulateQ (route C) (dealerDkg (romHash C aes).toHash b)

/-- The forger of the byte world for an adversary is the forger of the typed world for the routed
adversary. -/
def ForgerRoutes : Prop :=
  C.n ≤ 256 → ∀ (D : C.Coalition) (A : Adversary HashSpec C E),
    dkgReduction D K circuits settings runLimit aes A =
      typedReduction D K circuits settings runLimit aes A.toTyped

variable {aes K circuits settings runLimit}

omit [Fintype E] in
theorem treeGameRoutes (hcongr : GameLanesCongr C E) :
    TreeGameRoutes aes K circuits settings runLimit := by
  intro hn D A
  constructor
  · rw [simulateQ_dkgTreeGame_mapImpl _ simulateQ_route_liftComp, map_romHash C hn,
      (hcongr _ _ (lanesAgree_route aes) circuits settings D runLimit K A.toTyped 0).2.1]
  · rw [simulateQ_dkgTreeGame_mapImpl _ simulateQ_routeStreams_liftComp,
      map_hiddenHash_routeStreams, map_romHash C hn, hiddenHash_withLanes,
      mapImpl_routeStreams_liftStreams,
      (hcongr _ _ (lanesAgree_route aes).liftStreams circuits settings D runLimit K
        A.toTyped.liftStreams 0).2.1]

omit [Fintype E] in
theorem gameRoutes (hcongr : GameLanesCongr C E) :
    GameRoutes aes K circuits settings runLimit := by
  intro hn D A
  constructor
  · rw [simulateQ_dkgGame_mapImpl _ simulateQ_route_liftComp, map_romHash C hn,
      (hcongr _ _ (lanesAgree_route aes) circuits settings D runLimit K A.toTyped 0).1]
  · rw [simulateQ_dkgGame_mapImpl _ simulateQ_routeStreams_liftComp,
      map_hiddenHash_routeStreams, map_romHash C hn, hiddenHash_withLanes,
      mapImpl_routeStreams_liftStreams,
      (hcongr _ _ (lanesAgree_route aes).liftStreams circuits settings D runLimit K
        A.toTyped.liftStreams 0).1]

omit [Fintype E] in
theorem honestRoutes (hcongr : GameLanesCongr C E) :
    HonestRoutes (E := E) aes K circuits settings runLimit := by
  intro hn b
  have h := hcongr _ _ (lanesAgree_route aes) circuits settings noCoalition runLimit K
    (⟨honestNet, fun _ => pure idleForgery⟩ : Adversary (DkgSpec C) C E) b
  constructor
  · simp only [honestDkg]
    rw [simulateQ_honestDkgWith_mapImpl _ _ _ _ _ _ _
      (mapParty_treeProgram _ _ K simulateQ_route_liftComp circuits settings)
      simulateQ_route_liftComp, map_romHash C hn]
    exact h.2.2.1.symm
  · rw [simulateQ_dealerDkg _ simulateQ_route_liftComp,
      show mapHash (simulateQ (route C)) (romHash C aes).toHash =
        ((typedHash C aes).withLanes fun input =>
          simulateQ (route C) ((romHash C aes).lanes input)).toHash
        from congrArg Hash.toHash (map_romHash C hn aes)]
    exact h.2.2.2.symm

theorem accepts_route (game : OracleComp (unifSpec + HashSpec) Bool) :
    accepts (typedCache (C := C) Th) (simulateQ (route C) game) = accepts (thCache Th) game := by
  simp only [accepts, runIn_route]

/-- `dkgCorrectness` at the byte world follows from the claim at the typed world. -/
theorem dkgCorrectness_of_typed
    (htyped : TypedCorrectnessStatement aes Th K circuits settings runLimit) :
    DkgCorrectnessStatement aes Th K circuits settings runLimit := by
  intro hcircuits hn hbatch hrun D A q hq
  have h := htyped hcircuits hn hbatch hrun D A.toTyped q (hq.toTyped circuits settings runLimit)
  obtain ⟨hgame, hstream⟩ := treeGameRoutes gameLanesCongr (by omega) D A
  rw [hgame, accepts_route] at h
  unfold streamAdvantage at h ⊢
  beta_reduce at h ⊢
  rw [hstream, prgReduction_routeStreams] at h
  exact h

/-- `dkgCompleteness` at the byte world follows from the claim at the typed world. -/
theorem dkgCompleteness_of_typed
    (htyped : TypedCompletenessStatement aes Th K circuits settings runLimit) :
    DkgCompletenessStatement aes Th K circuits settings runLimit := by
  intro hcircuits hn hbatch hrun b
  have hroute := honestRoutes (aes := aes) (K := K) (circuits := circuits) (settings := settings)
    (runLimit := runLimit) gameLanesCongr
  have h := htyped hcircuits hn hbatch hrun b
  simp only [honestOutputs, dealerOutputs, (hroute (by omega) b).1, (hroute (by omega) b).2,
    runIn_route] at h
  exact h

end Claims

end ThresholdLeanXmss.Dkg
