module

public import ThresholdLeanXmssDkg.Proofs.SeedGen.StreamWorld
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGen
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check
public import ThresholdLeanXmssDkg.Proofs.Base.SetupSimulators

/-!
# The PRSS streams from dealt keys

`prssStreams` and `callStreams` give the PRSS outputs of one operator from the stream of each
key.
`streamWorld_presample` samples empty cells of the hidden cache first as a uniform table.
`frandShare_eq_clipOutput` reads the PRSS output of an honest receiver from the cached streams.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The real run -/

/-- The PRSS outputs of operator `i` in one round, as `prssRandomness` computes them.
`stream` gives the stream of a key. -/
def prssStreams {R : Type} [Zero R] (stream : KeyName C → Seed → OracleComp (RoSpec hs C) (ℕ → R))
    (prss : PrssKeys C) (i : C.Party) : OracleComp (RoSpec hs C) (PrssOutput C R) := do
  let r ← C.terms.mapM fun T => if i ∈ C.holders T then stream (.term T)
      (prss.term T) else pure fun _ => 0
  let Z ← C.parties.mapM fun j =>
    if h : j = i then pure fun _ => 0 else stream (.pair (C.pairOf i j (Ne.symm h))) (prss.pair j)
  pure (fun T => r.getD (C.terms.idxOf T) fun _ => 0, fun j => Z.getD j.val fun _ => 0)

/-- The output of one call of operator `i` at round label `ρ`, as `randCall` computes it.
`bits` gives the stream bits of a key. -/
def callStreams (K : Constants C E) (bits : KeyName C → Seed → ℕ → ℕ → ℕ → OracleComp (RoSpec hs C)
    (ℕ → Bit))
    (prss : PrssKeys C) (i : C.Party) (ρ : ℕ) : RandCall → OracleComp (RoSpec hs C) (RandOutput C E)
  | .elements idx count => (fun o => .inl (clipOutput count o)) <$> prssStreams (fun name key =>
      (fun b g => K.encode.symm fun e => b (elementBits * g + e)) <$> bits name key ρ idx
          (elementBits * count))
      prss i
  | .bits idx count => (fun o => .inr (clipOutput count o)) <$> prssStreams (fun name key =>
      bits name key ρ idx count) prss i

/-- The dealt key of a name. -/
def dealtKey (term : C.Term → Seed) (pair : C.Pair → Seed) : KeyName C → Option Seed
  | .parameter => none
  | .term T => some (term T)
  | .pair p => some (pair p)

/-- One bit of `PRG(key, ρ, idx)`, as a query of `PRG` in the oracles of `H` and `PRG`. -/
def roStream (name : KeyName C) (key : Seed) (ρ idx position : ℕ) : OracleComp (RoSpec hs C) Bit :=
  query (spec := RoSpec hs C) (.inr ((name, key), ρ, idx, position))

/-- The bits of `PRG(key, ρ, idx)` at the first `count` positions, as queries of `PRG` in the
oracles of `H` and `PRG`. -/
def roPrgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (ℕ → Bit) := do
  let bits ← (List.range count).mapM fun position => roStream name key ρ idx position
  pure fun g => bits.getD g 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prgBits_prgHash (prims : Primitives hs C) (name : KeyName C) (key : Seed)
    (ρ idx count : ℕ) :
    prgBits prims.hash name key ρ idx count =
      liftComp (roPrgBits (hs := hs) name key ρ idx count) (LocalSpec hs C) := by
  rw [prgBits, roPrgBits, liftComp_bind, liftComp_mapM]
  simp only [liftComp_pure]
  rfl

/-- The `count` elements of `PRG(key, ρ, idx)`, as queries of `PRG` in the oracles of `H` and `PRG`. -/
def roElementDraw (K : Constants C E) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (ℕ → E) := do
  let bits ← roPrgBits name key ρ idx (elementBits * count)
  pure fun g => K.encode.symm fun b => bits (elementBits * g + b)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem elementDraw_prgHash (prims : Primitives hs C) (K : Constants C E) (name : KeyName C)
    (key : Seed) (ρ idx count : ℕ) :
    (elementCodec prims.hash K).draw name key ρ idx count =
      liftComp (roElementDraw (hs := hs) K name key ρ idx count) (LocalSpec hs C) := by
  simp only [elementCodec, roElementDraw, prgBits_prgHash, liftComp_bind, liftComp_pure]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem bitDraw_prgHash (prims : Primitives hs C) (name : KeyName C) (key : Seed)
    (ρ idx count : ℕ) :
    (bitCodec (E := E) prims.hash).draw name key ρ idx count =
      liftComp (roPrgBits (hs := hs) name key ρ idx count) (LocalSpec hs C) :=
  prgBits_prgHash prims name key ρ idx count

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem oracleStep_eq_localStep {κ : Type} {G : OracleSpec κ} {α : Type}
    (oa : OracleComp (RoSpec hs C) α) :
    oracleStep (C := C) (E := E) (G := G) oa = localStep (liftComp oa (LocalSpec hs C)) := rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem oracleStep_map {κ : Type} {G : OracleSpec κ} {α β : Type} (f : α → β)
    (oa : OracleComp (RoSpec hs C) α) :
    oracleStep (C := C) (E := E) (G := G) (f <$> oa) = f <$> oracleStep oa := by
  simp only [oracleStep, localStep, liftComp_map]
  apply OptionT.ext
  simp [OptionT.run_map, OptionT.run_lift]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One call is one oracle step of `callStreams` at the label of the state, and it moves the
label. -/
theorem randCall_run {κ : Type} {G : OracleSpec κ} (prims : Primitives hs C) (K : Constants C E)
    (ctx : Context C) (call : RandCall) (st : RunState C) :
    (randCall prims.hash (G := G) K ctx call).run st =
      (fun o => (o, { st with label := st.label + 1 })) <$>
        oracleStep (callStreams K roPrgBits ctx.prss ctx.self st.label call) := by
  have hlift : ∀ {R : Type} (c : Prop) [Decidable c] (x : OracleComp (RoSpec hs C) R) (v : R),
      liftComp (if c then x else pure v) (LocalSpec hs C) =
        if c then liftComp x (LocalSpec hs C) else pure v := by
    intro R c _ x v; split_ifs <;> simp
  have hdlift : ∀ {R : Type} (c : Prop) [Decidable c] (x : ¬ c → OracleComp (RoSpec hs C) R)
      (v : R), liftComp (if h : c then pure v else x h) (LocalSpec hs C) =
        if h : c then pure v else liftComp (x h) (LocalSpec hs C) := by
    intro R c _ x v; split_ifs <;> simp
  have hp : ∀ {β : Type} (b : β),
      localStep (hs := RoSpec hs C) (C := C) (G := G) (E := E) (pure b) = pure b := fun b => by
    simp [localStep]
  cases call <;>
  · simp only [randCall, prssRandomness, freshLabel, callStreams, prssStreams, elementCodec,
      bitCodec, prgBits_prgHash]
    simp only [oracleStep_bind, oracleStep_map]
    simp only [oracleStep_eq_localStep, liftComp_mapM, liftComp_map, hlift, hdlift]
    simp [StateT.run_bind, StateT.run_map, StateT.run_lift, map_bind, Functor.map_map,
      bind_map_left, hp]

end ThresholdLeanXmssSecurity

end

noncomputable section

set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- A hash query of a stream key caches it. -/
theorem hashAnswer_streamKey_cached (prims : Primitives hs C) (k : Seed) (s : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer (prims.streamCell k)).run s),
      z.2 (prims.streamCell k) ≠ none := by
  intro z hz
  rw [hashAnswer_cached prims (by simp [IsFixed, prims.fixed_setupCell]) s z hz]
  simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onJointHash_support {α : Type} (m : StateT hs.QueryCache ProbComp α) (s : KeyJointState hs C) :
    ∀ r ∈ support ((onJointHash m).run s), ∃ z ∈ support (m.run s.hash), r = (z.1,
        { s with hash := z.2 }) := by
  intro r hr
  simp only [onJointHash, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact ⟨z, hz, rfl⟩

theorem prgAnswer_support (prims : Primitives hs C) (x : PrgInput C) (h : hs.QueryCache) :
    ∀ z ∈ support ((prims.prgAnswer x).run h),
      ∃ w ∈ support ((prims.hashAnswer (prims.streamCell x.1.2)).run h), z.2 = w.2 := by
  intro z hz
  simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- A programming of a stream key leaves it cached. -/
theorem programAnswer_streamKey_cached (prims : Primitives hs C) (k : Seed)
    (v : hs.Range (prims.streamCell k)) (h : hs.QueryCache) :
    ∀ z ∈ support ((Dkg.programAnswer prims.fixed ⟨prims.streamCell k, v⟩).run h),
      z.2 (prims.streamCell k) ≠ none := by
  intro z hz
  by_cases hc : (h (prims.streamCell k)).isSome
  · have he : (Dkg.programAnswer prims.fixed ⟨prims.streamCell k, v⟩).run h = pure (false, h) := by
      simp [Dkg.programAnswer, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa [Option.isSome_iff_ne_none] using hc
  · have he : (Dkg.programAnswer prims.fixed ⟨prims.streamCell k, v⟩).run h =
        pure (true, h.cacheQuery (prims.streamCell k) v) := by
      simp [Dkg.programAnswer, hc, prims.fixed_setupCell]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp

end ThresholdLeanXmssSecurity

end

noncomputable section

set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss ENNReal

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## Uniform tables -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of `H` and `PRG` with no call of `P` keeps this bound in the local oracles. -/
theorem isQueryBoundP_liftComp_ro (P : (LocalSpec hs C).Domain → Prop) [DecidablePred P] {α : Type}
    (oa : OracleComp (RoSpec hs C) α) (h : IsQueryBoundP oa (fun t => P (.inr t)) 0) :
    IsQueryBoundP (liftComp oa (LocalSpec hs C)) P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inr t)) : OracleComp (LocalSpec hs C) _) >>= fun u =>
          liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ?_⟩
    simpa using ih u (by simpa using h.2 u)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bits of a PRG make no call of `P` when `P` holds at no position of its name and key. -/
theorem isQueryBoundP_prgBits_zero (P : (RoSpec hs C).Domain → Prop) [DecidablePred P]
    (name : KeyName C)
    (k : Seed) (ρ idx count : ℕ) (hP : ∀ position, ¬ P (.inr ((name, k), ρ, idx, position))) :
    IsQueryBoundP (roPrgBits (hs := hs) name k ρ idx count) P 0 := by
  unfold roPrgBits
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ 0
  simpa using queryBound_mapM P (fun position => roStream (hs := hs) name k ρ idx position) 0
    (List.range count) fun position _ => (isQueryBoundP_query_iff P _ _).2 fun h => absurd h
        (hP position)

/-! ## A private sample -/

section Bound

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A private sample makes no call of `P` when `P` holds at no sample. -/
theorem isQueryBoundP_liftComp_prob_of_sample (P : (LocalSpec hs C).Domain → Prop) [DecidablePred P]
    (hP : ∀ u, ¬ P (.inl u)) {α : Type} (p : ProbComp α) : IsQueryBoundP (liftComp p
        (LocalSpec hs C)) P 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inl t)) : OracleComp (LocalSpec hs C) _) >>= fun u =>
          liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (hP t), fun u => ?_⟩
    simpa only [hP t, ite_false] using ih u

end Bound

end ThresholdLeanXmssSecurity

end

noncomputable section

set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss ENNReal

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

section Draws

set_option backward.isDefEq.respectTransparency false

/-! ## One stream -/

/-- Writing two different cells of the hidden cache commutes. -/
private theorem hiddenCache_cacheQuery_comm (c : HiddenCache C)
    {x y : (KeyName C × Seed) × ℕ × ℕ × ℕ}
    (hne : x ≠ y) (u v : Bit) : (c.cacheQuery x u).cacheQuery y v =
        (c.cacheQuery y v).cacheQuery x u := by
  simp only [QueryCache.cacheQuery, QueryCache.toFn_ofFn]
  exact congrArg QueryCache.ofFn (Function.update_comm hne _ _ _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The presampling step of `streamWorld_presample_cell` at a query that only uses the hash
cache. -/
private theorem presample_cell_onHash (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    (x : (KeyName C × Seed) × ℕ × ℕ × ℕ) (t : (WorldSpec (RoSpec hs C)).Domain)
    (k : (WorldSpec (RoSpec hs C)).Range t → OracleComp (WorldSpec (RoSpec hs C)) α)
    (m : StateT hs.QueryCache ProbComp ((WorldSpec (RoSpec hs C)).Range t))
        (hm : streamWorld prims D t = onHash m)
    (ih : ∀ u (s : hs.QueryCache) (c : HiddenCache C), c x = none →
      (fun r => (r.1, r.2.1)) <$> (simulateQ (streamWorld prims D) (k u)).run (s, c) =ᵈ
        (($ᵗ Bit) >>= fun b => (fun r => (r.1, r.2.1)) <$>
          (simulateQ (streamWorld prims D) (k u)).run (s, c.cacheQuery x b)))
    (s : hs.QueryCache) (c : HiddenCache C) (hx : c x = none) :
    (fun r => (r.1, r.2.1)) <$> (simulateQ (streamWorld prims D)
        ((liftM ((WorldSpec (RoSpec hs C)).query t) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= k)).run (s, c) =ᵈ
      (($ᵗ Bit) >>= fun b => (fun r => (r.1, r.2.1)) <$> (simulateQ (streamWorld prims D)
        ((liftM ((WorldSpec (RoSpec hs C)).query t) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= k)).run (s, c.cacheQuery x b)) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map,
    StateT.run_bind, hm, onHash, StateT.run_mk, bind_map_left, map_bind]
  exact (EvalDistEq.bind_right _ fun r : (WorldSpec (RoSpec hs C)).Range t × hs.QueryCache => ih
      r.1 r.2 c hx).trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- One empty cell of the hidden cache can be sampled first.
The result and the hash cache keep their law. -/
theorem streamWorld_presample_cell (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (x : (KeyName C × Seed) × ℕ × ℕ × ℕ) :
    ∀ (s : hs.QueryCache) (c : HiddenCache C), c x = none →
      (fun r => (r.1, r.2.1)) <$> (simulateQ (streamWorld prims D) oa).run (s, c) =ᵈ
        (($ᵗ Bit) >>= fun b => (fun r => (r.1, r.2.1)) <$>
          (simulateQ (streamWorld prims D) oa).run (s, c.cacheQuery x b)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s c _
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro s c hx
    rcases t with ((u | q | y) | p) | (u | q | y)
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · exact presample_cell_onHash prims D x _ k _ rfl ih s c hx
    · by_cases h : Hidden D y.1.1
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map,
          StateT.run_bind, streamWorld, h, ↓reduceIte, StateT.run_mk, bind_map_left, map_bind]
        set z : (KeyName C × Seed) × ℕ × ℕ × ℕ := y
        by_cases hz : z = x
        · rw [hz, QueryImpl.withCaching_run_none _ hx]
          simp only [bind_map_left]
          refine EvalDistEq.bind_right _ fun b => ?_
          rw [QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self c x b), pure_bind]
        · rcases hc : c z with _ | v
          · have hr : ∀ b : Bit, ((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle z).run
                (c.cacheQuery x b) = (fun u => (u, (c.cacheQuery x b).cacheQuery z u)) <$>
                    uniformSampleImpl z :=
              fun b => QueryImpl.withCaching_run_none _ ((QueryCache.cacheQuery_of_ne c _ hz).trans
                  hc)
            rw [QueryImpl.withCaching_run_none _ hc]
            simp only [hr, bind_map_left]
            refine (EvalDistEq.bind_right _ fun v => ih v s _
              ((QueryCache.cacheQuery_of_ne c _ (Ne.symm hz)).trans hx)).trans ?_
            refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
            simp only [hiddenCache_cacheQuery_comm c hz]
            exact .rfl
          · have hr : ∀ b : Bit, ((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle z).run
                (c.cacheQuery x b) = pure (v, c.cacheQuery x b) :=
              fun b => QueryImpl.withCaching_run_some _ ((QueryCache.cacheQuery_of_ne c _ hz).trans
                  hc)
            rw [QueryImpl.withCaching_run_some _ hc]
            simp only [hr, pure_bind]
            exact ih v s c hx
      · exact presample_cell_onHash prims D x _ k (prims.localAnswer (.inr (.inr y)))
          (by simp only [streamWorld, h, ↓reduceIte]) ih s c hx

/-- A uniform table of `n + 1` bits is a uniform bit and a uniform table of `n` bits. -/
private theorem uniformFin_succ_bind {β : Type} (n : ℕ) (F : (Fin (n + 1) → Bit) → ProbComp β) :
    (($ᵗ (Fin (n + 1) → Bit)) >>= F) =ᵈ
      (($ᵗ Bit) >>= fun b => ($ᵗ (Fin n → Bit)) >>= fun v => F (Fin.cons b v)) := by
  refine (EvalDistEq.bind_left (evalDist_sequenceFin_uniform (n + 1)).symm F).trans ?_
  simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun b => EvalDistEq.bind_left (evalDist_sequenceFin_uniform n) _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- Distinct empty cells of the hidden cache can be sampled first as a uniform table.
The result and the hash cache keep their law. -/
theorem streamWorld_presample (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) {n : ℕ} (addr : Fin n →
        (KeyName C × Seed) × ℕ × ℕ × ℕ)
    (ha : Function.Injective addr) (s : hs.QueryCache) (c : HiddenCache C) (hc : ∀ i, c
        (addr i) = none) :
    (fun r => (r.1, r.2.1)) <$> (simulateQ (streamWorld prims D) oa).run (s, c) =ᵈ
      (($ᵗ (Fin n → Bit)) >>= fun vals => (fun r => (r.1, r.2.1)) <$>
        (simulateQ (streamWorld prims D) oa).run (s, cacheFin addr vals c)) := by
  induction n generalizing c with
  | zero =>
    simp only [cacheFin]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | succ n ih =>
    refine (streamWorld_presample_cell prims D oa (addr 0) s c (hc 0)).trans ?_
    refine (EvalDistEq.bind_right _ fun b => ih (fun i => addr i.succ) (ha.comp
        (Fin.succ_injective n)) _
      fun i => (QueryCache.cacheQuery_of_ne c _ fun h => Fin.succ_ne_zero i (ha h)).trans
          (hc i.succ)).trans ?_
    refine EvalDistEq.trans ?_ (uniformFin_succ_bind n fun vals => (fun r => (r.1, r.2.1)) <$>
      (simulateQ (streamWorld prims D) oa).run (s, cacheFin addr vals c)).symm
    simp only [cacheFin, Fin.cons_zero, Fin.cons_succ]
    exact .rfl

/-! ## The streams of the calls -/

/-- The stream bits of a key.
A hidden key reads its bits from the cache `c`, and another key queries `PRG`. -/
def cachedBits (D : C.Coalition) (c : HiddenCache C) (name : KeyName C) (key : Seed) (ρ idx m : ℕ) :
    OracleComp (RoSpec hs C) (ℕ → Bit) :=
  if Hidden D name then pure fun g => if g < m then (c ((name, key), ρ, idx, g)).getD 0 else 0
  else roPrgBits name key ρ idx m

/-- The bit at position `g` of the stream of `name` at round `ρ` and index `idx`, read from the
hidden cache `c` under the dealt key. -/
def tableBit (c : HiddenCache C) (term : C.Term → Seed) (pair : C.Pair → Seed) (name : KeyName C)
    (ρ idx g : ℕ) : Bit :=
  (c ((name, (dealtKey term pair name).getD zeroSeed), ρ, idx, g)).getD 0

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem hidden_pairOf (D : C.Coalition) (i j : C.Party) (h : i ≠ j) :
    Hidden D (.pair (C.pairOf i j h)) ↔ i ∉ D.1 ∧ j ∉ D.1 := by
  simp only [Hidden, Committee.pairOf]
  split_ifs <;> simp [and_comm]

/-- From the hash cache `s`, the run of `oa` returns `v` and keeps the cache. -/
def RunsPure (prims : Primitives hs C) (s : hs.QueryCache) {β : Type} (oa : OracleComp
    (LocalSpec hs C) β) (v : β) :
    Prop :=
  (simulateQ (prims.localAnswer) oa).run s = pure (v, s)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem RunsPure.pure (prims : Primitives hs C) (s : hs.QueryCache) {β : Type} (v : β) :
    RunsPure prims s (pure v) v := by
  simp [RunsPure]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem RunsPure.bind {prims : Primitives hs C} {s : hs.QueryCache} {β γ : Type}
    {oa : OracleComp (LocalSpec hs C) β}
    {f : β → OracleComp (LocalSpec hs C) γ} {v : β} {w : γ} (h : RunsPure prims s oa v)
        (hf : RunsPure prims s (f v) w) :
    RunsPure prims s (oa >>= f) w := by
  simp only [RunsPure, simulateQ_bind, StateT.run_bind] at h hf ⊢
  rw [h, pure_bind]
  exact hf

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem RunsPure.map {prims : Primitives hs C} {s : hs.QueryCache} {β γ : Type}
    {oa : OracleComp (LocalSpec hs C) β}
    {v : β} (h : RunsPure prims s oa v) (f : β → γ) : RunsPure prims s (f <$> oa) (f v) := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind (RunsPure.pure prims s _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem RunsPure.mapM {prims : Primitives hs C} {s : hs.QueryCache} {γ β : Type}
    {f : γ → OracleComp (LocalSpec hs C) β}
    {g : γ → β} : ∀ l : List γ, (∀ x ∈ l, RunsPure prims s (f x) (g x)) →
      RunsPure prims s (l.mapM f) (l.map g)
  | [], _ => by simpa using RunsPure.pure prims s ([] : List β)
  | a :: l, h => by
    simp only [List.mapM_cons, List.map_cons]
    exact (h a List.mem_cons_self).bind ((RunsPure.mapM l fun x hx => h x
        (List.mem_cons_of_mem a hx)).bind
      (RunsPure.pure prims s _))

/-- The bits of `PRG(key, ρ, idx)` at the first `m` positions, from the cached answer of `H` at the
key. -/
def prgValue (prims : Primitives hs C) (s : hs.QueryCache) (key : Seed) (ρ idx m : ℕ) : ℕ → Bit :=
  fun g => ((List.range m).map fun p => (s (prims.streamCell key)).elim 0 fun u =>
    prims.aes.eval (prims.decode key u) (ρ, idx, p)).getD g 0

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem runsPure_prgBits (prims : Primitives hs C) (s : hs.QueryCache) (name : KeyName C)
    (key : Seed)
    (ρ idx m : ℕ) (hcache : 0 < m → (s (prims.streamCell key)).isSome) :
    RunsPure prims s (prgBits prims.hash name key ρ idx m) (prgValue prims s key ρ idx m) := by
  unfold prgBits prgValue
  refine (RunsPure.mapM _ fun p hp => ?_).bind (RunsPure.pure prims s _)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hcache (by have := List.mem_range.mp hp; omega))
  unfold RunsPure
  change (simulateQ prims.localAnswer (prgQuery ((name, key), ρ, idx, p))).run s = _
  rw [prgQuery]
  erw [simulateQ_query]
  change (prims.prgAnswer ((name, key), ρ, idx, p) >>= pure).run s = _
  simp only [Primitives.prgAnswer, bind_pure, StateT.run_bind]
  rw [hashAnswer_run_cached prims (by simp [IsFixed, prims.fixed_setupCell]) hu]
  simp [hu]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem runsPure_knownStreams {prims : Primitives hs C} {s : hs.QueryCache} {R : Type} [Zero R]
    (D : C.Coalition)
    (receivers : Finset C.Party) (codec : Codec (RoSpec hs C) C E R) (term : C.Term → Seed)
        (pair : C.Pair → Seed)
    (ρ idx count : ℕ) (val : KeyName C → Seed → ℕ → R)
    (hterm : ∀ T, KnownTo D.1 T ∧ (∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T) →
      RunsPure prims s (codec.draw (.term T) (term T) ρ idx count) (val (.term T) (term T)))
    (hpair : ∀ j i (h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers),
      RunsPure prims s (codec.draw (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1))))
        (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) ρ idx count)
        (val (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) (pair (C.pairOf i j (fun e => h.2.1
            (e ▸ h.1)))))) :
    RunsPure prims s (knownStreams D receivers codec term pair ρ idx count)
      (fun T g => if g < count then (if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T
          then
          val (.term T) (term T) else fun _ => 0) g else 0,
        fun j i g => if g < count then (if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
          val (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) (pair (C.pairOf i j (fun e => h.2.1
              (e ▸ h.1))))
          else fun _ => 0) g else 0) := by
  unfold knownStreams
  refine (RunsPure.mapM (g := fun T => if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders
      T then
    val (.term T) (term T) else fun _ => 0) _ fun T _ => ?_).bind ((RunsPure.mapM
        (g := fun j => C.parties.map fun i =>
      if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
        val (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) (pair (C.pairOf i j (fun e => h.2.1
            (e ▸ h.1))))
      else fun _ => 0) _ fun j _ => RunsPure.mapM _ fun i _ => ?_).bind ?_)
  · split_ifs with h
    · exact hterm T h
    · exact RunsPure.pure prims s _
  · split_ifs with h
    · exact hpair j i h
    · exact RunsPure.pure prims s _
  · simp only [getD_terms_idxOf, getD_parties]
    exact RunsPure.pure prims s _

/-- The stream bits of `cachedBits` from the hash cache `s`. -/
def cachedValue (prims : Primitives hs C) (D : C.Coalition) (c : HiddenCache C) (s : hs.QueryCache)
    (name : KeyName C)
    (key : Seed) (ρ idx m : ℕ) : ℕ → Bit :=
  if Hidden D name then fun g => if g < m then (c ((name, key), ρ, idx, g)).getD 0 else 0
  else prgValue prims s key ρ idx m

/-- The hash cache `s` holds every key of a known stream that an honest receiver computes. -/
def KeysCached (prims : Primitives hs C) (D : C.Coalition) (receivers : Finset C.Party)
    (term : C.Term → Seed) (pair : C.Pair → Seed) (s : hs.QueryCache) : Prop :=
  (∀ T, KnownTo D.1 T ∧ (∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T) →
      (s (prims.streamCell (term T))).isSome) ∧
    ∀ j i (h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers),
      (s (prims.streamCell (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))))).isSome

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The share of `F_rand` at an honest receiver is the clipped output of its streams.
`dec` reads one value from the stream bits, and it reads only the first `m` bits for each of the
`count` values. -/
theorem frandShare_eq_clipOutput {R : Type} [Zero R] (prims : Primitives hs C) (D : C.Coalition)
    (receivers : Finset C.Party) (term : C.Term → Seed) (pair : C.Pair → Seed) (c : HiddenCache C)
    (s : hs.QueryCache) (ρ idx count m : ℕ) (dec : (ℕ → Bit) → ℕ → R)
    (hdec : ∀ F g, g < count → dec (fun g' => if g' < m then F g' else 0) g = dec F g) (i : C.Party)
    (hiD : i ∉ D.1) (hi : i ∈ receivers) :
    frandShare D count
      (fun T g => if g < count then (if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T
          then
        dec (prgValue prims s (term T) ρ idx m) else fun _ => 0) g else 0)
      (fun j i g => if g < count then (if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
        dec (prgValue prims s (pair (C.pairOf i j (fun e => h.2.1
            (e ▸ h.1)))) ρ idx m) else fun _ => 0) g else 0)
      (fun T g => dec (fun g' => tableBit c term pair (.term T) ρ idx g') g)
      (fun p g => dec (fun g' => tableBit c term pair (.pair p) ρ idx g') g) i =
    clipOutput count
      (fun T => if i ∈ C.holders T then dec (cachedValue prims D c s (.term T)
          ((dealtPrssKeys term pair i).term T) ρ idx m)
        else fun _ => 0,
       fun j => if h : j = i then fun _ => 0 else
        dec (cachedValue prims D c s (.pair (C.pairOf i j (Ne.symm h)))
            ((dealtPrssKeys term pair i).pair j) ρ idx m)) := by
  refine Prod.ext (funext fun T => funext fun g => ?_) (funext fun j => funext fun g => ?_)
  · by_cases hT : i ∈ C.holders T
    · dsimp only [frandShare, clipOutput]
      rw [show (dealtPrssKeys term pair i).term T = term T by simp [dealtPrssKeys, hT]]
      have hex : ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T := ⟨i, hi, hiD, hT⟩
      by_cases hK : KnownTo D.1 T <;> by_cases hg : g < count <;>
        simp [cachedValue, tableBit, dealtKey, Hidden, hT, hK, hg, hex, hdec]
    · simp [frandShare, clipOutput, hT]
  · by_cases hji : i = j
    · subst hji
      simp [frandShare, clipOutput]
    · dsimp only [frandShare, clipOutput]
      rw [show (dealtPrssKeys term pair i).pair j = pair (C.pairOf i j hji) by simp [dealtPrssKeys,
          Ne.symm hji]]
      by_cases hj : j ∈ D.1 <;> by_cases hg : g < count <;>
        simp [cachedValue, tableBit, dealtKey, hidden_pairOf, hji, Ne.symm hji, hj, hg, hiD,
          hi, hdec]

/-- A hidden key name is the name of a hidden term or of a hidden pair. -/
def hiddenNameSum (D : C.Coalition) :
    {name : KeyName C // Hidden D name} ≃ {T : C.Term // Hidden D (.term T)} ⊕
        {p : C.Pair // Hidden D (.pair p)} where
  toFun n := match n with
    | ⟨.parameter, h⟩ => h.elim
    | ⟨.term T, h⟩ => .inl ⟨T, h⟩
    | ⟨.pair p, h⟩ => .inr ⟨p, h⟩
  invFun q := match q with
    | .inl T => ⟨.term T.1, T.2⟩
    | .inr p => ⟨.pair p.1, p.2⟩
  left_inv n := by rcases n with ⟨_ | T | p, h⟩ <;> first | exact h.elim | rfl
  right_inv q := by rcases q with T | p <;> rfl

theorem elementPos_lt {count : ℕ} (g : Fin count) (e : Fin elementBits) :
    elementBits * g.val + e.val < elementBits * count := by
  have := Nat.mul_le_mul_left elementBits (Nat.succ_le_of_lt g.isLt)
  rw [Nat.mul_succ] at this
  omega

/-- The bits of `count` elements of the check field, `elementBits` bits for each element. -/
def elementSplit (K : Constants C E) (count : ℕ) : (Fin (elementBits * count) → Bit) ≃
    (Fin count → E) :=
  (Equiv.arrowCongr ((finProdFinEquiv (m := count) (n := elementBits)).trans
    (finCongr (Nat.mul_comm count elementBits))).symm (Equiv.refl Bit)).trans
    ((Equiv.curry (Fin count) (Fin elementBits) Bit).trans (Equiv.arrowCongr
        (Equiv.refl _) K.encode.symm))

omit [Fintype E] [DecidableEq E] in
theorem elementSplit_apply (K : Constants C E) (count : ℕ) (b : Fin (elementBits * count) → Bit)
    (g : Fin count) : elementSplit K count b g = K.encode.symm fun e => b ⟨elementBits * g.val +
        e.val, elementPos_lt g e⟩ := by
  simp only [elementSplit, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.curry_apply]
  congr 1
  funext e
  exact congrArg b (Fin.ext (by simp [finProdFinEquiv]; ring))

end Draws

end ThresholdLeanXmssSecurity

end
