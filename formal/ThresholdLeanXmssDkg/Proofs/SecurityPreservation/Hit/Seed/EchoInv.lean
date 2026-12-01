module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoBound
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The invariant of the shared key cells before the block of round 2

`CacheInv` holds at the empty start.
A call keeps it unless it is a free call of `H` or a programming call at a shared key cell of
the seed generation (`compWorld_step_inv`).
The prefix and the head of the seed generation make no such call.
So `PreInv` holds (`preInv`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- A free call of `H` at a shared key cell of the seed generation. -/
def FreeSk (prims : Primitives hs C) : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t =>
  ∃ L, t = .inr (.inr (.inl (prims.setupCell (.sharedKeys .seedGen L))))

/-- A programming call at a shared key cell of the seed generation. -/
def ProgSk (prims : Primitives hs C) : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t =>
  ∃ L v, t = .inl (.inr ⟨.inl (prims.setupCell (.sharedKeys .seedGen L)), v⟩)

section Step

variable (prims : Primitives hs C) (D : C.Coalition)

/-- The cache cell that a local call can write. -/
def localCell : (LocalSpec hs C).Domain → Option ι
  | .inl _ => none
  | .inr (.inl q) => some q
  | .inr (.inr x) => some (prims.streamCell x.1.2)

theorem localAnswer_keep_other (t : (LocalSpec hs C).Domain) (c : hs.QueryCache) (q' : ι)
    (hq : localCell prims t ≠ some q') :
    ∀ z ∈ support ((prims.localAnswer t).run c), z.2 q' = c q' := by
  intro z hz
  rcases t with n | q | x
  · simp only [Primitives.localAnswer, QueryImpl.add_apply_inl, unifFwdImpl,
      QueryImpl.liftTarget_apply, StateT.run_monadLift, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · exact hashAnswer_keep_other prims q q' (fun e => hq (by rw [e]; rfl)) c z hz
  · change z ∈ support ((prims.prgAnswer x).run c) at hz
    simp only [Primitives.prgAnswer, StateT.run_bind, support_bind, Set.mem_iUnion,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact hashAnswer_keep_other prims _ q' (fun e => hq (by rw [e]; rfl)) c r hr

omit [∀ t, SampleableType (hs.Range t)] in
theorem programAnswer_keep (p : (t : (RoSpec hs C).Domain) × (RoSpec hs C).Range t)
    (c : hs.QueryCache) (q' : ι) (hq : p.1 ≠ .inl q') :
    ∀ z ∈ support ((prims.programAnswer p).run c), z.2 q' = c q' := by
  intro z hz
  obtain ⟨q | x, u⟩ := p
  · have hne : q' ≠ q := fun e => hq (by rw [e])
    change z ∈ support ((Dkg.programAnswer prims.fixed ⟨q, u⟩).run c) at hz
    simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]
      exact QueryCache.cacheQuery_of_ne _ _ hne
  · simp only [Primitives.programAnswer, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]

theorem loggedWorld_keep_shared (t : (WorldSpec (RoSpec hs C)).Domain) (h1 : ¬ ProgSk prims t)
    (h2 : ¬ FreeSk prims t) (s : LogState hs C) (L : List Seed)
    (hL : prims.setupCell (.sharedKeys .seedGen L) ∉ countedCells t) :
    ∀ z ∈ support ((loggedWorld prims D t).run s),
      z.2.1.1 (prims.setupCell (.sharedKeys .seedGen L)) =
        s.1.1 (prims.setupCell (.sharedKeys .seedGen L)) := by
  intro z hz
  simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hsk : ∀ x : StreamInput C, localCell prims (.inr (.inr x)) ≠
      some (prims.setupCell (.sharedKeys .seedGen L)) := fun x e => by
    simp only [localCell, Option.some.injEq] at e
    exact absurd (prims.setupCell_injective e) (by simp)
  rcases t with ((n | q | x) | ⟨pq, pv⟩) | (n | q | x)
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact localAnswer_keep_other prims (.inl n) _ _ (by simp [localCell]) r' hr'
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine localAnswer_keep_other prims (.inr (.inl q)) _ _ (fun e => hL ?_) r' hr'
    simp only [localCell, Option.some.injEq] at e
    simp [countedCells, e]
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact localAnswer_keep_other prims (.inr (.inr x)) _ _ (hsk x) r' hr'
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine programAnswer_keep prims ⟨pq, pv⟩ _ _ (fun e => h1 ?_) r' hr'
    change pq = _ at e
    subst e
    exact ⟨L, pv, rfl⟩
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact localAnswer_keep_other prims (.inl n) _ _ (by simp [localCell]) r' hr'
  · simp only [streamWorld, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine localAnswer_keep_other prims (.inr (.inl q)) _ _ (fun e => h2 ⟨L, ?_⟩) r' hr'
    simp only [localCell, Option.some.injEq] at e
    rw [e]
  · simp only [streamWorld] at hr
    split_ifs at hr
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', -, rfl⟩ := hr
      rfl
    · simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      exact localAnswer_keep_other prims (.inr (.inr x)) _ _ (hsk x) r' hr'

theorem loggedWorld_step_inv (t : (WorldSpec (RoSpec hs C)).Domain) (h1 : ¬ ProgSk prims t)
    (h2 : ¬ FreeSk prims t) (s : LogState hs C) (hinv : CacheInv prims s) :
    ∀ z ∈ support ((loggedWorld prims D t).run s), CacheInv prims z.2 := by
  intro z hz L hL
  have hlog := loggedWorld_log prims D t s z hz
  rw [hlog]
  by_cases hc : prims.setupCell (.sharedKeys .seedGen L) ∈ countedCells t
  · exact List.mem_append_right _ hc
  · rw [loggedWorld_keep_shared prims D t h1 h2 s L hc z hz] at hL
    exact List.mem_append_left _ (hinv L hL)

theorem compWorld_step_inv (parts : C.Party → Parts C) (seed : C.Term → Seed)
    (t : (WorldSpec (RoSpec hs C)).Domain) (h1 : ¬ ProgSk prims t) (h2 : ¬ FreeSk prims t)
    (s : LogState hs C) (hinv : CacheInv prims s) :
    ∀ z ∈ support ((compWorld prims D parts seed t).run s), CacheInv prims z.2 := by
  intro z hz
  by_cases ht : ∃ q T, t = .inr (.inr (.inl q)) ∧ hiddenTermOf prims D parts q = some T
  · obtain ⟨q, T, rfl, hT⟩ := ht
    rw [compWorld_some prims D parts seed hT] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hinv
  · rw [compWorld_of_ne prims D parts seed t (ne_of_not_some prims D parts ht)] at hz
    exact loggedWorld_step_inv prims D _ h1 h2 s hinv z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem allQ_of_noCall {α : Type} {p : (WorldSpec (RoSpec hs C)).Domain → Prop}
    {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : NoCall p oa) : AllQueriesSatisfy oa fun t => ¬ p t :=
  (isQueryBoundP_zero_iff _ _).1 ((isQueryBoundP_congr_pred fun _ => not_not).2
      ((noCall_iff _ _).1 h))

theorem compWorld_run_inv (parts : C.Party → Parts C) (seed : C.Term → Seed) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (h1 : NoCall (ProgSk prims) oa) (h2 : NoCall
        (FreeSk prims) oa) :
    ∀ s, CacheInv prims s → ∀ z ∈ support ((simulateQ (compWorld prims D parts seed) oa).run s),
        CacheInv prims z.2 := by
  have a1 := allQ_of_noCall h1
  have a2 := allQ_of_noCall h2
  clear h1 h2
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hinv z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hinv
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at a1 a2
    intro s hinv z hz
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact ih p.1 (a1.2 p.1) (a2.2 p.1) p.2 (compWorld_step_inv prims D parts seed t a1.1 a2.1 s
        hinv p hp) z hz

theorem loggedWorld_run_inv {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (h1 : NoCall
    (ProgSk prims) oa)
    (h2 : NoCall (FreeSk prims) oa) :
    ∀ s, CacheInv prims s → ∀ z ∈ support ((simulateQ (loggedWorld prims D) oa).run s), CacheInv
        prims z.2 := by
  have a1 := allQ_of_noCall h1
  have a2 := allQ_of_noCall h2
  clear h1 h2
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hinv z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hinv
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at a1 a2
    intro s hinv z hz
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact ih p.1 (a1.2 p.1) (a2.2 p.1) p.2 (loggedWorld_step_inv prims D t a1.1 a2.1 s hinv p hp) z
        hz

end Step

/-! ## The calls before the block -/

section Calls

open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Collision (noProgram_adversary noProgram_free)

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noFreeSk_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    NoCall (FreeSk prims) (worldRoles.adversary oa) := by
  rw [noCall_iff]
  exact Vote.adversary_isQueryBoundP (FreeSk prims) oa 0
    ((isQueryBoundP_congr_pred fun _ => not_not).1 ((isQueryBoundP_zero_iff _ _).2
      (allQueriesSatisfy_of_forall (fun _ ⟨_, h⟩ => by cases h) oa)))

/-- A local call that is no call of `H` at a shared key cell of the seed generation. -/
def LocalNoSk (t : (LocalSpec hs C).Domain) : Prop :=
  ∀ L, t ≠ .inr (.inl (prims.setupCell (.sharedKeys .seedGen L)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noFreeSk_free {β : Type} (oa : OracleComp (LocalSpec hs C) β)
    (h : AllQueriesSatisfy oa (LocalNoSk prims)) : NoCall (FreeSk prims) (free oa) := by
  rw [noCall_iff]
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>=
          fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2
      ⟨Or.inl ?_, fun u => by simpa using ih u (h.2 u)⟩
    rintro ⟨L, hL⟩
    cases hL
    exact h.1 L rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localNoSk_liftComp_prob {β : Type} (p : ProbComp β) :
    AllQueriesSatisfy (liftComp p (LocalSpec hs C)) (LocalNoSk prims) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [liftComp_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [liftComp_bind]
    refine allQueriesSatisfy_bind ?_ fun a => ih a
    have e : liftComp (liftM (OracleSpec.query t) : ProbComp _) (LocalSpec hs C) =
        (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inl t)) :
          OracleComp (LocalSpec hs C) _) := by
      simp
      rfl
    rw [e, allQueriesSatisfy_query_iff]
    intro L hL
    cases hL

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localNoSk_of_avoid {β : Type} (oa : OracleComp (LocalSpec hs C) β)
    (h : AllQueriesSatisfy oa (LocalAvoid hs (SharedCell prims))) :
    AllQueriesSatisfy oa (LocalNoSk prims) :=
  h.mono fun t ht L hL => by
    subst hL
    exact ht ⟨L, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgSk_of_noProgram {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : NoCall WorldProgramQuery oa) : NoCall (ProgSk prims) oa :=
  noCall_mono _ (fun t ⟨L, v, ht⟩ => by subst ht; trivial) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noFreeSk_observe {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    NoCall (FreeSk prims) (observe oa) := by
  rw [observe_eq]
  exact noFreeSk_adversary prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_program_derive (q : SetupQuery C) (v : Seed)
    (hq : ¬ SharedCell prims (prims.setupCell q)) :
    NoCall (FreeSk prims) (programSeed prims q v) ∧ NoCall (ProgSk prims)
        (programSeed prims q v) := by
  have e : programSeed prims q v = OracleComp.lift (OracleSpec.query (spec := WorldSpec
      (RoSpec hs C))
      (.inl (.inr ⟨.inl (prims.setupCell q), (prims.setupEquiv q).symm v⟩))) := by
    unfold programSeed program counted
    rw [simulateQ_spec_query]
    rfl
  rw [e]
  refine ⟨noCall_query _ _ ?_, noCall_query _ _ ?_⟩
  · rintro ⟨L, h⟩
    cases h
  · rintro ⟨L, w, h⟩
    simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    exact hq ⟨L, h.1⟩

variable {E : Type} (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_dealtPrefix [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (A : Adversary
    (RoSpec hs C) C E) :
    NoCall (FreeSk prims) (dealtPrefix A) ∧ NoCall (ProgSk prims) (dealtPrefix A) := by
  unfold dealtPrefix
  refine ⟨noCall_bind _ (noFreeSk_observe prims _) fun _ =>
      noCall_bind _ (noFreeSk_free prims _ (localNoSk_liftComp_prob prims _))
    fun _ => noCall_bind _ (noFreeSk_free prims _ (localNoSk_liftComp_prob prims _)) fun _ =>
      noCall_pure _ _,
    noProgSk_of_noProgram prims (noCall_bind _ (noProgram_observe _) fun _ =>
      noCall_bind _ (noProgram_free _)
      fun _ => noCall_bind _ (noProgram_free _) fun _ => noCall_pure _ _)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_commitDraws (parts : C.Party → Parts C) :
    NoCall (FreeSk prims) (commitDraws prims D parts) ∧
      NoCall (ProgSk prims) (commitDraws prims D parts) := by
  unfold commitDraws
  refine ⟨noCall_sequenceFin _ _ fun i => ?_,
    noProgSk_of_noProgram prims (noCall_sequenceFin _ _ fun i => ?_)⟩
  · split_ifs
    · exact noCall_pure _ _
    · refine noFreeSk_free prims _ (localNoSk_of_avoid prims _ (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun j => ?_) _))
      exact avoid_liftComp_roSetup prims _ _ fun ⟨L, h⟩ => by
        have := prims.setupCell_injective h; simp [commitAddress] at this
  · split_ifs
    · exact noCall_pure _ _
    · exact noProgram_free _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_programBlock (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    NoCall (FreeSk prims) (programBlock prims D log sent publicParam dealt parts) ∧
      NoCall (ProgSk prims) (programBlock prims D log sent publicParam dealt parts) := by
  have hd : ∀ (k : KeyKind) (l : List Seed),
      ¬ SharedCell prims (prims.setupCell (.derive .seedGen k l)) :=
    fun _ _ ⟨L, h⟩ => by have := prims.setupCell_injective h; cases this
  unfold programBlock
  refine ⟨noCall_bind _ (noFreeSk_free prims _ (localNoSk_liftComp_prob prims _)) fun _ =>
      noCall_bind _ (noCall_program_derive prims _ _ (hd _ _)).1 fun _ =>
      noCall_bind _ (noCall_mapM _ _ _ fun T => ?_) fun _ =>
      noCall_bind _ (noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_) fun _ => noCall_pure
          _ _,
    noCall_bind _ (noProgSk_of_noProgram prims (noProgram_free _)) fun _ =>
      noCall_bind _ (noCall_program_derive prims _ _ (hd _ _)).2 fun _ =>
      noCall_bind _ (noCall_mapM _ _ _ fun T => ?_) fun _ =>
      noCall_bind _ (noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_) fun _ => noCall_pure
          _ _⟩
  · split
    · exact (noCall_program_derive prims _ _ (hd _ _)).1
    · exact noCall_pure _ _
  · split_ifs
    · exact (noCall_program_derive prims _ _ (hd _ _)).1
    · exact noCall_pure _ _
  · split
    · exact (noCall_program_derive prims _ _ (hd _ _)).2
    · exact noCall_pure _ _
  · split_ifs
    · exact (noCall_program_derive prims _ _ (hd _ _)).2
    · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_seedHead (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs)
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    NoCall (FreeSk prims) (seedHead prims D net state early publicParam dealt parts) ∧
      NoCall (ProgSk prims) (seedHead prims D net state early publicParam dealt parts) := by
  unfold seedHead
  refine ⟨noCall_bind _ (noCall_commitDraws prims D parts).1 fun _ =>
      noCall_bind _ (noFreeSk_observe prims _) fun _ =>
      noCall_bind _ (noCall_programBlock prims D _ _ _ _ _).1 fun _ => ?_,
    noCall_bind _ (noCall_commitDraws prims D parts).2 fun _ =>
      noCall_bind _ (noProgSk_of_noProgram prims (noProgram_observe _))
      fun _ => noCall_bind _ (noCall_programBlock prims D _ _ _ _ _).2 fun _ => ?_⟩
  · split_ifs <;> first
      | exact noCall_pure _ _
      | exact noCall_bind _ (noFreeSk_adversary prims _) fun _ => noCall_pure _ _
  · split_ifs <;> first
      | exact noCall_pure _ _
      | exact noCall_bind _ (noProgSk_of_noProgram prims (noProgram_adversary _)) fun _ =>
          noCall_pure _ _

end Calls

/-! ## `PreInv` -/

section Inv

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C)

/-- The state at the end of the head of `preRun` has `CacheInv`. -/
theorem preInv : PreInv (E := E) prims := by
  intro D A z hz
  simp only [headRun, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, seed, -, e, he, rfl⟩ := hz
  have h0 : CacheInv prims ((∅, ∅), []) := fun L hL => absurd rfl hL
  have hx' := loggedWorld_run_inv prims D _ (noCall_dealtPrefix prims A).2
    (noCall_dealtPrefix prims A).1 _ h0 x hx
  exact compWorld_run_inv prims D _ _ _ (noCall_seedHead prims D _ _ _ _ _ _).2
    (noCall_seedHead prims D _ _ _ _ _ _).1 _ hx' e he

end Inv

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
