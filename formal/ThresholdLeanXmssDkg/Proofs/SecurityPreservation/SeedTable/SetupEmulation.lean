module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Partition
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The private table through the seed generation

The honest program of the seed generation calls only cells of its own class, and no `PRG`. So the
real seed generation in `streamWorld` from the merged cache equals the real seed generation of
`tableNet` from the outer cache, with the table merged into the cache.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedEmulation

open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned (isPrivate)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- The cells outside the class of the seed generation. -/
def seedGenOutside (t : ι) : Bool := !decide (IsSeedGenCell prims t)

/-! ## Programs with no private call -/

section Programs

variable (Q : ι → Bool) {κ : Type} {G : OracleSpec κ}

/-- A query of the program of an operator whose local part is no private call. -/
def PartyPublic : (PartySpec (RoSpec hs C) C E G).Domain → Prop
  | .inl (.inl t) => isPrivate prims Q t = false
  | _ => True

/-- A program of an operator that makes no private call on any path. -/
def PublicProg {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E G) α) : Prop :=
  AllQueriesSatisfy p (PartyPublic prims (E := E) (G := G) Q)

/-- A program of `PartyM` that makes no private call on any path. -/
def PublicM {α : Type} (x : PartyM (RoSpec hs C) C E G α) : Prop := PublicProg prims Q x.run

/-- A step whose continuations make no private call. -/
def StepPublic {α : Type} : Step (RoSpec hs C) C E G α → Prop
  | .done _ => True
  | .wait _ k => ∀ m, PublicProg prims Q (k m)
  | .call _ k => ∀ r, PublicProg prims Q (k r)

variable {Q} {prims}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.pure {α : Type} (a : α) : PublicM prims (E := E) (G := G) Q (Pure.pure a : PartyM
    (RoSpec hs C) C E G α) := by
  unfold PublicM PublicProg
  rw [OptionT.run_pure]
  exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.failure {α : Type} : PublicM prims (E := E) (G := G) Q (Alternative.failure : PartyM
    (RoSpec hs C) C E G α) := by
  unfold PublicM PublicProg
  rw [OptionT.run_failure]
  exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.bind {α β : Type} {x : PartyM (RoSpec hs C) C E G α}
    {f : α → PartyM (RoSpec hs C) C E G β} (hx : PublicM prims Q x)
    (hf : ∀ a, PublicM prims Q (f a)) : PublicM prims Q (x >>= f) := by
  unfold PublicM PublicProg at *
  rw [OptionT.run_bind]
  refine allQueriesSatisfy_bind hx fun o => ?_
  cases o with
  | none => exact allQueriesSatisfy_pure _ _
  | some a => exact hf a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.localStep {β : Type} {oa : OracleComp (LocalSpec hs C) β}
    (h : AllQueriesSatisfy oa fun t => isPrivate prims Q t = false) :
    PublicM prims (E := E) (G := G) Q (localStep oa) := by
  unfold PublicM PublicProg Dkg.localStep
  simp only [OptionT.run_lift]
  refine allQueriesSatisfy_bind (AllQueriesSatisfy.simulateQ h fun t ht => ?_) fun _ =>
      allQueriesSatisfy_pure _ _
  rw [ThresholdLeanXmss.Dkg.liftM_query_party]
  exact (allQueriesSatisfy_query_iff (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inl t)) _).2 ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.sample {β : Type} (pc : ProbComp β) :
    PublicM prims (E := E) (G := G) Q (Dkg.localStep (liftComp pc (LocalSpec hs C))) := by
  refine PublicM.localStep (AllQueriesSatisfy.simulateQ
    (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) pc) fun t _ => ?_)
  exact (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inl t) _).2 rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.exchange (outbox : Mail C E) : PublicM prims (G := G) Q
    (Dkg.exchange (hs := RoSpec hs C) outbox) := by
  unfold PublicM PublicProg Dkg.exchange
  simp only [OptionT.run_bind, OptionT.run_lift]
  refine allQueriesSatisfy_bind (allQueriesSatisfy_bind
    ((allQueriesSatisfy_query_iff (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inr outbox)) _).2
      trivial) fun _ => allQueriesSatisfy_pure _ _) fun inbox => ?_
  rcases inbox with _ | x
  · exact allQueriesSatisfy_pure _ _
  · dsimp only [Option.elim]
    split_ifs
    exacts [PublicM.failure (prims := prims) (Q := Q) (E := E) (G := G)
        (α := Mail C E), PublicM.pure (Q := Q)
        (E := E) (G := G) x]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PublicM.require (c : Prop) :
    PublicM prims (E := E) (G := G) Q (Dkg.require (hs := RoSpec hs C) (C := C) c) := by
  unfold Dkg.require
  split_ifs
  · exact PublicM.pure _
  · exact PublicM.failure

end Programs

/-! ## The honest program of the seed generation -/

section Setup

variable {κ : Type} {G : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup hash of `real` in the class of the seed generation calls only cells of the class. -/
theorem setupHash_public (q : SetupQuery C) (hq : isSeedGenQuery q = true)
    (oa : OracleComp (unifSpec + hs) Seed) (h : setupCall prims.real q = some oa) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa)
      fun t => isPrivate prims (seedGenOutside prims) t = false := by
  have hb : IsQueryBoundP (Dkg.liftStreams (C := C) oa)
      (fun t => ¬ isPrivate prims (seedGenOutside prims) t = false) 0 := by
    rw [prims.setup_eq q oa h]
    simp only [liftStreams, simulateQ_map, isQueryBoundP_map_iff]
    refine (isQueryBoundP_query_iff _ _ _).2 fun hn => absurd ?_ hn
    show (!decide (IsSeedGenCell prims (prims.setupCell q))) = false
    rw [decide_eq_true ⟨q, hq, rfl⟩]
    rfl
  exact ((isQueryBoundP_zero_iff _ _).1 hb).mono fun _ h => by simpa using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem deriveKeys_public (i : C.Party) (view : C.Party → Parts C) :
    AllQueriesSatisfy (deriveKeys prims.hash .seedGen i view)
      fun t => isPrivate prims (seedGenOutside prims) t = false := by
  have hd : ∀ k l, AllQueriesSatisfy (prims.hash.derive .seedGen k l)
      fun t => isPrivate prims (seedGenOutside prims) t = false :=
    fun k l => setupHash_public prims (.derive .seedGen k l) rfl _ rfl
  unfold deriveKeys
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_bind
    (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun T => ?_) _) fun _ =>
    allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun j => ?_) _)
      fun _ => allQueriesSatisfy_pure _ _
  · exact hd _ _
  · split_ifs
    · exact hd _ _
    · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · exact hd _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitRevealEcho_public (i : C.Party) (own : Parts C) :
    PublicM prims (E := E) (G := G) (seedGenOutside prims)
      (commitRevealEcho prims.hash .seedGen i own) := by
  have hc : ∀ a b l, AllQueriesSatisfy (prims.hash.commit .seedGen a b l)
      fun t => isPrivate prims (seedGenOutside prims) t = false :=
    fun a b l => setupHash_public prims (.commit .seedGen a b l) rfl _ rfl
  have hshared : ∀ l, AllQueriesSatisfy (prims.hash.sharedKeys .seedGen l)
      fun t => isPrivate prims (seedGenOutside prims) t = false :=
    fun l => setupHash_public prims (.sharedKeys .seedGen l) rfl _ rfl
  unfold commitRevealEcho
  refine PublicM.bind (PublicM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
      (fun _ => hc _ _ _) _)) fun commitments => ?_
  refine PublicM.bind (PublicM.exchange _) fun committed => ?_
  refine PublicM.bind (PublicM.exchange _) fun revealed => ?_
  refine PublicM.bind (PublicM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
      (fun _ => hc _ _ _) _)) fun opens => ?_
  refine PublicM.bind (PublicM.require _) fun _ => ?_
  refine PublicM.bind (PublicM.localStep (deriveKeys_public prims _ _)) fun keys => ?_
  refine PublicM.bind (PublicM.localStep (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _
      (fun _ => hshared _) _)) fun shared => ?_
  refine PublicM.bind (PublicM.exchange _) fun received => ?_
  refine PublicM.bind (PublicM.require _) fun _ => ?_
  exact PublicM.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest program of the seed generation from its parts makes no call outside the class. -/
theorem seedGenWith_public (i : C.Party) (own : Parts C) :
    PublicM prims (E := E) (G := G) (seedGenOutside prims) (seedGenWith prims.hash i own) :=
  PublicM.bind (commitRevealEcho_public prims _ _) fun _ => PublicM.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest program of the seed generation makes no call outside the class. -/
theorem seedGen_public (i : C.Party) :
    PublicM prims (E := E) (G := G) (seedGenOutside prims) (seedGen prims.hash i) :=
  PublicM.bind (PublicM.sample _) fun own => seedGenWith_public prims i own

end Setup

/-! ## The honest steps on the free copy -/

section Honest

variable (Q : ι → Bool) {κ : Type} {G : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The local steps of a program with no private call make no private call. -/
theorem advance_public {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α))
    (hp : PublicProg prims Q p) :
    AllQueriesSatisfy (advance p) fun t => isPrivate prims Q t = false := by
  induction p using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [PublicProg, allQueriesSatisfy_query_bind_iff] at hp
    rcases t with (t | outbox) | input
    · change AllQueriesSatisfy
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun r => advance (k r)) _
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff
          (spec := LocalSpec hs C) t _).2 hp.1)
        fun r => ih r (hp.2 r)
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `advance` of a program with no private call stops at a step whose continuations make no private
call. -/
theorem advance_stepPublic {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α))
    (hp : PublicProg prims Q p) :
    ∀ z ∈ support (advance p), StepPublic prims Q z := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro z hz
    change z ∈ support (pure (Step.done x) : OracleComp (LocalSpec hs C) _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    trivial
  | query_bind t k ih =>
    intro z hz
    rw [PublicProg, allQueriesSatisfy_query_bind_iff] at hp
    rcases t with (t | outbox) | input
    · change z ∈ support
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun r => advance
            (k r)) at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      exact ih r (hp.2 r) z hz
    · change z ∈ support (pure (Step.wait outbox k) : OracleComp (LocalSpec hs C) _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hp.2
    · change z ∈ support (pure (Step.call input k) : OracleComp (LocalSpec hs C) _) at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hp.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A local computation with no private call makes only `WorldSafe Q` queries on the free copy, when
each stream key is private. -/
theorem free_worldSafe (hQ : ∀ k, Q (prims.streamCell k) = true) {β : Type}
    {oa : OracleComp (LocalSpec hs C) β}
    (h : AllQueriesSatisfy oa fun t => isPrivate prims Q t = false) :
    AllQueriesSatisfy (worldRoles.honest oa) (SeedPartition.WorldSafe Q prims) := by
  refine AllQueriesSatisfy.simulateQ h fun t ht => ?_
  refine (allQueriesSatisfy_query_iff (spec := WorldSpec (RoSpec hs C)) (.inr t) _).2 ?_
  rcases t with n | q | x
  · exact ht
  · exact ht
  · simp [isPrivate, hQ] at ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem advance_worldSafe (hQ : ∀ k, Q (prims.streamCell k) = true) {α : Type}
    (p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α)) (hp : PublicProg prims Q p) :
    AllQueriesSatisfy (worldRoles.honest (advance p)) (SeedPartition.WorldSafe Q prims) :=
  free_worldSafe prims Q hQ (advance_public prims Q p hp)

end Honest

/-! ## The private table of `tableNet` through a phase -/

section Phase

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem seedGenOutside_streamKey (k : Seed) : seedGenOutside prims (prims.streamCell k) = true := by
  show (!decide (IsSeedGenCell prims (prims.setupCell (.streamKey k)))) = true
  rw [decide_eq_false]
  · rfl
  · rintro ⟨q, hq, heq⟩
    rw [prims.setupCell_injective heq] at hq
    simp [isSeedGenQuery] at hq

/-- The handler of `tableNet` is the handler of the private table of the cells outside the class. -/
theorem tableLocal_eq : DkgSecurityProof.tableLocal (C := C) prims =
    DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims) := by
  funext t
  rcases t with n | q | x
  · rfl
  · by_cases hq : IsSeedGenCell prims q
    · simp [DkgSecurityProof.tableLocal, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
        seedGenOutside, hq]
      rfl
    · simp [DkgSecurityProof.tableLocal, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
        seedGenOutside, hq]
      rfl
  · have hx := seedGenOutside_streamKey prims x.1.2
    simp only [DkgSecurityProof.tableLocal, DkgCorrectnessProof.Partitioned.tableLocal, isPrivate,
      hx, ↓reduceIte]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem adversary_map {α β : Type} (f : α → β) (oa : OracleComp (LocalSpec hs C) α) :
    worldRoles.adversary (f <$> oa) = f <$> worldRoles.adversary oa := by
  rw [map_eq_bind_pure_comp, ThresholdLeanXmssSecurity.adversary_bind, map_eq_bind_pure_comp]
  rfl

theorem tableNet_round (net : NetAdversary (RoSpec hs C) C E)
    (st : net.State × hs.QueryCache)
    (sent : C.Party → C.Party → Option (Msg E)) :
    (tableNet prims net).round st sent =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (simulateQ (DkgCorrectnessProof.Partitioned.tableLocal
          prims (seedGenOutside prims)) (net.round st.1 sent)).run st.2 := by
  simp only [tableNet, tableLocal_eq, map_eq_bind_pure_comp]
  rfl

theorem tableNet_start (net : NetAdversary (RoSpec hs C) C E)
    :
    (tableNet prims net).start = (simulateQ (DkgCorrectnessProof.Partitioned.tableLocal
        prims (seedGenOutside prims)) (net.start)).run ∅ := by
  simp only [tableNet, tableLocal_eq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem nextSteps_worldSafe {α : Type} (D : C.Coalition) (steps : C.Party → Step
    (RoSpec hs C) C E RealSpec α)
    (hsteps : ∀ i, StepPublic prims (seedGenOutside prims) (steps i))
        (sent : C.Party → C.Party → Option
        (Msg E)) :
    AllQueriesSatisfy (DkgCorrectnessProof.UsedHit.nextSteps D steps sent)
        (SeedPartition.WorldSafe (seedGenOutside prims) prims) := by
  refine DkgCorrectnessProof.UsedHit.sequenceFin_setup _ fun j => ?_
  have hj := hsteps j
  split
  · exact allQueriesSatisfy_pure _ _
  · rename_i heq
    rw [heq] at hj
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · exact advance_worldSafe prims _ (seedGenOutside_streamKey prims) _ (hj _)
  · exact allQueriesSatisfy_pure _ _

theorem stepRound_coupling (D : C.Coalition) (net : NetAdversary
    (RoSpec hs C) C E) {α : Type}
    (st : net.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
        (hsteps : ∀ i, StepPublic prims (seedGenOutside prims) (steps i))
    (s p : hs.QueryCache) (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) (stepRound worldRoles D net st steps)).run
        (SeedPartition.merge (seedGenOutside prims) s p, H) =
      (fun z => ((z.1.1.1, z.1.2.1, z.1.2.2), (SeedPartition.merge
          (seedGenOutside prims) z.2 z.1.1.2, H)))
          <$>
        (simulateQ (prims.worldAnswer)
          (stepRound worldRoles D (tableNet prims net)
              (st, p) steps)).run s := by
  rw [DkgCorrectnessProof.UsedHit.stepRound_real D net st steps,
    DkgCorrectnessProof.UsedHit.stepRound_real D (tableNet prims net) (st, p) steps, simulateQ_bind,
    StateT.run_bind, simulateQ_bind, StateT.run_bind, SeedPartition.adversary_coupling
        (seedGenOutside prims) prims D,
    tableNet_round]
  erw [adversary_map, simulateQ_map, StateT.run_map]
  rw [bind_map_left, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  rw [simulateQ_bind, StateT.run_bind, SeedPartition.simulate_frame (seedGenOutside prims) prims D
    (nextSteps_worldSafe prims D steps hsteps _)]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
      bind_map_left]

/-- Each next step of a round of steps with no private call has no private call. -/
theorem stepRound_stepPublic (D : C.Coalition) (A : NetAdversary
    (RoSpec hs C) C E) {α : Type}
    (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
        (hsteps : ∀ i, StepPublic prims (seedGenOutside prims) (steps i))
    (s : hs.QueryCache) (z : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) ×
        (C.Party → C.Party → Option (Msg E))) ×
      hs.QueryCache)
    (hz : z ∈ support ((simulateQ (prims.worldAnswer) (stepRound worldRoles D A st steps)).run s)) :
    ∀ i, StepPublic prims (seedGenOutside prims) (z.1.2.1 i) := by
  have h1 : z.1 ∈ support (stepRound worldRoles D A st steps) := by
    refine support_simulateQ_run'_subset (prims.worldAnswer) _ s ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨z, hz, rfl⟩
  rw [DkgCorrectnessProof.UsedHit.stepRound_real, mem_support_bind_iff] at h1
  obtain ⟨r, -, h1⟩ := h1
  rw [mem_support_bind_iff] at h1
  obtain ⟨steps', hsteps', h1⟩ := h1
  rw [support_pure, Set.mem_singleton_iff] at h1
  rw [h1]
  intro i
  change StepPublic prims (seedGenOutside prims) (steps' i)
  have hi := mem_support_sequenceFin_oc _ steps' hsteps' i
  have hpi := hsteps i
  revert hi hpi
  cases steps i with
  | done out =>
    intro hi _
    simp only [support_pure, Set.mem_singleton_iff] at hi
    rw [hi]
    trivial
  | wait outbox resume =>
    intro hi hpi
    dsimp only at hi
    split_ifs at hi
    · simp only [support_pure, Set.mem_singleton_iff] at hi
      rw [hi]
      trivial
    · exact advance_stepPublic prims (seedGenOutside prims) _ (hpi _) _
        (support_simulateQ_subset _ _ hi)
  | call input resume => exact input.elim

/-- The rounds of a phase in `streamWorld` from the merged cache equal the rounds of `tableNet` from
the outer cache with the table in its state, with the table merged into the cache. -/
theorem executeRounds_coupling (D : C.Coalition) (net : NetAdversary
    (RoSpec hs C) C E) {α : Type} :
    ∀ (fuel : ℕ) (st : net.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
        (∀ i, StepPublic prims (seedGenOutside prims) (steps i)) →
      ∀ (s p : hs.QueryCache) (H : HiddenCache C),
        (simulateQ (streamWorld prims D) (executeRounds worldRoles D net fuel st steps)).run
            (SeedPartition.merge (seedGenOutside prims) s p, H) =
          (fun z => ((z.1.1.1, z.1.2), (SeedPartition.merge (seedGenOutside prims) z.2 z.1.1.2,
              H))) <$>
            (simulateQ (prims.worldAnswer)
              (executeRounds worldRoles D (tableNet prims net) fuel
                  (st, p) steps)).run s
  | 0, st, steps, _, s, p, H => by simp [executeRounds]
  | fuel + 1, st, steps, hsteps, s, p, H => by
    simp only [executeRounds]
    split_ifs with h
    · simp
    · rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        stepRound_coupling prims D net st steps hsteps s p H, bind_map_left, map_bind]
      refine bind_congr_of_forall_mem_support _ fun z hz => ?_
      exact executeRounds_coupling D net fuel z.1.1.1 z.1.2.1
        (stepRound_stepPublic prims D _ _ steps hsteps s z hz) z.2 z.1.1.2 H

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem startSteps_worldSafe {α : Type} (D : C.Coalition) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (hprog : ∀ i, PublicM prims (seedGenOutside prims) (program i)) :
    AllQueriesSatisfy (startSteps worldRoles D program) (SeedPartition.WorldSafe
        (seedGenOutside prims) prims) :=
        by
  refine DkgCorrectnessProof.UsedHit.sequenceFin_setup _ fun i => ?_
  split_ifs
  · exact allQueriesSatisfy_pure _ _
  · exact advance_worldSafe prims _ (seedGenOutside_streamKey prims) _ (hprog i)

theorem startSteps_stepPublic {α : Type} (D : C.Coalition) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (hprog : ∀ i, PublicM prims (seedGenOutside prims) (program i)) (s : hs.QueryCache)
    (z : (C.Party → Step (RoSpec hs C) C E RealSpec α) × hs.QueryCache)
    (hz : z ∈ support ((simulateQ (prims.worldAnswer) (startSteps worldRoles D program)).run s)) :
    ∀ i, StepPublic prims (seedGenOutside prims) (z.1 i) := by
  have h1 : z.1 ∈ support (startSteps worldRoles D program) := by
    refine support_simulateQ_run'_subset (prims.worldAnswer) _ s ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨z, hz, rfl⟩
  intro i
  have hi := mem_support_sequenceFin_oc _ z.1 h1 i
  split_ifs at hi
  · simp only [support_pure, Set.mem_singleton_iff] at hi
    rw [hi]
    trivial
  · exact advance_stepPublic prims (seedGenOutside prims) _ (hprog i) _
      (support_simulateQ_subset _ _ hi)

/-- A phase in `streamWorld` from the merged cache equals the phase of `tableNet` from the outer
cache with the table in its state, with the table merged into the cache. -/
theorem executePhase_coupling (D : C.Coalition) (net : NetAdversary
    (RoSpec hs C) C E) {α : Type} (fuel : ℕ)
    (st : net.State) (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
        (hprog : ∀ i, PublicM prims (seedGenOutside prims) (program i))
    (s p : hs.QueryCache) (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) (executePhase worldRoles D net fuel st program)).run
        (SeedPartition.merge (seedGenOutside prims) s p, H) =
      (fun z => ((z.1.1.1, z.1.2), (SeedPartition.merge (seedGenOutside prims) z.2 z.1.1.2, H))) <$>
        (simulateQ (prims.worldAnswer)
          (executePhase worldRoles D (tableNet prims net) fuel
              (st, p) program)).run s := by
  unfold executePhase
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
    SeedPartition.simulate_frame (seedGenOutside prims) prims D
        (startSteps_worldSafe prims D program hprog),
        bind_map_left, map_bind]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  exact executeRounds_coupling prims D net fuel st z.1 (startSteps_stepPublic prims D program hprog
      s z hz) z.2 p H

/-- The real seed generation in `streamWorld` from the merged cache equals the real seed generation
of `tableNet` from the outer cache, with the table merged into the cache. -/
theorem realExecution_coupling (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (s : hs.QueryCache) (H : HiddenCache C) :
    (simulateQ (streamWorld prims D) (realExecution D net setupRounds
        (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
            (Tsig.Keys C)))
            (fun _ => ()))).run
        (SeedPartition.merge (seedGenOutside prims) s ∅, H) =
      (fun w => ((w.1.1.1, w.1.2), (SeedPartition.merge (seedGenOutside prims) w.2 w.1.1.2, H))) <$>
        (simulateQ (prims.worldAnswer) (realExecution D (tableNet prims net) setupRounds
          (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
              (Tsig.Keys C)))
              (fun _ => ()))).run s := by
  unfold realExecution
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
    SeedPartition.adversary_coupling (seedGenOutside prims) prims D, bind_map_left, map_bind]
  erw [tableNet_start]
  refine bind_congr fun w => ?_
  exact executePhase_coupling prims D net setupRounds w.1.1 _
      (fun i => seedGen_public prims i) w.2 w.1.2 H

end Phase

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedEmulation
