module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.ListShiftLaw
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepCommitWalk

/-!
# The law of the round-2 mail under a change of the honest commit cells

`midCommitLaw` proves `MidCommitLaw`. The round-2 mail reads an honest commit answer only at
corrupt receivers and through abort tags, so the answer can be zero. A free call with an unused
answer at a commit cell then drops in `loggedWorld` with no change of the law. `CtxEq` carries one
law of the result through `bind`, `mapM` and `sequenceFin`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof (mainCell loggedWorld_freeHash
    loggedWorld_countedHash)
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-- A commit cell of the seed generation. -/
def CommitCell (prims : Primitives hs C) (c : ι) : Prop :=
  ∃ i j r, c = prims.setupCell (.commit .seedGen i j r)

/-! ## A dropped read in `loggedWorld` -/

section Drop

variable (prims : Primitives hs C) (D : C.Coalition)

theorem loggedWorld_read {X : SetupQuery C} (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : t = .inl (.inl (.inr (.inl (prims.setupCell X)))) ∨ t = .inr (.inr (.inl
        (prims.setupCell X))))
    (w : LogState hs C) (hw : w.1.1 (prims.setupCell X) = none) :
    (loggedWorld prims D t).run w = ($ᵗ hs.Range (prims.setupCell X)) >>= fun u =>
      (loggedWorld prims D t).run (putLog prims X (some (prims.setupEquiv X u)) w) := by
  have e : ∀ (u : hs.Range (prims.setupCell X)) (cache : hs.QueryCache),
      (hs.randomOracle (prims.setupCell X)).run (putAt prims X (some
          (prims.setupEquiv X u)) cache) =
        pure (u, putAt prims X (some (prims.setupEquiv X u)) cache) := by
    intro u cache
    rw [randomOracle.run_eq, putAt_self]
    simp
  rcases ht with rfl | rfl
  · simp only [loggedWorld_countedHash, prims.hashAnswer_setupCell, putLog, e, map_pure]
    rw [randomOracle.run_eq, hw]
    simp only [map_bind, map_pure, cacheQuery_eq_putAt prims hw]
  · simp only [loggedWorld_freeHash, prims.hashAnswer_setupCell, putLog, e, map_pure]
    rw [randomOracle.run_eq, hw]
    simp only [map_bind, map_pure, cacheQuery_eq_putAt prims hw]

/-- A free call at a commit cell whose answer is not used drops, when no later call programs the
cell.
The law of the result does not change, from each world state. -/
theorem wp_loggedWorld_drop {c : ι} (hq : CommitCell prims c) {α : Type} (G : α → ℝ≥0∞)
    (k : OracleComp (WorldSpec (RoSpec hs C)) α) (hk : NoCall (OffCall prims D
        (CommitCell prims)) k)
    (w : LogState hs C) :
    wp ((simulateQ (loggedWorld prims D)
        ((liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr (.inl c)))) :
          OracleComp (WorldSpec (RoSpec hs C)) (hs.Range c)) >>= fun _ => k)).run w)
      (fun z => G z.1) = wp ((simulateQ (loggedWorld prims D) k).run w) (fun z => G z.1) := by
  obtain ⟨i, j, r, rfl⟩ := hq
  have hfam : CommitCell prims (prims.setupCell (.commit .seedGen i j r)) := ⟨i, j, r, rfl⟩
  have hX : ∀ k', (SetupQuery.commit .seedGen i j r : SetupQuery C) ≠ .streamKey k' := fun _ h =>
      by cases h
  generalize (SetupQuery.commit .seedGen i j r : SetupQuery C) = X at hX hfam ⊢
  simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query, liftM, monadLift_self,
      wp_bind]
  rw [loggedWorld_freeHash, prims.hashAnswer_setupCell, randomOracle.run_eq]
  cases hc : w.1.1 (prims.setupCell X) with
  | some v => simp [Prod.mk.eta]
  | none =>
    simp only [map_bind, map_pure, wp_bind, wp_pure, cacheQuery_eq_putAt prims hc]
    refine wp_dropWrite (loggedWorld prims D) (fun w u => putLog prims X (some
        (prims.setupEquiv X u)) w)
      (fun w => w.1.1 (prims.setupCell X) = none)
      (fun t => t = .inl (.inl (.inr (.inl (prims.setupCell X)))) ∨ t = .inr (.inr (.inl
          (prims.setupCell X))))
      (fun t => ∃ v, t = .inl (.inr ⟨.inl (prims.setupCell X), v⟩))
      (fun t hr hp w u _ => loggedWorld_putLog prims X D hX _ t (mainCell_ne_of t hr hp) w)
      (fun t hr hp w hw z hz => ?_) (fun t hr w hw => loggedWorld_read prims D t hr w hw) _
      (fun _ _ _ _ => rfl) k (noCall_mono _ (fun t ⟨v, e⟩ => Or.inl ⟨_, v, e, hfam⟩) hk) w hc
    have hw' : putLog prims X none w = w := by
      obtain ⟨⟨cache, hidden⟩, log⟩ := w
      simp only [putLog]
      rw [putAt_of_none prims X hw]
    rw [← hw', loggedWorld_putLog prims X D hX none t (mainCell_ne_of t hr hp)] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨z', _, rfl⟩ := hz
    simp [putLog, putAt_self]

end Drop

/-! ## Two programs with one law in each context -/

section Ctx

variable (prims : Primitives hs C) (D : C.Coalition)

/-- `A` and `A'` give one law of the result in each context that programs no commit cell, from each
world state. -/
def CtxEq {β : Type} (A A' : OracleComp (WorldSpec (RoSpec hs C)) β) : Prop :=
  ∀ {γ : Type} (K : β → OracleComp (WorldSpec (RoSpec hs C)) γ),
    (∀ b, NoCall (OffCall prims D (CommitCell prims)) (K b)) →
    ∀ (G : γ → ℝ≥0∞) (w : LogState hs C),
      wp ((simulateQ (loggedWorld prims D) (A >>= K)).run w) (fun z => G z.1) =
        wp ((simulateQ (loggedWorld prims D) (A' >>= K)).run w) (fun z => G z.1)

theorem CtxEq.refl {β : Type} (A : OracleComp (WorldSpec (RoSpec hs C)) β) : CtxEq prims D A A :=
  fun _ _ _ _ => rfl

theorem CtxEq.bind {β β' : Type} {A A' : OracleComp (WorldSpec (RoSpec hs C)) β}
    {B B' : β → OracleComp (WorldSpec (RoSpec hs C)) β'}
    (hA : CtxEq prims D A A') (hB : ∀ b, CtxEq prims D (B b) (B' b))
    (hBn : ∀ b, NoCall (OffCall prims D (CommitCell prims)) (B b)) :
    CtxEq prims D (A >>= B) (A' >>= B') := by
  intro γ K hK G w
  rw [bind_assoc, bind_assoc, hA (fun a => B a >>= K) (fun a => noCall_bind _ (hBn a) hK) G w]
  simp only [simulateQ_bind, StateT.run_bind, wp_bind]
  refine congrArg _ (funext fun z => ?_)
  have h := hB z.1 K hK G z.2
  simp only [simulateQ_bind, StateT.run_bind, wp_bind] at h
  exact h

theorem CtxEq.drop {X : SetupQuery C} (hq : CommitCell prims (prims.setupCell X)) :
    CtxEq prims D ((fun _ => zeroSeed) <$> free (liftComp (roSetup prims X) (LocalSpec hs C)))
      (pure zeroSeed) := by
  intro γ K hK G w
  have e : free (liftComp (roSetup prims X) (LocalSpec hs C)) = prims.setupEquiv X <$>
      (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr (.inl (prims.setupCell X))))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) := by
    rw [liftComp_roSetup]
    unfold free
    rw [simulateQ_map, simulateQ_spec_query]
    rfl
  rw [e, Functor.map_map, map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_def, pure_bind]
  exact wp_loggedWorld_drop prims D hq G (K zeroSeed) (hK zeroSeed) w

theorem CtxEq.mapM {α β : Type} (l : List α) {g g' : α → OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : ∀ a, CtxEq prims D (g a) (g' a)) (hn : ∀ a, NoCall (OffCall prims D (CommitCell prims))
        (g a)) :
    CtxEq prims D (l.mapM g) (l.mapM g') := by
  induction l with
  | nil => exact CtxEq.refl prims D _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact CtxEq.bind prims D (h a) (fun x => CtxEq.bind prims D ih (fun _ => CtxEq.refl prims D _)
      (fun _ => noCall_pure _ _)) (fun x => noCall_bind _ (noCall_mapM _ _ _ hn) fun _ =>
          noCall_pure _ _)

theorem CtxEq.sequenceFin {β : Type} : ∀ {n : ℕ}
    {f f' : Fin n → OracleComp (WorldSpec (RoSpec hs C)) β},
    (∀ i, CtxEq prims D (f i) (f' i)) → (∀ i, NoCall (OffCall prims D (CommitCell prims)) (f i)) →
    CtxEq prims D (OverPermutation.sequenceFin f) (OverPermutation.sequenceFin f')
  | 0, f, f', _, _ => fun _ _ _ _ => rfl
  | n + 1, f, f', h, hn => by
    simp only [OverPermutation.sequenceFin]
    exact CtxEq.bind prims D (h 0) (fun x => CtxEq.bind prims D
      (CtxEq.sequenceFin (fun i => h i.succ) (fun i => hn i.succ)) (fun _ => CtxEq.refl prims D _)
      (fun _ => noCall_pure _ _))
      (fun x => noCall_bind _ (noCall_sequenceFin _ _ fun i => hn i.succ) fun _ => noCall_pure _ _)

end Ctx

/-! ## The program with the honest pair answers dropped -/

section Program

variable (prims : Primitives hs C) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

/-- The commitments with zero at each honest receiver. -/
def maskC (cm : C.Party → List Seed) : C.Party → List Seed :=
  fun i => List.zipWith (fun j a => if j ∈ D.1 then a else zeroSeed) C.parties (cm i)

/-- The commit calls with the answers at honest receivers replaced by zero. -/
def commitDrawsZ (commitAt : C.Party → C.Party → SetupQuery C) :
    OracleComp (WorldSpec (RoSpec hs C)) (C.Party → List Seed) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    C.parties.mapM fun j => (fun a => if j ∈ D.1 then a else zeroSeed) <$>
      free (liftComp (roSetup prims (commitAt i j)) (LocalSpec hs C))

/-- The commit calls of the corrupt receivers only, with zero at each honest receiver. -/
def commitDrawsN (commitAt : C.Party → C.Party → SetupQuery C) :
    OracleComp (WorldSpec (RoSpec hs C)) (C.Party → List Seed) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    C.parties.mapM fun j => if j ∈ D.1 then free (liftComp (roSetup prims (commitAt i j))
        (LocalSpec hs C))
      else pure zeroSeed

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_liftComp_mapM {α β : Type} (l : List α) (g : α → OracleComp (RoSpec hs C) β) :
    free (l.mapM fun a => liftComp (g a) (LocalSpec hs C)) =
      l.mapM fun a => free (liftComp (g a) (LocalSpec hs C)) := by
  unfold free
  rw [simulateQ_list_mapM]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitDrawsAt_mask (commitAt : C.Party → C.Party → SetupQuery C) :
    maskC D <$> commitDrawsAt prims D commitAt = commitDrawsZ prims D commitAt := by
  unfold commitDrawsAt commitDrawsZ
  rw [map_eq_bind_pure_comp,
    show (pure ∘ maskC D : (C.Party → List Seed) → OracleComp (WorldSpec (RoSpec hs C)) _) =
      fun rs => pure fun i => (fun _ r => List.zipWith (fun j a => if j ∈ D.1 then a else zeroSeed)
        C.parties r) i (rs i) from rfl,
    ← sequenceFin_bind_pure]
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false, free_liftComp_mapM]
    rw [mapM_map_zipWith (fun j a => if j ∈ D.1 then a else zeroSeed)
        (fun j => free (liftComp (roSetup prims (commitAt i j)) _)),
      map_eq_bind_pure_comp]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitDrawsN_congr (commitAt commitAt' : C.Party → C.Party → SetupQuery C)
    (h : ∀ i j, i ∉ D.1 → j ∈ D.1 → commitAt i j = commitAt' i j) :
    commitDrawsN prims D commitAt = commitDrawsN prims D commitAt' := by
  unfold commitDrawsN
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false]
    congr 1
    funext j
    by_cases hj : j ∈ D.1
    · simp only [hj, ite_true, h i j hi hj]
    · simp only [hj, ite_false]

/-- The part of `listPreAt` after the commit calls. -/
def restMid (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C)
        (commitments : C.Party → List Seed) :
    OracleComp (WorldSpec (RoSpec hs C)) (ListMid hs C E net.State) :=
  observe (net.round state (commitMail D commitments)) >>= fun r =>
  programBlock prims D (early ++ r.2) r.1.2 publicParam dealt parts >>= fun _ =>
  if ∀ i, i ∉ D.1 → revealReady (commitInbox D commitments r.1.2) i = none then pure
      (commitments, r, none) else
  counted (ofLocal (net.round r.1.1 (levelMail D (revealReady (commitInbox D commitments r.1.2))
    (fun i _ => revealOutbox .seedGen i (parts i))))) >>= fun r2 => pure (commitments, r, some r2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem listPreAt_eq_rest (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C)
        (commitAt : C.Party → C.Party → SetupQuery C) :
    listPreAt prims D net state early publicParam dealt parts commitAt =
      commitDrawsAt prims D commitAt >>= restMid prims D net state early publicParam dealt parts :=
          rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The round-2 mail reads the commitments only at corrupt receivers and through abort tags. -/
theorem restMid_mask (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) (cm : C.Party → List Seed)
    (hlen : ∀ i, i ∉ D.1 → (cm i).length = C.parties.length) :
    (fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
        restMid prims D net state early publicParam dealt parts cm =
      (fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
        restMid prims D net state early publicParam dealt parts (maskC D cm) := by
  have hmail : commitMail (E := E) D (maskC D cm) = commitMail D cm := by
    funext x i
    unfold commitMail
    split_ifs with h
    · have hxi : x ≠ i := fun e => h.2 (e ▸ h.1)
      simp only [commitOutbox, hxi, ite_false, maskC, getD_zipWith_parties _ _
          (hlen i h.2), h.1, ite_true]
    · rfl
  have hready : ∀ sent : C.Party → C.Party → Option (Msg E),
      revealReady (commitInbox D (maskC D cm) sent) = revealReady (commitInbox D cm sent) := by
    intro sent
    funext i
    have hk : ∀ k, Msg.isAbort (commitInbox D (maskC D cm) sent i k) =
        Msg.isAbort (commitInbox D cm sent i k) := by
      intro k
      unfold commitInbox
      split_ifs
      · rfl
      · unfold commitOutbox
        split_ifs <;> rfl
    unfold revealReady anyAbort
    simp only [hk]
  unfold restMid
  simp only [map_bind, hmail, hready]
  refine bind_congr fun r => bind_congr fun _ => ?_
  split_ifs <;> simp

end Program

/-! ## The calls of the rest -/

section Calls

variable (prims : Primitives hs C) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_restMid (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) (cm : C.Party → List Seed) :
    NoCall (OffCall prims D (CommitCell prims))
      ((fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
        restMid prims D net state early publicParam dealt parts cm) := by
  have hnc : ∀ q : SetupQuery C, (∀ (i j : C.Party) (r : List Seed), q ≠ .commit .seedGen i j r) →
      ¬ CommitCell prims (prims.setupCell q) :=
    fun q hq ⟨i, j, r, e⟩ => hq i j r (prims.setupCell_injective e)
  refine noCall_map _ _ ?_
  unfold restMid
  refine noCall_bind _ ?_ fun r => noCall_bind _ ?_ fun _ => ?_
  · rw [observe_eq]
    exact noCall_adversary prims D _ _
  · rw [programBlock_eq_view]
    unfold programBlockView
    refine noCall_bind _ (noCall_free prims D _ _ (noCall_liftComp_prob prims D _ _)) fun high =>
      noCall_bind _ (noCall_programSeed prims D _ _ _ (hnc _ fun _ _ _ h => by cases h)) fun _ =>
      noCall_bind _ ?_ fun _ => noCall_bind _ ?_ fun _ => noCall_pure _ _
    · refine noCall_mapM _ _ _ fun T => ?_
      split
      · exact noCall_programSeed prims D _ _ _ (hnc _ fun _ _ _ h => by cases h)
      · exact noCall_pure _ _
    · refine noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_
      split_ifs
      · exact noCall_programSeed prims D _ _ _ (hnc _ fun _ _ _ h => by cases h)
      · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact noCall_bind _ (noCall_adversary prims D _ _) fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_free_hashQuery_commit (q : SetupQuery C) :
    NoCall (OffCall prims D (CommitCell prims)) (free (liftComp (roSetup prims q)
        (LocalSpec hs C))) :=
  noCall_free prims D _ _ (noCall_liftComp_ro prims D _ _
    (noCall_roSetup prims D _ q fun ⟨i, j, r, _, _, e⟩ => ⟨i, j, r, e⟩))

theorem ctxEq_commitDraws (commitAt : C.Party → C.Party → SetupQuery C)
    (hshape : ∀ i j, i ∉ D.1 → j ∉ D.1 → CommitCell prims (prims.setupCell (commitAt i j))) :
    CtxEq prims D (commitDrawsZ prims D commitAt) (commitDrawsN prims D commitAt) := by
  unfold commitDrawsZ commitDrawsN
  refine CtxEq.sequenceFin prims D (fun i => ?_) (fun i => ?_)
  · by_cases hi : i ∈ D.1
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact CtxEq.refl prims D _
    · simp only [hi, ite_false]
      refine CtxEq.mapM prims D _ (fun j => ?_)
        (fun j => noCall_map _ _ (noCall_free_hashQuery_commit prims D _))
      by_cases hj : j ∈ D.1
      · have e1 : ((fun a => if j ∈ D.1 then a else zeroSeed) <$>
              free (liftComp (roSetup prims (commitAt i j)) (LocalSpec hs C))) =
            free (liftComp (roSetup prims (commitAt i j)) (LocalSpec hs C)) := by simp [hj]
        rw [e1, ite_eq_left hj]
        exact CtxEq.refl prims D _
      · simp only [hj, ite_false]
        exact CtxEq.drop prims D (hshape i j hi hj)
  · split_ifs
    · exact noCall_pure _ _
    · exact noCall_mapM _ _ _ fun j => noCall_map _ _ (noCall_free_hashQuery_commit prims D _)

end Calls

/-! ## The statement -/

section Glue

variable (prims : Primitives hs C)

/-- The law of the round-2 mail of one family of commit cells is the law with the honest pair reads
dropped. -/
theorem wp_listPreAt_drop (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (commitAt : C.Party → C.Party → SetupQuery C)
    (hshape : ∀ i j, i ∉ D.1 → j ∉ D.1 → CommitCell prims (prims.setupCell (commitAt i j)))
    (G : Option (C.Party → C.Party → Option (Msg E)) → ℝ≥0∞) (s : LogState hs C) :
    wp ((simulateQ (loggedWorld prims D) (listPreAt prims D net state early publicParam dealt parts
        commitAt)).run s) (fun z => G (z.1.2.2.map Prod.snd)) =
      wp ((simulateQ (loggedWorld prims D) (commitDrawsN prims D commitAt >>= fun cm =>
        (fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
          restMid prims D net state early publicParam dealt parts cm)).run s)
        (fun z => G z.1) := by
  have e : (fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
      listPreAt prims D net state early publicParam dealt parts commitAt =
      commitDrawsZ prims D commitAt >>= fun cm =>
        (fun m : ListMid hs C E net.State => m.2.2.map Prod.snd) <$>
          restMid prims D net state early publicParam dealt parts cm := by
    rw [listPreAt_eq_rest, map_bind, ← commitDrawsAt_mask, bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun cm hcm => ?_
    exact restMid_mask prims D net state early publicParam dealt parts cm
      (length_commitDrawsAt prims D commitAt cm hcm)
  have e2 : wp ((simulateQ (loggedWorld prims D) (listPreAt prims D net state early publicParam
      dealt
      parts commitAt)).run s) (fun z => G (z.1.2.2.map Prod.snd)) =
      wp ((simulateQ (loggedWorld prims D) ((fun m : ListMid hs C E net.State => m.2.2.map
          Prod.snd) <$>
        listPreAt prims D net state early publicParam dealt parts commitAt)).run s)
            (fun z => G z.1) := by
    rw [simulateQ_map, StateT.run_map, wp_map]
    rfl
  rw [e2, e]
  exact ctxEq_commitDraws prims D commitAt hshape _
    (fun cm => noCall_restMid prims D net state early publicParam dealt parts cm) G s

/-- The proof of `MidCommitLaw`. -/
theorem midCommitLaw : MidCommitLaw (E := E) prims := by
  intro D net state early publicParam dealt parts commitAt commitAt' s h1 h2
  have hshape : ∀ i j, i ∉ D.1 → j ∉ D.1 → CommitCell prims (prims.setupCell (commitAt i j)) :=
    fun i j hi hj => by
      obtain ⟨r, r', e, -⟩ := h2 i j hi hj
      exact ⟨i, j, r, by rw [e]⟩
  have hshape' : ∀ i j, i ∉ D.1 → j ∉ D.1 → CommitCell prims (prims.setupCell (commitAt' i j)) :=
    fun i j hi hj => by
      obtain ⟨r, r', -, e⟩ := h2 i j hi hj
      exact ⟨i, j, r', by rw [e]⟩
  refine evalDistEq_of_forall_prEvent_eq_output fun x => ?_
  rw [prEvent_map, prEvent_map, prEvent_eq_wp_indicator, prEvent_eq_wp_indicator]
  rw [wp_listPreAt_drop prims D net state early publicParam dealt parts commitAt hshape
      (fun o => if o = x then 1 else 0) s,
    wp_listPreAt_drop prims D net state early publicParam dealt parts commitAt' hshape'
      (fun o => if o = x then 1 else 0) s,
    commitDrawsN_congr prims D commitAt commitAt' h1]

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
