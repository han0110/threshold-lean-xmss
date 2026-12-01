module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepCommitPad
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepRename
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.CountProgram

/-!
# The commit side `CommitShift` from the pad of the honest pair cells

`pairFamily D commitAt` holds the honest commit cells `commitAt i j` and the open cells
`.commit i j []`. The suffix makes no programming call in the family and no honest commit call off
it, so `desWorld` of the family is `pairWorld` there. `commitShift_of_pad` gives `CommitShift`
from the pad invariance of the suffix on the shifted parts.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-! ## The family of the honest pair cells -/

section Family

variable (D : C.Coalition)

/-- The index of a cell of the family, two honest operators and a tag for the open cell for itself. -/
abbrev PairIndex (C : Committee) (D : C.Coalition) :=
  {p : C.Party × C.Party × Bool // p.1 ∉ D.1 ∧ p.2.1 ∉ D.1}

/-- The honest pair cells of the suffix with the commit cells `commitAt`. -/
def pairFamily (commitAt : C.Party → C.Party → SetupQuery C) (p : PairIndex C D) : SetupQuery C :=
  if p.1.2.2 then .commit .seedGen p.1.1 p.1.2.1 [] else commitAt p.1.1 p.1.2.1

/-- A commit cell family with a nonempty reveal for each pair. -/
def CommitShape (commitAt : C.Party → C.Party → SetupQuery C) : Prop :=
  ∀ i j, ∃ r, r ≠ [] ∧ commitAt i j = .commit .seedGen i j r

theorem commitShape_commitAddress (parts : C.Party → Parts C) : CommitShape (commitAddress parts) :=
  fun _ _ => ⟨_, revealTo_ne_nil _ _ _ _, rfl⟩

theorem pairFamily_injective {commitAt : C.Party → C.Party → SetupQuery C} (h : CommitShape commitAt) :
    Function.Injective (pairFamily D commitAt) := by
  rintro ⟨⟨i, j, b⟩, hp⟩ ⟨⟨i', j', b'⟩, hp'⟩ e
  obtain ⟨r, hr, hc⟩ := h i j
  obtain ⟨r', hr', hc'⟩ := h i' j'
  simp only [pairFamily] at e
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_false, ite_true, hc, hc',
    SetupQuery.commit.injEq, true_and] at e
  · obtain ⟨rfl, rfl, -⟩ := e
    rfl
  · exact absurd e.2.2 hr
  · exact absurd e.2.2.symm hr'
  · obtain ⟨rfl, rfl, -⟩ := e
    rfl

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pairFamily_pairCell (commitAt : C.Party → C.Party → SetupQuery C) (h : CommitShape commitAt)
    (p : PairIndex C D) : PairCell prims D (prims.setupCell (pairFamily D commitAt p)) := by
  obtain ⟨⟨i, j, b⟩, hi, hj⟩ := p
  obtain ⟨r, -, hc⟩ := h i j
  cases b
  · exact ⟨i, j, r, hi, hj, by simp [pairFamily, hc]⟩
  · exact ⟨i, j, [], hi, hj, by simp [pairFamily]⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem inFamily_commitAt {commitAt : C.Party → C.Party → SetupQuery C} {i j : C.Party} (hi : i ∉ D.1)
    (hj : j ∉ D.1) : InFamily prims (pairFamily D commitAt) (prims.setupCell (commitAt i j)) :=
  ⟨⟨(i, j, false), hi, hj⟩, by simp [pairFamily]⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem inFamily_self {commitAt : C.Party → C.Party → SetupQuery C} {i : C.Party} (hi : i ∉ D.1) :
    InFamily prims (pairFamily D commitAt) (prims.setupCell (.commit .seedGen i i [])) :=
  ⟨⟨(i, i, true), hi, hi⟩, by simp [pairFamily]⟩

end Family

/-! ## The calls of the suffix at the family -/

section Calls

variable (prims : Primitives hs C) (D : C.Coalition) (Fam : ι → Prop)

/-- A programming call at a cell of `Fam`, or a free call at a commitment cell between two honest
operators off `Fam`. -/
def OffCall : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t =>
  (∃ c v, t = .inl (.inr ⟨.inl c, v⟩) ∧ Fam c) ∨
    (∃ c, t = .inr (.inr (.inl c)) ∧ PairCell prims D c ∧ ¬ Fam c)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_adversary {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    NoCall (OffCall prims D Fam) (worldRoles.adversary oa) := by
  rw [noCall_iff]
  exact Vote.adversary_isQueryBoundP _ oa 0
    ((isQueryBoundP_congr_pred fun _ => not_not).1 ((isQueryBoundP_zero_iff _ _).2
      (allQueriesSatisfy_of_forall (fun t h => by rcases h with ⟨c, v, e, -⟩ | ⟨c, e, -⟩ <;> cases e) oa)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_free {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (fun t => OffCall prims D Fam (.inr t)) oa) : NoCall (OffCall prims D Fam) (free oa) := by
  rw [noCall_iff] at h ⊢
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ OffCall prims D Fam (.inr t) := h.1.resolve_right (by omega)
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec (RoSpec hs C)) _) >>=
          fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht, fun u => by simpa [ht] using ih u (by simpa [ht] using h.2 u)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_liftComp_ro {α : Type} (X : OracleComp (RoSpec hs C) α)
    (h : NoCall (fun t => OffCall prims D Fam (.inr (.inr t))) X) :
    NoCall (fun t => OffCall prims D Fam (.inr t)) (liftComp X (LocalSpec hs C)) := by
  rw [noCall_iff] at h ⊢
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ OffCall prims D Fam (.inr (.inr t)) := h.1.resolve_right (by omega)
    have e : liftComp (liftM (OracleSpec.query t) : OracleComp (RoSpec hs C) _) (LocalSpec hs C) =
        (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr t)) : OracleComp (LocalSpec hs C) _) := by
      simp
      rfl
    rw [liftComp_bind, e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht, fun u => by simpa [ht] using ih u (by simpa [ht] using h.2 u)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_liftComp_prob {α : Type} (X : ProbComp α) :
    NoCall (fun t => OffCall prims D Fam (.inr t)) (liftComp X (LocalSpec hs C)) := by
  rw [noCall_iff]
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have ht : ¬ OffCall prims D Fam (.inr (.inl t)) := by
      rintro (⟨c, v, e, -⟩ | ⟨c, e, -⟩) <;> cases e
    have e : liftComp (liftM (OracleSpec.query t) : ProbComp _) (LocalSpec hs C) =
        (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inl t)) : OracleComp (LocalSpec hs C) _) := by
      simp
      rfl
    rw [liftComp_bind, e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht, fun u => by simpa [ht] using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_roSetup (q : SetupQuery C)
    (hq : PairCell prims D (prims.setupCell q) → Fam (prims.setupCell q)) :
    NoCall (fun t => OffCall prims D Fam (.inr (.inr t))) (roSetup prims q) := by
  unfold roSetup
  refine noCall_map _ _ (noCall_query _ _ ?_)
  rintro (⟨c, v, e, -⟩ | ⟨c, e, hp, hf⟩)
  · cases e
  · cases e
    exact hf (hq hp)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_programSeed (q : SetupQuery C) (v : Seed) (hq : ¬ Fam (prims.setupCell q)) :
    NoCall (OffCall prims D Fam) (programSeed prims q v) := by
  have e : programSeed prims q v = OracleComp.lift (OracleSpec.query (spec := WorldSpec (RoSpec hs C))
      (.inl (.inr ⟨.inl (prims.setupCell q), (prims.setupEquiv q).symm v⟩))) := by
    unfold programSeed program counted
    rw [simulateQ_spec_query]
    rfl
  rw [e]
  refine noCall_query _ _ ?_
  rintro (⟨c, w, h, hc⟩ | ⟨c, h, -⟩)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    exact hq (h.1 ▸ hc)
  · cases h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_levelRound {E : Type} (net : NetAdversary (RoSpec hs C) C E) {X Y β : Type} (fuel : ℕ)
    (state : net.State) (d : C.Party → Option X) (out : C.Party → X → Mail C E)
    (next : C.Party → X → Mail C E → OracleComp (LocalSpec hs C) (Option Y))
    (cont : ℕ → net.State → (C.Party → Option Y) →
      OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option β)))
    (hnext : ∀ j x inbox, NoCall (OffCall prims D Fam) (free (next j x inbox)))
    (hcont : ∀ f s d', NoCall (OffCall prims D Fam) (cont f s d')) :
    NoCall (OffCall prims D Fam) (levelRound D net fuel state d out next cont) := by
  cases fuel with
  | zero => exact noCall_pure _ _
  | succ fuel =>
    rw [levelRound]
    by_cases hall : ∀ i, i ∉ D.1 → d i = none
    · rw [ite_eq_left hall]
      exact noCall_pure _ _
    rw [ite_eq_right hall]
    refine noCall_bind _ (noCall_adversary prims D Fam _) fun r => ?_
    by_cases hpart : ∃ i, i ∉ D.1 ∧ d i = none
    · rw [ite_eq_left hpart]
      exact noCall_pure _ _
    rw [ite_eq_right hpart]
    refine noCall_bind _ (noCall_sequenceFin _ _ fun j => ?_) fun d' => hcont _ _ _
    by_cases hj : j ∈ D.1
    · simp only [hj, ite_true]
      exact noCall_pure _ _
    · simp only [hj, ite_false]
      rcases d j with _ | x
      · exact noCall_pure _ _
      · dsimp only
        split_ifs
        · exact noCall_pure _ _
        · exact hnext _ _ _

theorem noCall_or {ι' α : Type} {spec : OracleSpec ι'} (p q : ι' → Prop) (oa : OracleComp spec α)
    (hp : NoCall p oa) (hq : NoCall q oa) : NoCall (fun t => p t ∨ q t) oa := by
  rw [noCall_iff] at hp hq ⊢
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hp hq ⊢
    have hp' : ¬ p t := hp.1.resolve_right (by omega)
    have hq' : ¬ q t := hq.1.resolve_right (by omega)
    refine ⟨Or.inl (by tauto), fun u => ?_⟩
    have h := ih u (by simpa [hp'] using hp.2 u) (by simpa [hq'] using hq.2 u)
    simpa [hp', hq'] using h

end Calls

section Suffix

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_secRest_off (Fam : ι → Prop) (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (st : RealState C A.net.State) :
    NoCall (OffCall prims D Fam) ((secRest prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A
      publicParam seeds dealt emu).run' st) := by
  have hprog := DkgSecurityProof.noProg_secRest prims K circuits settings runLimit D ⟨true, fun _ => 0⟩
    (fun _ => rfl) A publicParam seeds dealt emu
  have h1 := noCall_map _ Prod.fst (hprog st)
  have h2 := noCall_secRest_seedGenCell prims K circuits settings runLimit D ⟨true, fun _ => 0⟩
    (fun _ => rfl) A publicParam seeds dealt emu st
  rw [StateT.run'_eq] at h2 ⊢
  refine noCall_mono _ (fun t ht => ?_) (noCall_or _ _ _ h1 h2)
  rcases ht with ⟨c, v, rfl, -⟩ | ⟨c, rfl, ⟨i, j, r, -, -, rfl⟩, -⟩
  · exact Or.inl trivial
  · exact Or.inr ⟨_, rfl, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pairCell_commitAt_family {commitAt : C.Party → C.Party → SetupQuery C} (hshape : CommitShape commitAt)
    (i j : C.Party) (h : PairCell prims D (prims.setupCell (commitAt i j))) :
    InFamily prims (pairFamily D commitAt) (prims.setupCell (commitAt i j)) := by
  obtain ⟨r, -, hc⟩ := hshape i j
  obtain ⟨i', j', r', hi, hj, e⟩ := h
  rw [hc] at e
  have e' := prims.setupCell_injective e
  simp only [SetupQuery.commit.injEq, true_and] at e'
  obtain ⟨rfl, rfl, -⟩ := e'
  exact inFamily_commitAt D prims hi hj

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_family_of_not_commit {commitAt : C.Party → C.Party → SetupQuery C} (hshape : CommitShape commitAt)
    {q : SetupQuery C} (hq : ∀ i j r, q ≠ .commit .seedGen i j r) :
    ¬ InFamily prims (pairFamily D commitAt) (prims.setupCell q) := by
  rintro ⟨⟨⟨i, j, b⟩, hi, hj⟩, e⟩
  have e' := prims.setupCell_injective e
  obtain ⟨r, -, hc⟩ := hshape i j
  cases b
  · exact hq i j r (by rw [← e']; simp [pairFamily, hc])
  · exact hq i j [] (by rw [← e']; simp [pairFamily])

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The suffix makes no programming call at a cell of the family and no free call at a commitment cell
between two honest operators off the family. -/
theorem noCall_suffixAt (A : Adversary (RoSpec hs C) C E) (x : PrefixOut hs C A.net.State)
    (commitAt : C.Party → C.Party → SetupQuery C) (hshape : CommitShape commitAt)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hterm : ∀ i inbox T, ¬ PairCell prims D (prims.setupCell (termAt i inbox T))) :
    NoCall (OffCall prims D (InFamily prims (pairFamily D commitAt)))
      (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x commitAt termAt) := by
  have hderive : ∀ kind l, ¬ PairCell prims D (prims.setupCell (SetupQuery.derive .seedGen kind l)) :=
    fun _ _ ⟨_, _, _, _, _, h⟩ => by have := prims.setupCell_injective h; cases this
  have hshared : ∀ l, ¬ PairCell prims D (prims.setupCell (SetupQuery.sharedKeys .seedGen l)) :=
    fun _ ⟨_, _, _, _, _, h⟩ => by have := prims.setupCell_injective h; cases this
  have hnot : ∀ q : SetupQuery C, (∀ i j r, q ≠ .commit .seedGen i j r) →
      ¬ InFamily prims (pairFamily D commitAt) (prims.setupCell q) :=
    fun q hq => not_family_of_not_commit prims D hshape hq
  unfold suffixAt seedGenAt
  simp only [bind_assoc]
  refine noCall_bind _ ?_ fun commitments => noCall_bind _ ?_ fun r => noCall_bind _ ?_ fun _ => ?_
  · unfold commitDrawsAt
    refine noCall_sequenceFin _ _ fun i => ?_
    split_ifs
    · exact noCall_pure _ _
    · exact noCall_free prims D _ _ (noCall_mapM _ _ _ fun j => noCall_liftComp_ro prims D _ _
        (noCall_roSetup prims D _ _ (pairCell_commitAt_family prims D hshape i j)))
  · rw [observe_eq]
    exact noCall_adversary prims D _ _
  · rw [programBlock_eq_view]
    unfold programBlockView
    refine noCall_bind _ (noCall_free prims D _ _ (noCall_liftComp_prob prims D _ _)) fun high =>
      noCall_bind _ (noCall_programSeed prims D _ _ _ (hnot _ fun _ _ _ h => by cases h)) fun _ =>
      noCall_bind _ ?_ fun _ => noCall_bind _ ?_ fun _ => noCall_pure _ _
    · refine noCall_mapM _ _ _ fun T => ?_
      split
      · exact noCall_programSeed prims D _ _ _ (hnot _ fun _ _ _ h => by cases h)
      · exact noCall_pure _ _
    · refine noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_
      split_ifs
      · exact noCall_programSeed prims D _ _ _ (hnot _ fun _ _ _ h => by cases h)
      · exact noCall_pure _ _
  · refine noCall_bind _ ?_ fun y => ?_
    · refine noCall_levelRound prims D _ A.net _ _ _ _ _ _ (fun j u inbox => ?_) fun f2 s2 d2 =>
        noCall_levelRound prims D _ A.net _ _ _ _ _ _
          (fun j u inbox => by simp only [echoNext, free_pure]; exact noCall_pure _ _)
          fun _ _ _ => noCall_pure _ _
      unfold revealNextAt
      refine noCall_free prims D _ _ (noCall_bind _ (noCall_mapM _ _ _ fun k => noCall_liftComp_ro prims D _ _
        (noCall_roSetup prims D _ _ fun hp => ?_)) fun opens => ?_)
      · split_ifs at hp ⊢ with hk
        · by_cases hkD : k ∈ D.1
          · rw [openAddress_corrupt _ _ _ _ _ hkD] at hp
            obtain ⟨_, _, _, hk', -, e⟩ := hp
            have e' := prims.setupCell_injective e
            simp only [SetupQuery.commit.injEq, true_and] at e'
            exact absurd (e'.1 ▸ hkD) hk'
          · have hki : k = j := hk.resolve_left hkD
            subst hki
            rw [openAddress_self _ _ _ _ hkD]
            exact inFamily_self D prims hkD
        · exact pairCell_commitAt_family prims D hshape k j hp
      · split_ifs
        · refine noCall_bind _ ?_ fun keys => noCall_bind _ (noCall_mapM _ _ _ fun j' =>
            noCall_liftComp_ro prims D _ _ (noCall_roSetup prims D _ _ fun hp => absurd hp (hshared _)))
            fun _ => noCall_pure _ _
          unfold deriveAt
          refine noCall_bind _ (noCall_liftComp_ro prims D _ _ (noCall_roSetup prims D _ _
            fun hp => absurd hp (hderive _ _))) fun _ =>
            noCall_bind _ (noCall_mapM _ _ _ fun T => ?_) fun _ =>
            noCall_bind _ (noCall_mapM _ _ _ fun j' => ?_) fun _ => noCall_pure _ _
          · split_ifs
            · exact noCall_liftComp_ro prims D _ _ (noCall_roSetup prims D _ _ fun hp => absurd hp (hterm _ _ _))
            · exact noCall_pure _ _
          · split_ifs
            · exact noCall_pure _ _
            · exact noCall_liftComp_ro prims D _ _ (noCall_roSetup prims D _ _ fun hp => absurd hp (hderive _ _))
        · exact noCall_pure _ _
    · rcases y with ⟨state, emu⟩
      exact noCall_bind _ (noCall_secRest_off prims K circuits settings runLimit D _ A _ _ _ _ _) fun _ =>
        noCall_pure _ _

end Suffix

/-! ## The glue to `CommitShift` -/

section Glue

variable (prims : Primitives hs C) (D : C.Coalition)

theorem desWorld_flagAt (X : ι) (t : (WorldSpec (RoSpec hs C)).Domain) (s : PairState hs C) :
    (fun r => (r.1, (r.2.1, r.2.2.2))) <$> (desWorld prims D (fun _ => False) (TouchAt X) t).run s =
      (flagAt prims D X t).run (s.1, s.2.2) := by
  by_cases hf : ∃ q, t = .inr (.inr (.inl q))
  · obtain ⟨q, rfl⟩ := hf
    rw [desWorld_free prims D _ _ not_false, Functor.map_map]
    simp only [flagAt, StateT.run_mk]
    congr 1
    funext r
    have h : decide (TouchAt X (.inr (.inr (.inl q)) : (WorldSpec (RoSpec hs C)).Domain)) = false :=
      decide_eq_false id
    rw [h, Bool.or_false]
  · push Not at hf
    rw [desWorld_other prims D _ _ t hf, Functor.map_map]
    rfl

theorem desWorld_family (Fam : ι → Prop) (hFam : ∀ q, Fam q → PairCell prims D q)
    (P : (WorldSpec (RoSpec hs C)).Domain → Prop) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ OffCall prims D Fam t) : desWorld prims D Fam P t = desWorld prims D (PairCell prims D) P t := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  any_goals rfl
  by_cases hq : Fam q
  · simp only [desWorld, hq, hFam q hq, ite_true]
  · have hp : ¬ PairCell prims D q := fun hp => ht (Or.inr ⟨q, rfl, hp, hq⟩)
    simp only [desWorld, hq, hp, ite_false]

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The pad of the honest pair cells does not change the suffix on the shifted parts. -/
def ShiftPad : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (x : PrefixOut hs C A.net.State) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed), ¬ KnownTo D.1 T → ∀ π : PairIndex C D → Seed,
    simulateQ (padCells prims (pairFamily D (commitAddress (shiftBy T δ x.2.2))) π)
        (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
          (commitAddress (shiftBy T δ x.2.2)) (termAddress D (shiftBy T δ x.2.2))) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
        (commitAddress (shiftBy T δ x.2.2)) (termAddress D (shiftBy T δ x.2.2))

omit [Fintype E] [DecidableEq E] in
/-- `ShiftPad` gives `CommitShift`, with one law of the flag in the two runs. -/
theorem commitShift_of_pad (pad : ShiftPad prims K circuits settings runLimit) :
    CommitShift prims K circuits settings runLimit := by
  intro D A T δ hT
  refine le_of_eq ?_
  unfold shiftRun pairShiftRun
  rw [DkgSecurityProof.prEvent_bind_wp, DkgSecurityProof.prEvent_bind_wp]
  refine congrArg _ (funext fun x => ?_)
  simp only [bind_pure_comp, prEvent_map]
  set X := prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T)
  set Pr' := suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1
    (commitAddress (shiftBy T δ x.1.2.2)) (termAddress D (shiftBy T δ x.1.2.2))
  set b := (x.2.1.1 X).isSome
  have hshape := commitShape_commitAddress (shiftBy T δ x.1.2.2)
  have hnc := noCall_suffixAt prims K circuits settings runLimit D A x.1 _ hshape
    (termAddress D (shiftBy T δ x.1.2.2))
    (fun _ _ _ ⟨_, _, _, _, _, h⟩ => by have := prims.setupCell_injective h; cases this)
  have hmap := run_map_state _ _ (fun s : PairState hs C => (s.1, s.2.2)) (desWorld_flagAt prims D X) Pr'
    (x.2, ∅, b)
  have hstream : ∀ p k, pairFamily D (commitAddress (shiftBy T δ x.1.2.2)) p ≠ .streamKey k := by
    intro p k h
    unfold pairFamily at h
    split at h <;> simp [commitAddress] at h
  have hmap' : (fun r => (r.1, (r.2.1, r.2.2.2))) <$>
      (simulateQ (desWorld prims D (fun _ => False) (TouchAt X)) Pr').run ((x.2, ∅, b) : PairState hs C) =
      (simulateQ (flagAt prims D X) Pr').run (x.2, b) := hmap
  rw [prEvent_eq_wp_indicator, prEvent_eq_wp_indicator, ← hmap', wp_map, pairWorld_eq_desWorld,
    ← simulateQ_congr_of_noCall _ _ _ (fun t ht => desWorld_family prims D _
      (fun q ⟨p, hp⟩ => hp ▸ pairFamily_pairCell D prims _ hshape p) (TouchAt X) t ht) Pr' hnc]
  exact wp_shared_eq_des prims D (pairFamily D _) (TouchAt X) (pairFamily_injective D hshape) hstream
    (fun _ f => if f = true then 1 else 0) Pr'
    (noCall_mono _ (fun t ⟨c, v, e, hc⟩ => Or.inl ⟨c, v, e, hc⟩) hnc) (pad D A x.1 T δ hT) x.2 b

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
