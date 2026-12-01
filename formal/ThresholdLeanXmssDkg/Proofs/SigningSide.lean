module

public import ThresholdLeanXmssDkg.Proofs.World
public import ThresholdLeanXmssDkg.Proofs.Streams
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Proofs: generic facts of the oracle computations that the DKG proofs use

The facts are about calls that a computation never makes, couplings of two stateful runs,
the lazy random oracle, the handlers of the world, and two counts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational

attribute [local instance] Classical.propDecidable

/-! ## Calls that a computation never makes -/

section NoCall

/-- A computation never calls an index in `p`.
It is irreducible, so that unification never unfolds a deep computation such as a Merkle tree. -/
@[irreducible] def NoCall {ι α : Type} {spec : OracleSpec ι} (p : ι → Prop)
    (oa : OracleComp spec α) : Prop :=
  oa.IsQueryBoundP p 0

variable {ι : Type} {spec : OracleSpec ι} (p : ι → Prop)

theorem noCall_iff {α : Type} (oa : OracleComp spec α) : NoCall p oa ↔ oa.IsQueryBoundP p 0 := by
  unfold NoCall; rfl

theorem noCall_pure {α : Type} (a : α) : NoCall p (pure a : OracleComp spec α) := by
  rw [noCall_iff]; simp

theorem noCall_bind {α β : Type} {oa : OracleComp spec α} {f : α → OracleComp spec β}
    (h : NoCall p oa) (hf : ∀ a, NoCall p (f a)) : NoCall p (oa >>= f) := by
  rw [noCall_iff] at h ⊢
  exact isQueryBoundP_bind (n := 0) (m := 0) h fun a _ => (noCall_iff p _).1 (hf a)

theorem noCall_map {α β : Type} {oa : OracleComp spec α} (f : α → β) (h : NoCall p oa) :
    NoCall p (f <$> oa) := by
  rw [noCall_iff] at h ⊢
  exact (isQueryBoundP_map_iff _ _ _).2 h

theorem noCall_query (t : ι) (ht : ¬p t) :
    NoCall p (OracleComp.lift (OracleSpec.query (spec := spec) t)) := by
  rw [noCall_iff]
  simp only [isQueryBoundP_query_iff]
  exact fun h => (ht h).elim

theorem noCall_mono {q : ι → Prop} (hpq : ∀ t, q t → p t) {α : Type} {oa : OracleComp spec α}
    (h : NoCall p oa) : NoCall q oa := by
  rw [noCall_iff] at h ⊢
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    have ht : ¬p t := h.1.resolve_right (by omega)
    have hqt : ¬q t := fun hq => ht (hpq t hq)
    refine ⟨Or.inl hqt, fun u => ?_⟩
    simpa [hqt] using ih u (by simpa [ht] using h.2 u)

theorem noCall_mapM {α β : Type} (xs : List α) (f : α → OracleComp spec β)
    (hf : ∀ a, NoCall p (f a)) : NoCall p (xs.mapM f) := by
  induction xs with
  | nil => exact noCall_pure p _
  | cons a xs ih =>
    simp only [List.mapM_cons]
    exact noCall_bind p (hf a) fun _ => noCall_bind p ih fun _ => noCall_pure p _

theorem noCall_sequenceFin {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α), (∀ i, NoCall p (f i)) →
      NoCall p (OverPermutation.sequenceFin f) := by
  intro n
  induction n with
  | zero => intro f _; exact noCall_pure p _
  | succ n ih =>
    intro f hf
    rw [OverPermutation.sequenceFin]
    exact noCall_bind p (hf 0) fun _ =>
      noCall_bind p (ih _ fun i => hf i.succ) fun _ => noCall_pure p _

end NoCall

/-! ## Couplings of two stateful runs -/

section Coupling

variable {ι σ σ₁ σ₂ α : Type} {spec : OracleSpec ι}

/-- A postcondition that holds for every left output and every right value holds on a coupling. -/
theorem relTriple_of_support_left {α' β' : Type} {oa : ProbComp α'} {ob : ProbComp β'}
    {R : α' → β' → Prop} (h : ∀ a ∈ support oa, ∀ b, R a b) : RelTriple oa ob R :=
  relTriple_post_mono
    (relTriple_prod (P := fun a => ∀ b, R a b) (Q := fun _ => True) h fun _ _ => trivial)
    fun _ b hab => hab.1 b

/-- A postcondition that holds for every right output and every left value holds on a coupling. -/
theorem relTriple_of_support_right {α' β' : Type} {oa : ProbComp α'} {ob : ProbComp β'}
    {R : α' → β' → Prop} (h : ∀ b ∈ support ob, ∀ a, R a b) : RelTriple oa ob R :=
  relTriple_symm (relTriple_of_support_left fun b hb a => h b hb a)

/-- A sticky bad event on the state survives a run. -/
theorem simulateQ_sticky (impl : QueryImpl spec (StateT σ ProbComp)) (Bad : σ → Prop)
    (hsticky : ∀ t s, Bad s → ∀ b ∈ support ((impl t).run s), Bad b.2) (oa : OracleComp spec α) :
    ∀ s, Bad s → ∀ b ∈ support ((simulateQ impl oa).run s), Bad b.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs b hb
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact hs
  | query_bind t k ih =>
    intro s hs b hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hb
    obtain ⟨x, hx, hb⟩ := hb
    exact ih x.1 x.2 (hsticky t s hs x hx) b hb

/-- The two runs have stopped, or their outputs and continuing states agree. -/
def Until (Bad₁ : σ₁ → Prop) (Bad₂ : σ₂ → Prop) (Sync : σ₁ → σ₂ → Prop)
    (a : α × σ₁) (b : α × σ₂) : Prop :=
  Bad₁ a.2 ∨ Bad₂ b.2 ∨ (a.1 = b.1 ∧ Sync a.2 b.2)

/-- Two handlers on two state spaces, with a sticky stopping event on either side, keep `Until`
through a run. -/
theorem relTriple_simulateQ_until
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (Bad₁ : σ₁ → Prop) (Bad₂ : σ₂ → Prop) (Sync : σ₁ → σ₂ → Prop)
    (hsticky₁ : ∀ t s, Bad₁ s → ∀ a ∈ support ((impl₁ t).run s), Bad₁ a.2)
    (hsticky₂ : ∀ t s, Bad₂ s → ∀ b ∈ support ((impl₂ t).run s), Bad₂ b.2)
    (hstep : ∀ t s₁ s₂, Sync s₁ s₂ → ¬ Bad₁ s₁ → ¬ Bad₂ s₂ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂) (Until Bad₁ Bad₂ Sync))
    (oa : OracleComp spec α) :
    ∀ s₁ s₂, Bad₁ s₁ ∨ Bad₂ s₂ ∨ Sync s₁ s₂ →
      RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
        (Until Bad₁ Bad₂ Sync) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s₁ s₂ hs
    simp only [simulateQ_pure, StateT.run_pure]
    apply relTriple_pure_pure
    rcases hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
  | query_bind t k ih =>
    intro s₁ s₂ hs
    by_cases hb₁ : Bad₁ s₁
    · exact relTriple_of_support_left fun a ha _ => Or.inl
        (simulateQ_sticky impl₁ Bad₁ hsticky₁ _ s₁ hb₁ a ha)
    by_cases hb₂ : Bad₂ s₂
    · exact relTriple_of_support_right fun b hb _ => Or.inr (Or.inl
        (simulateQ_sticky impl₂ Bad₂ hsticky₂ _ s₂ hb₂ b hb))
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    refine relTriple_bind (hstep t s₁ s₂ ((hs.resolve_left hb₁).resolve_left hb₂) hb₁ hb₂)
      fun a b hab => ?_
    rcases hab with h | h | ⟨heq, h⟩
    · exact relTriple_of_support_left fun c hc _ => Or.inl
        (simulateQ_sticky impl₁ Bad₁ hsticky₁ _ a.2 h c hc)
    · exact relTriple_of_support_right fun c hc _ => Or.inr (Or.inl
        (simulateQ_sticky impl₂ Bad₂ hsticky₂ _ b.2 h c hc))
    · rw [heq]
      exact ih b.1 a.2 b.2 (Or.inr (Or.inr h))

variable {κ : Type} {mid : OracleSpec κ}

/-- An inner handler with the state of its implementing oracle, as one handler. -/
def fuse (inner : QueryImpl spec (StateT σ₁ (OracleComp mid)))
    (outer : QueryImpl mid (StateT σ₂ ProbComp)) :
    QueryImpl spec (StateT (σ₁ × σ₂) ProbComp) :=
  fun t sc => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ outer ((inner t).run sc.1)).run sc.2

/-- A run of an inner handler, then of its implementing oracle, is one run of `fuse`. -/
theorem simulateQ_fuse
    (inner : QueryImpl spec (StateT σ₁ (OracleComp mid)))
    (outer : QueryImpl mid (StateT σ₂ ProbComp)) (oa : OracleComp spec α) :
    ∀ s c, (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ outer ((simulateQ inner oa).run s)).run c =
      (simulateQ (fuse inner outer) oa).run (s, c) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s c
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
    intro s c
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    have hf : (fuse inner outer t).run (s, c) =
        (fun z => (z.1.1, (z.1.2, z.2))) <$>
          (simulateQ outer ((inner t).run s)).run c := rfl
    rw [hf, bind_map_left]
    congr 1
    funext z
    exact ih z.1.1 z.1.2 z.2

end Coupling

/-! ## Counts -/

/-- A seed has `2^256` values. -/
theorem card_seed : Fintype.card Seed = 2 ^ 256 := by
  rw [Fintype.card_congr EthLib.Cryptography.Hash.Keccak.lanes4Equiv, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  norm_num

/-- The pairs are the 2-subsets of the operators. -/
theorem card_pair (C : Committee) : Fintype.card C.Pair = C.n.choose 2 := by
  classical
  have hcard : Fintype.card (Finset.powersetCard 2 (Finset.univ : Finset C.Party)) =
      C.n.choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Fintype.card_congr ⟨fun p => ⟨{p.1.1, p.1.2}, by
      simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt p.2)]⟩,
    fun s => ⟨((s.1.min' (Finset.card_pos.mp
        (by have := (Finset.mem_powersetCard.mp s.2).2; omega))),
      (s.1.max' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp s.2).2; omega)))),
      Finset.min'_lt_max'_of_card _ (by have := (Finset.mem_powersetCard.mp s.2).2; omega)⟩,
    ?_, ?_⟩
  · intro p
    obtain ⟨⟨a, b⟩, hab⟩ := p
    apply Subtype.ext
    simp only
    ext
    · simp [Finset.min'_insert, min_eq_left hab.le]
    · simpa [Finset.max'_insert] using hab.le
  · intro s
    obtain ⟨s, hs⟩ := s
    apply Subtype.ext
    simp only
    have h2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hab with h | h
    · simp [Finset.min'_insert, Finset.max'_insert, min_eq_left h.le, max_eq_right h.le]
    · simp [Finset.min'_insert, Finset.max'_insert, min_eq_left h.le, max_eq_right h.le,
        Finset.pair_comm]

end ThresholdLeanXmss.Dkg
