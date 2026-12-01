module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Counts

/-!
# The count of the shifts that the list run names

The log of the list run has at most `q` cells.
`cellNamed D parts seed q` is the set of the shifts that one cell `q` of the log names.
A PRF cell names at most one shift for each hidden term (`PrfKeyInjective`), and a shared key
cell at most one for each unordered pair of distinct operators.
So `listCount` proves `ListCount`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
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

/-! ## The log of the list run -/

section Log

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The seed generation of the list program makes the calls of the `setupRounds` rounds of the
adversary. -/
theorem logged_seedGenList (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (HashCall (hs := hs)) step)
    (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C)
    (adj : C.Party → Mail C E → (Seed × (C.Term → Seed) × (C.Party → Seed)) →
      Seed × (C.Term → Seed) × (C.Party → Seed)) :
    IsQueryBoundP (seedGenList prims D net state early publicParam dealt parts adj) Logged
      (setupRounds * step) :=
  logged_seedGenShape prims D net step hround state early publicParam dealt parts
    (commitDraws prims D parts) (noLogged_commitDrawsAt prims D (commitAddress parts)) _ _ _

omit [Fintype E] [DecidableEq E] in
/-- The log of the list run with the budget `q` has at most `q` cells. -/
theorem listRun_log_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (q : ℕ)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q) :
    ∀ r ∈ support (listRun prims K circuits settings runLimit D A), r.2.2.2.length ≤ q := by
  intro r hr
  simp only [listRun, listRunWith, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨x, hx, seed, -, z, hz, rfl⟩ := hr
  have bound := logged_prefix_suffixOf prims K circuits settings runLimit D A q bounded
    (fun x => seedGenList prims D A.net x.1.1 x.1.2 x.2.1.1 x.2.1.2.2 x.2.2 fun _ _ keys => keys)
    (fun step hround x => logged_seedGenList prims D A.net step hround _ _ _ _ _ _)
  exact log_prefix_suffix prims D A _ q bound (fun y => compWorld prims D y.2.2 (id seed))
    (fun y => compWorld_log prims D y.2.2 (id seed)) x hx z hz

end Log

/-! ## The shifts that one cell names -/

section Cells

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

/-- A PRF cell fixes its key. -/
def PrfKeyInjective : Prop :=
  ∀ key key' x x', prims.prfCell key x = prims.prfCell key' x' → key = key'

/-- The key of a PRF cell. -/
def prfKey (q : ι) : Seed :=
  if h : ∃ key x, q = prims.prfCell key x then Classical.choose h else zeroSeed

omit [∀ t, SampleableType (hs.Range t)] in
theorem prfKey_prfCell (hinj : PrfKeyInjective prims) (key : Seed) (x : Tsig.Point) :
    prfKey prims (prims.prfCell key x) = key := by
  have h : ∃ key' x', prims.prfCell key x = prims.prfCell key' x' := ⟨key, x, rfl⟩
  unfold prfKey
  simp only [h, ↓reduceDIte]
  obtain ⟨x', hx'⟩ := Classical.choose_spec h
  exact (hinj _ _ _ _ hx').symm

/-- The list of a shared key cell. -/
def sharedList (q : ι) : List Seed :=
  if h : ∃ L, q = prims.setupCell (.sharedKeys .seedGen L) then Classical.choose h else []

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sharedList_setupCell (L : List Seed) :
    sharedList prims (prims.setupCell (.sharedKeys .seedGen L)) = L := by
  have h : ∃ L', prims.setupCell (.sharedKeys .seedGen L) = prims.setupCell (.sharedKeys .seedGen L') :=
    ⟨L, rfl⟩
  unfold sharedList
  simp only [h, ↓reduceDIte]
  have := prims.setupCell_injective (Classical.choose_spec h)
  simp only [SetupQuery.sharedKeys.injEq, true_and] at this
  exact this.symm

/-- The shift that a shared key cell `q` names for the pair `i`, `j`, by the first hidden term that
they share. -/
def pairShift (seed : C.Term → Seed) (q : ι) (i j : C.Party) : Seed :=
  match (sharedTerms i j).find? (fun T => ¬ KnownTo D.1 T) with
  | some T => seedXor ((sharedList prims q).getD ((sharedTerms i j).idxOf T) zeroSeed)
      (heldSeed prims D parts seed T)
  | none => zeroSeed

omit [∀ t, SampleableType (hs.Range t)] in
theorem pairShift_comm (seed : C.Term → Seed) (q : ι) (i j : C.Party) :
    pairShift prims D parts seed q i j = pairShift prims D parts seed q j i := by
  unfold pairShift
  rw [sharedTerms_comm i j]

/-- The shifts that the cell `q` names. -/
def cellNamed (seed : C.Term → Seed) (q : ι) : Finset Seed :=
  (hiddenTerms D).image (fun T => seedXor (seed T) (prfKey prims q)) ∪
    ((Finset.univ : Finset C.Party).offDiag.image Sym2.mk.uncurry).image
      (Sym2.lift ⟨pairShift prims D parts seed q, pairShift_comm prims D parts seed q⟩)

omit [∀ t, SampleableType (hs.Range t)] in
theorem card_cellNamed (seed : C.Term → Seed) (q : ι) :
    (cellNamed prims D parts seed q).card ≤ (hiddenTerms D).card + C.n.choose 2 := by
  unfold cellNamed
  refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
    (Finset.card_image_le.trans ?_))
  rw [Sym2.card_image_offDiag, Finset.card_univ, Fintype.card_fin]

omit [∀ t, SampleableType (hs.Range t)] in
/-- The seed that a holder of a hidden term derives moves with the common shift. -/
theorem heldSeed_shiftHidden (δ : Seed) (seed : C.Term → Seed) {T : C.Term}
    (hT : ¬ KnownTo D.1 T) :
    heldSeed prims D parts (shiftHidden D δ seed) T = seedXor (heldSeed prims D parts seed T) δ := by
  unfold heldSeed
  cases h : hiddenTermOf prims D parts (prims.setupCell (hiddenInput parts T)) with
  | none =>
    unfold hiddenTermOf at h
    split_ifs at h with hex
    exact (hex ⟨T, hT, rfl⟩).elim
  | some T' =>
    simp only [shiftHidden, (hiddenTermOf_some prims D parts h).1, ↓reduceIte]

theorem seedXor_cancel_left (a b : Seed) : seedXor a (seedXor a b) = b := by
  rw [seedXor_comm a (seedXor a b), seedXor_comm a b, seedXor_seedXor]

omit [∀ t, SampleableType (hs.Range t)] in
/-- Each named shift of a run is named by one cell of its log. -/
theorem listNamed_subset (hinj : PrfKeyInjective prims) (seed : C.Term → Seed) (w : LogState hs C) :
    listNamed prims D (parts, seed, w) ⊆ w.2.toFinset.biUnion (cellNamed prims D parts seed) := by
  intro δ hδ
  simp only [listNamed, Finset.mem_filter, Finset.mem_univ, true_and] at hδ
  rw [Finset.mem_biUnion]
  rcases hδ with ⟨q, hq, T, x, hT, rfl⟩ | ⟨q, hq, L, i, j, T, -, -, hij, hf, rfl, hL⟩
  · refine ⟨_, List.mem_toFinset.2 hq, Finset.mem_union_left _ (Finset.mem_image.2 ⟨T, ?_, ?_⟩)⟩
    · simp [hiddenTerms, hT]
    · simp only [prfKey_prfCell prims hinj, shiftHidden, hT, ↓reduceIte]
      exact seedXor_cancel_left _ _
  · have hT : ¬ KnownTo D.1 T := by
      have h2 := List.find?_some hf
      simpa using h2
    refine ⟨_, List.mem_toFinset.2 hq, Finset.mem_union_right _ (Finset.mem_image.2
      ⟨Sym2.mk i j, Finset.mem_image.2 ⟨(i, j), ?_, rfl⟩, ?_⟩)⟩
    · simp [Finset.mem_offDiag, hij]
    · simp only [Sym2.lift_mk, pairShift, hf, sharedList_setupCell]
      rw [hL, heldSeed_shiftHidden prims D parts δ seed hT, seedXor_comm (heldSeed prims D parts seed T) δ,
        seedXor_seedXor]

end Cells

/-! ## The count -/

section Count

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] in
theorem listCount (hinj : PrfKeyInjective prims) : ListCount prims K circuits settings runLimit := by
  intro D A q bounded r hr
  have hlog := listRun_log_le prims K circuits settings runLimit D A q bounded r hr
  obtain ⟨parts, seed, w⟩ := r
  refine (Finset.card_le_card (listNamed_subset prims D parts hinj seed w)).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((hiddenTerms D).card + C.n.choose 2) fun c _ => card_cellNamed prims D parts seed c).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans hlog)

end Count

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
