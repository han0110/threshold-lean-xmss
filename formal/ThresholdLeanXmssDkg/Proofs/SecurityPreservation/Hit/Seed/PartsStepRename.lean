module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepDerive

/-!
# The private commitments at the shifted addresses

`pairRun` asks the honest commitments in the private cache at the commit addresses of the
unshifted parts, and `pairShiftRun` at those of the shifted parts. The swap `swapCommit` of the
two commit cells of each pair sends one suffix to the other, so the two runs have one law of the
flag. `commitSide_of_shift` gives `CommitSide` from `CommitShift`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal (commitAddress termAddress openAddress
  openAddress_corrupt openAddress_self)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## A state map of a run in law -/

/-- A map of the state that commutes in law with each step of two handlers commutes in law with
each run. -/
theorem run_map_state_evalDist {κ : Type} {spec : OracleSpec κ} {σ τ α : Type}
    (impl₁ : QueryImpl spec (StateT σ ProbComp)) (impl₂ : QueryImpl spec (StateT τ ProbComp))
    (φ : σ → τ) (h : ∀ t s, (fun r => (r.1, φ r.2)) <$> (impl₁ t).run s =ᵈ (impl₂ t).run (φ s))
    (oa : OracleComp spec α) (s : σ) :
    (fun r => (r.1, φ r.2)) <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (φ s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]; exact EvalDistEq.refl _
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, map_bind, OracleQuery.input_query,
      OracleQuery.cont_query, liftM, monadLift_self]
    refine (EvalDistEq.bind_right _ fun (r : spec.Range t × σ) => ih r.1 r.2).trans ?_
    have e := (h t s).bind_left (fun p : spec.Range t × τ => (simulateQ impl₂ (k p.1)).run p.2)
    rw [bind_map_left] at e
    exact e

/-! ## The swap of two commit cells of each pair -/

section Swap

variable (R R' : C.Party → C.Party → List Seed)

/-- The commit cell of `(i, j)` with the reveal `R i j` goes to the reveal `R' i j` and back. Each
other cell stays. -/
def swapCommit : SetupQuery C → SetupQuery C
  | .commit .seedGen i j r =>
      .commit .seedGen i j (if r = R i j then R' i j else if r = R' i j then R i j else r)
  | q => q

theorem swapCommit_commit (i j : C.Party) (r : List Seed) :
    swapCommit R R' (.commit .seedGen i j r) =
      .commit .seedGen i j (if r = R i j then R' i j else if r = R' i j then R i j else r) := rfl

theorem swapCommit_of_not {q : SetupQuery C} (hq : ∀ i j r, q ≠ .commit .seedGen i j r) :
    swapCommit R R' q = q := by
  unfold swapCommit
  split
  · next i j r => exact absurd rfl (hq i j r)
  · rfl

theorem swapCommit_swapCommit (q : SetupQuery C) : swapCommit R R' (swapCommit R R' q) = q := by
  by_cases hq : ∃ i j r, q = .commit .seedGen i j r
  · obtain ⟨i, j, r, rfl⟩ := hq
    rw [swapCommit_commit, swapCommit_commit]
    congr 1
    by_cases h₁ : r = R i j
    · subst h₁
      by_cases h₂ : R' i j = R i j <;> simp [h₂]
    · by_cases h₂ : r = R' i j
      · subst h₂
        simp [h₁]
      · simp [h₁, h₂]
  · push Not at hq
    rw [swapCommit_of_not R R' hq, swapCommit_of_not R R' hq]

theorem swapCommit_of_eq {i j : C.Party} (h : R i j = R' i j) (r : List Seed) :
    swapCommit R R' (.commit .seedGen i j r) = .commit .seedGen i j r := by
  rw [swapCommit_commit]
  congr 1
  by_cases h₁ : r = R i j
  · rw [ite_eq_left h₁, h₁, h]
  · rw [ite_eq_right h₁]
    by_cases h₂ : r = R' i j
    · rw [ite_eq_left h₂, h₂, h]
    · rw [ite_eq_right h₂]

theorem pairCell_swapCommit (prims : Primitives hs C) (D : C.Coalition) (q : SetupQuery C) :
    PairCell prims D (prims.setupCell (swapCommit R R' q)) ↔ PairCell prims D (prims.setupCell q) := by
  have key : ∀ q', PairCell prims D (prims.setupCell q') ↔
      ∃ i j r, i ∉ D.1 ∧ j ∉ D.1 ∧ q' = .commit .seedGen i j r := fun q' =>
    ⟨fun ⟨i, j, r, hi, hj, h⟩ => ⟨i, j, r, hi, hj, prims.setupCell_injective h⟩,
      fun ⟨i, j, r, hi, hj, h⟩ => ⟨i, j, r, hi, hj, h ▸ rfl⟩⟩
  rw [key, key]
  by_cases hq : ∃ i j r, q = .commit .seedGen i j r
  · obtain ⟨i, j, r, rfl⟩ := hq
    rw [swapCommit_commit]
    constructor
    · rintro ⟨i', j', r', hi, hj, h⟩
      simp only [SetupQuery.commit.injEq, true_and] at h
      exact ⟨i, j, r, h.1 ▸ hi, h.2.1 ▸ hj, rfl⟩
    · rintro ⟨i', j', r', hi, hj, h⟩
      simp only [SetupQuery.commit.injEq, true_and] at h
      exact ⟨i, j, _, h.1 ▸ hi, h.2.1 ▸ hj, rfl⟩
  · push Not at hq
    rw [swapCommit_of_not R R' hq]

end Swap

/-! ## The private cache through a map of the setup queries -/

section Rename

variable [DecidableEq ι] (prims : Primitives hs C) (σ : SetupQuery C → SetupQuery C)

/-- The cache `p` read through the map `σ` of the setup queries. At the cell of a setup query `q` it
holds the seed of the cell of `σ q`. Each other cell stays. -/
def renameCache (p : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun c => if h : ∃ q, prims.setupCell q = c then
    h.choose_spec ▸ (p (prims.setupCell (σ h.choose))).map (reseed prims (σ h.choose) h.choose)
  else p c

omit [DecidableEq ι] in
theorem renameCache_setupCell (p : hs.QueryCache) (q : SetupQuery C) :
    renameCache prims σ p (prims.setupCell q) =
      (p (prims.setupCell (σ q))).map (reseed prims (σ q) q) := by
  have key : ∀ (q' : SetupQuery C) (e : prims.setupCell q' = prims.setupCell q),
      (e ▸ (p (prims.setupCell (σ q'))).map (reseed prims (σ q') q') :
        Option (hs.Range (prims.setupCell q))) =
        (p (prims.setupCell (σ q))).map (reseed prims (σ q) q) := by
    intro q' e
    obtain rfl := prims.setupCell_injective e
    rfl
  simp only [renameCache, QueryCache.ofFn_apply]
  split
  · exact key _ _
  · rename_i hn
    exact absurd ⟨q, rfl⟩ hn

omit [DecidableEq ι] in
theorem renameCache_of_not (p : hs.QueryCache) {c : ι} (h : ∀ q, prims.setupCell q ≠ c) :
    renameCache prims σ p c = p c := by
  simp only [renameCache, QueryCache.ofFn_apply]
  rw [dite_eq_right]
  rintro ⟨q, hq⟩
  exact absurd hq (h q)

omit [DecidableEq ι] in
theorem renameCache_empty : renameCache prims σ (∅ : hs.QueryCache) = ∅ := by
  refine QueryCache.ext fun c => ?_
  by_cases hc : ∃ q, prims.setupCell q = c
  · obtain ⟨q, rfl⟩ := hc
    rw [renameCache_setupCell]
    rfl
  · push Not at hc
    rw [renameCache_of_not prims σ _ hc]

theorem renameCache_cacheQuery (hσ : ∀ q, σ (σ q) = q) (p : hs.QueryCache) (q : SetupQuery C)
    (u : hs.Range (prims.setupCell (σ q))) :
    renameCache prims σ (p.cacheQuery (prims.setupCell (σ q)) u) =
      (renameCache prims σ p).cacheQuery (prims.setupCell q) (reseed prims (σ q) q u) := by
  refine QueryCache.ext fun c => ?_
  by_cases hc : ∃ q', prims.setupCell q' = c
  · obtain ⟨q', rfl⟩ := hc
    rw [renameCache_setupCell]
    by_cases h : q' = q
    · subst h
      simp
    · have h' : prims.setupCell (σ q') ≠ prims.setupCell (σ q) := fun e =>
        h (by rw [← hσ q', prims.setupCell_injective e, hσ q])
      rw [QueryCache.cacheQuery_of_ne _ _ h',
        QueryCache.cacheQuery_of_ne _ _ (prims.setupCell_injective.ne h), renameCache_setupCell]
  · push Not at hc
    rw [renameCache_of_not prims σ _ hc, QueryCache.cacheQuery_of_ne _ _ (Ne.symm (hc _)),
      QueryCache.cacheQuery_of_ne _ _ (Ne.symm (hc _)), renameCache_of_not prims σ _ hc]

end Rename

/-! ## The private world through the swap -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (D : C.Coalition) (Y : ι) (σ : SetupQuery C → SetupQuery C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rewrite of a free call of `H` at the cell of a setup query `q`. -/
theorem cellRw_setupCell (q : SetupQuery C) :
    cellRw prims σ (.inr (.inr (.inl (prims.setupCell q)))) = reseed prims (σ q) q <$>
      (liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C))
        (.inr (.inr (.inl (prims.setupCell (σ q)))))) : OracleComp (WorldSpec (RoSpec hs C)) _) := by
  change free (liftComp (roCell prims σ (prims.setupCell q)) (LocalSpec hs C)) = _
  rw [roCell_setupCell, liftComp_map]
  unfold free
  rw [simulateQ_map]
  rw [show (simulateQ (fun t => query (spec := WorldSpec (RoSpec hs C)) (.inr t))
      (liftComp (query (spec := RoSpec hs C) (.inl (prims.setupCell (σ q))) :
        OracleComp (RoSpec hs C) _) (LocalSpec hs C))) =
      (liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C))
        (.inr (.inr (.inl (prims.setupCell (σ q)))))) :
          OracleComp (WorldSpec (RoSpec hs C)) _) from free_liftComp_query _]

/-- The state map that reads the private cache through `σ`. -/
def renameState (s : PairState hs C) : PairState hs C := (s.1, renameCache prims σ s.2.1, s.2.2)

theorem pairWorld_rename (hσ : ∀ q, σ (σ q) = q)
    (hpair : ∀ q, PairCell prims D (prims.setupCell (σ q)) ↔ PairCell prims D (prims.setupCell q))
    (hfix : ∀ q, ¬ PairCell prims D (prims.setupCell q) → σ q = q)
    (t : (WorldSpec (RoSpec hs C)).Domain) (s : PairState hs C) :
    (fun r => (r.1, renameState prims σ r.2)) <$> ((pairWorld prims D Y ∘ₛ cellRw prims σ) t).run s =ᵈ
      (pairWorld prims D Y t).run (renameState prims σ s) := by
  rcases t with ((u | q | x) | p) | (u | c | x)
  all_goals try (rw [QueryImpl.apply_compose]
                 change (fun r => (r.1, renameState prims σ r.2)) <$>
                   (simulateQ (pairWorld prims D Y) (liftM (OracleSpec.query _))).run s =ᵈ _
                 rw [simulateQ_spec_query]
                 simp only [pairWorld, renameState, StateT.run_mk, Functor.map_map]
                 exact EvalDistEq.refl _)
  rw [QueryImpl.apply_compose]
  by_cases hc : PairCell prims D c
  · obtain ⟨i, j, r, hi, hj, rfl⟩ := hc
    set q : SetupQuery C := .commit .seedGen i j r
    have hq : PairCell prims D (prims.setupCell q) := ⟨i, j, r, hi, hj, rfl⟩
    rw [cellRw_setupCell, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map,
      pairWorld_private prims D ((hpair q).2 hq) Y, pairWorld_private prims D hq Y, Functor.map_map]
    simp only [renameState]
    rw [randomOracle.run_eq, randomOracle.run_eq, renameCache_setupCell]
    cases hv : s.2.1 (prims.setupCell (σ q)) with
    | some v =>
      simp only [Option.map_some, map_pure]
      exact EvalDistEq.refl _
    | none =>
      simp only [Option.map_none, map_bind, map_pure, renameCache_cacheQuery prims σ hσ]
      have e := (SampleableType.map_uniformSample_evalDistEq_of_bijective
        ((prims.setupEquiv (σ q)).trans (prims.setupEquiv q).symm).bijective).bind_left
          (fun v => (pure (v, s.1, (renameCache prims σ s.2.1).cacheQuery (prims.setupCell q) v,
            s.2.2) : ProbComp _))
      rw [bind_map_left] at e
      exact e
  · have hkeep : ∀ q, prims.setupCell q = c → σ q = q := fun q hq => hfix q (hq ▸ hc)
    have e : cellRw prims σ (.inr (.inr (.inl c))) =
        liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr (.inl c)))) := by
      change free (liftComp (roCell prims σ c) (LocalSpec hs C)) = _
      rw [roCell_of_keep prims σ c hkeep, free_liftComp_query]
    rw [e, simulateQ_spec_query, pairWorld_shared prims D hc Y, pairWorld_shared prims D hc Y,
      Functor.map_map]
    exact EvalDistEq.refl _

end World

/-! ## The middle run at the shifted commit addresses -/

section Runs

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E]
  [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The middle run with the commit addresses of the shifted parts. -/
def pairShiftRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) : ProbComp Bool := do
  let x ← (simulateQ (loggedWorld prims D) (dealtPrefix A)).run ((∅, ∅), [])
  let z ← (simulateQ (pairWorld prims D (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T)))
    (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1
      (commitAddress (shiftBy T δ x.1.2.2)) (termAddress D (shiftBy T δ x.1.2.2)))).run
      (x.2, ∅, (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome)
  pure z.2.2.2

/-- For a term `T` with no corrupt holder and each shift `δ` of its holders, the touch at the
shifted hidden cell in the run on the shifted parts has at most the probability of the touch in
`pairShiftRun`. The two runs differ only in the cache that holds the honest commitments. -/
def CommitShift : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed), ¬ KnownTo D.1 T →
    Pr{let b ← shiftRun prims K circuits settings runLimit D A T δ}[b = true] ≤
      Pr{let b ← pairShiftRun prims K circuits settings runLimit D A T δ}[b = true]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem revealTo_ne_nil (phase : Phase) (c : Parts C) (i j : C.Party) : revealTo phase c i j ≠ [] := by
  simp [revealTo]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The reveal of a sender to a receiver does not change under the shift of a term that one of them
does not hold. -/
theorem revealTo_shiftAll_of_not (T : C.Term) (c : C.Party → Seed) (parts : C.Party → Parts C)
    (k j : C.Party) (h : k ∉ C.holders T ∨ j ∉ C.holders T) :
    revealTo .seedGen (shiftAll T c parts k) k j = revealTo .seedGen (parts k) k j := by
  unfold revealTo
  rw [SeedNormal.shiftAll_parameter, SeedNormal.shiftAll_pair]
  congr 2
  refine List.map_congr_left fun T' hT' => SeedNormal.shiftAll_term_ne T T' c parts k fun e => ?_
  subst e
  simp [sharedTerms] at hT'
  rcases h with h | h
  · exact h hT'.2.1
  · exact h hT'.2.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The rewrite by the swap sends the suffix of `pairRun` to the suffix of `pairShiftRun`. -/
theorem suffixAt_swap (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (x : PrefixOut hs C A.net.State) (T : C.Term) (δ : {k // k ∈ C.holders T} → Seed)
    (hT : ¬ KnownTo D.1 T) :
    simulateQ (cellRw prims (swapCommit (fun i j => revealTo .seedGen (x.2.2 i) i j)
        (fun i j => revealTo .seedGen (shiftBy T δ x.2.2 i) i j)))
      (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x (commitAddress x.2.2)
        (termAddress D (shiftBy T δ x.2.2))) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
        (commitAddress (shiftBy T δ x.2.2)) (termAddress D (shiftBy T δ x.2.2)) := by
  rw [suffixAt_cellRw prims K circuits settings runLimit _ D A x _ _ (fun i inbox k hk => ?_)
    (fun l => rfl) (fun l => rfl) (fun l => rfl) (fun q hq => ?_)]
  · congr 1
    funext a b
    simp only [commitAddress, swapCommit_commit, ite_true]
  · by_cases hkD : k ∈ D.1
    · rw [openAddress_corrupt _ _ _ _ _ hkD]
      refine swapCommit_of_eq _ _ ?_ _
      exact (revealTo_shiftAll_of_not T _ x.2.2 k i (Or.inl fun h => hT ⟨k, hkD, h⟩)).symm
    · have hki : k = i := hk.resolve_left hkD
      subst hki
      rw [openAddress_self _ _ _ _ hkD, swapCommit_commit, ite_eq_right (revealTo_ne_nil _ _ _ _).symm,
        ite_eq_right (revealTo_ne_nil _ _ _ _).symm]
  · refine swapCommit_of_not _ _ fun i j r e => ?_
    subst e
    simp [isSeedGenQuery] at hq

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The swap keeps each cell that is no commitment cell between two honest operators. -/
theorem swapCommit_fix (D : C.Coalition) (parts : C.Party → Parts C) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) (hT : ¬ KnownTo D.1 T) (q : SetupQuery C)
    (hq : ¬ PairCell prims D (prims.setupCell q)) :
    swapCommit (fun i j => revealTo .seedGen (parts i) i j)
      (fun i j => revealTo .seedGen (shiftBy T δ parts i) i j) q = q := by
  by_cases hc : ∃ i j r, q = .commit .seedGen i j r
  · obtain ⟨i, j, r, rfl⟩ := hc
    refine swapCommit_of_eq _ _ ?_ _
    refine (revealTo_shiftAll_of_not T _ parts i j ?_).symm
    by_cases hi : i ∈ D.1
    · exact Or.inl fun h => hT ⟨i, hi, h⟩
    · by_cases hj : j ∈ D.1
      · exact Or.inr fun h => hT ⟨j, hj, h⟩
      · exact absurd ⟨i, j, r, hi, hj, rfl⟩ hq
  · push Not at hc
    exact swapCommit_of_not _ _ hc

omit [Fintype E] [DecidableEq E] in
/-- `pairShiftRun` and `pairRun` have one law of the flag. -/
theorem pairShiftRun_eq (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) (hT : ¬ KnownTo D.1 T) :
    Pr{let b ← pairShiftRun prims K circuits settings runLimit D A T δ}[b = true] =
      Pr{let b ← pairRun prims K circuits settings runLimit D A T δ}[b = true] := by
  unfold pairShiftRun pairRun
  rw [DkgSecurityProof.prEvent_bind_wp, DkgSecurityProof.prEvent_bind_wp]
  refine congrArg _ (funext fun x => ?_)
  simp only [bind_pure_comp, prEvent_map]
  rw [← suffixAt_swap prims K circuits settings runLimit D A x.1 T δ hT,
    ← QueryImpl.simulateQ_compose]
  set σ := swapCommit (fun i j => revealTo .seedGen (x.1.2.2 i) i j)
    (fun i j => revealTo .seedGen (shiftBy T δ x.1.2.2 i) i j)
  have h := run_map_state_evalDist _ _ (renameState prims σ)
    (pairWorld_rename prims D (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T)) σ
      (swapCommit_swapCommit _ _) (pairCell_swapCommit _ _ prims D)
      (swapCommit_fix prims D x.1.2.2 T δ hT))
    (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1 (commitAddress x.1.2.2)
      (termAddress D (shiftBy T δ x.1.2.2)))
    (x.2, ∅, (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome)
  have e : renameState prims σ ((x.2, ∅,
      (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome) : PairState hs C) =
      (x.2, ∅, (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome) := by
    simp only [renameState, renameCache_empty]
  rw [e] at h
  rw [← h.prEvent_eq, prEvent_map]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- `CommitShift` gives `CommitSide`. -/
theorem commitSide_of_shift (shift : CommitShift prims K circuits settings runLimit) :
    CommitSide prims K circuits settings runLimit := fun D A T δ hT =>
  (shift D A T δ hT).trans_eq (pairShiftRun_eq prims K circuits settings runLimit D A T δ hT)

end Runs

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
