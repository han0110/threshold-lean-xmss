module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CountsParts
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Rest

/-!
# The free and programming calls of the reference suffix

The cost `cost (callCharge (FreeCharged D T parts))` of the reference suffix is at most `(n + 1) k`.
The commit, parameter, pair and shared key cells are no cells of a shift.
`programBlock` programs one term cell for each known term, and each honest operator derives one
cell for each held known term.
`partsWalk` proves `PartsWalk`, and `partsCount` proves `PartsCount`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal (seedGenAt commitAddress commitDrawsAt deriveAt
  revealNextAt openAddress sharedAddress levelRound commitMail commitInbox revealReady
  programBlock echoNext noCall_secRest_seedGenCell SeedGenCell)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The cost through the embeddings -/

section Embed

variable (p : (WorldSpec (RoSpec hs C)).Domain → Prop)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_free {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    cost (callCharge p) (free oa) ≤ cost (callCharge fun u => p (.inr u)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind t k ih =>
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec (RoSpec hs C)) _) >>=
          fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e, cost, cost, costWith_query_bind, costWith_query_bind]
    exact add_le_add le_rfl (iSup_mono ih)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_liftComp_hash (c : (LocalSpec hs C).Domain → ℕ∞) {β : Type}
    (oa : OracleComp (RoSpec hs C) β) :
    cost c (liftComp oa (LocalSpec hs C)) ≤ cost (fun r => c (.inr r)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inr t)) : OracleComp (LocalSpec hs C) _) >>= fun u =>
          liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e, cost, cost, costWith_query_bind, costWith_query_bind]
    exact add_le_add le_rfl (iSup_mono ih)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_liftComp_sample (c : (LocalSpec hs C).Domain → ℕ∞) (hc : ∀ n, c (.inl n) = 0)
    {β : Type} (oa : ProbComp β) : cost c (liftComp oa (LocalSpec hs C)) ≤ 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inl t)) : OracleComp (LocalSpec hs C) _) >>= fun u =>
          liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e, cost, costWith_query_bind, hc, zero_add]
    exact iSup_le ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_programSeed (prims : Primitives hs C) (q : SetupQuery C) (v : Seed) :
    cost (callCharge p) (programSeed prims q v) ≤
      callCharge p (.inl (.inr ⟨.inl (prims.setupCell q), (prims.setupEquiv q).symm v⟩)) := by
  unfold programSeed program counted
  erw [simulateQ_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  exact cost_query_le _

end Embed

/-! ## The cells that a shift names -/

section Cells

variable (prims : Primitives hs C) (D : C.Coalition) (T : C.Term) (parts : C.Party → Parts C)

/-- The cell of a shift outside `hiddenShifts`. -/
def Charges (Y : ι) : Prop :=
  ∃ δ, Y = shiftCell prims T parts δ ∧ δ ∉ hiddenShifts prims D T parts

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeCharged_free (q : ι) :
    FreeCharged prims D T parts (.inr (.inr (.inl q))) ↔ Charges prims D T parts q := by
  constructor
  · rintro ⟨⟨δ, hc, hδ⟩, -⟩
    exact ⟨δ, Option.some_injective _ hc, hδ⟩
  · rintro ⟨δ, rfl, hδ⟩
    exact ⟨⟨δ, rfl, hδ⟩, fun h => h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeCharged_program (q : ι) (v : hs.Range q) :
    FreeCharged prims D T parts (.inl (.inr ⟨.inl q, v⟩)) ↔ Charges prims D T parts q := by
  constructor
  · rintro ⟨⟨δ, hc, hδ⟩, -⟩
    exact ⟨δ, Option.some_injective _ hc, hδ⟩
  · rintro ⟨δ, he, hδ⟩
    exact ⟨⟨δ, by rw [← he]; rfl, hδ⟩, fun h => h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A charged setup cell is a term cell of the seed generation with a list that is not empty. -/
theorem charges_shape {q : SetupQuery C} (h : Charges prims D T parts (prims.setupCell q)) :
    ∃ L, q = .derive .seedGen .term L ∧ L ≠ [] := by
  obtain ⟨δ, he, -⟩ := h
  rw [shiftCell_eq] at he
  exact ⟨_, prims.setupCell_injective he, by simpa using SeedCompare.holdersList_ne_nil T⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_charges_markCell : ¬ Charges prims D T parts (prims.setupCell markCell) := by
  intro h
  obtain ⟨L, hL, hne⟩ := charges_shape prims D T parts h
  simp only [markCell, SetupQuery.derive.injEq, true_and] at hL
  exact hne hL.symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_charges_hidden {T' : C.Term} (hne : T' ≠ T) (hT' : ¬ KnownTo D.1 T') :
    ¬ Charges prims D T parts (prims.setupCell (hiddenInput parts T')) := by
  rintro ⟨δ, he, hδ⟩
  exact hδ ⟨T', hne, hT', he.symm⟩

/-- The charge of a computation of `H` and `PRG` of an honest operator. -/
abbrev roCharge : (RoSpec hs C).Domain → ℕ∞ := fun r =>
  callCharge (FreeCharged prims D T parts) (.inr (.inr r))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_roSetup (q : SetupQuery C) :
    cost (roCharge prims D T parts) (roSetup prims q) ≤
      if Charges prims D T parts (prims.setupCell q) then 1 else 0 := by
  unfold roSetup
  rw [cost_map_eq]
  refine (cost_query_le _).trans (le_of_eq ?_)
  simp only [roCharge, callCharge, freeCharged_free]
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_roSetup_zero (q : SetupQuery C) (hq : ¬ Charges prims D T parts (prims.setupCell q)) :
    cost (roCharge prims D T parts) (roSetup prims q) ≤ 0 :=
  (cost_roSetup prims D T parts q).trans (by simp [hq])

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_programSeed_zero (q : SetupQuery C) (v : Seed)
    (hq : ¬ Charges prims D T parts (prims.setupCell q)) :
    cost (callCharge (FreeCharged prims D T parts)) (programSeed prims q v) ≤ 0 :=
  (cost_programSeed _ prims q v).trans (by simp [callCharge, freeCharged_program, hq])

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_free_sample {β : Type} (oa : ProbComp β) :
    cost (callCharge (FreeCharged prims D T parts)) (free (liftComp oa (LocalSpec hs C))) ≤ 0 :=
  (cost_free _ _).trans (cost_liftComp_sample _ (fun n => by
    simp [callCharge, FreeCharged, ShiftCharged, cellOf]) oa)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    cost (callCharge (FreeCharged prims D T parts)) (worldRoles.adversary oa) ≤ 0 := by
  have h := SetupBudgets.honestP_adversary
    (fun u : (LocalSpec hs C).Domain => ∃ q, u = .inr (.inl q)) oa
  exact (cost_callCharge_le_iff _ _ 0).2 (FirstCounts.isQueryBoundP_add
    (freeCharged_cases prims D T parts) _ 0 0 h ((noCall_iff _ _).1 (Collision.noProgram_adversary oa)))

/-- The known terms are `k` in the list of all terms. -/
theorem sum_known :
    (C.terms.map fun T' => if KnownTo D.1 T' then (1 : ℕ∞) else 0).sum = (knownTerms D).card := by
  unfold Committee.terms
  rw [Finset.sum_map_toList]
  simp [knownTerms, Finset.sum_boole]

end Cells

/-! ## The programming block -/

section Block

variable {E : Type} (prims : Primitives hs C) (D : C.Coalition) (T : C.Term)
  (parts : C.Party → Parts C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_programBlock (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) :
    cost (callCharge (FreeCharged prims D T parts))
      (programBlock prims D log sent publicParam dealt parts) ≤ (knownTerms D).card := by
  unfold programBlock
  refine (cost_bind_le_add (cost_free_sample prims D T parts _) fun _ => cost_bind_le_add
    (cost_programSeed_zero prims D T parts _ _ fun h => ?_) fun _ => cost_bind_le_add
      (cost_mapM_le _ (fun T' => if KnownTo D.1 T' then (1 : ℕ∞) else 0) (fun T' => ?_) C.terms)
        fun _ => cost_bind_le_add (cost_mapM_le _ (fun _ => 0) (fun j => cost_mapM_le _ (fun _ => 0)
          (fun i => ?_) _ |>.trans (by simp)) _) fun _ => cost_pure_le _ _ 0).trans ?_
  · obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
    cases hL
  · split
    · rename_i j hj
      have hk : KnownTo D.1 T' := by
        have h2 := List.find?_some hj
        simp only [decide_eq_true_eq] at h2
        exact ⟨j, h2.1, h2.2⟩
      simp only [hk, ↓reduceIte]
      exact (cost_programSeed _ _ _ _).trans (by simp only [callCharge]; split_ifs <;> simp)
    · exact cost_pure_le _ _ _
  · split
    · exact cost_programSeed_zero prims D T parts _ _ fun h => by
        obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
        cases hL
    · exact cost_pure_le _ _ _
  · rw [sum_known]
    simp

end Block

/-! ## The local step of round 2 -/

section Reveal

variable {E : Type} (prims : Primitives hs C) (D : C.Coalition) (T : C.Term)
  (parts : C.Party → Parts C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_deriveAt (i : C.Party) (inbox : Mail C E) :
    cost (callCharge fun u => FreeCharged prims D T parts (.inr u))
      (deriveAt prims D parts (termMark D parts T) i inbox) ≤ (knownTerms D).card := by
  unfold deriveAt
  refine (cost_bind_le_add ((cost_liftComp_hash _ _).trans
    (cost_roSetup_zero prims D T parts _ fun h => ?_)) fun _ => cost_bind_le_add
    (cost_mapM_le _ (fun T' => if KnownTo D.1 T' then (1 : ℕ∞) else 0) (fun T' => ?_) C.terms)
      fun _ => cost_bind_le_add (cost_mapM_le _ (fun _ => 0) (fun j => ?_) _) fun _ =>
        cost_pure_le _ _ 0).trans ?_
  · obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
    cases hL
  · by_cases hi : i ∈ C.holders T'
    · simp only [hi, ↓reduceIte]
      refine ((cost_liftComp_hash _ _).trans (cost_roSetup prims D T parts _)).trans ?_
      by_cases hk : KnownTo D.1 T'
      · simp only [hk, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · have hc : ¬ Charges prims D T parts (prims.setupCell (termMark D parts T i inbox T')) := by
          unfold termMark
          split_ifs with he
          · exact not_charges_markCell prims D T parts
          · rw [SeedNormal.termAddress_hidden D parts i inbox T' hk]
            exact not_charges_hidden prims D T parts he hk
        simp only [hc, hk, ↓reduceIte, le_refl]
    · simp only [hi, ↓reduceIte]
      exact cost_pure_le _ _ _
  · split_ifs
    · exact cost_pure_le _ _ _
    · exact (cost_liftComp_hash _ _).trans (cost_roSetup_zero prims D T parts _ fun h => by
        obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
        cases hL)
  · rw [sum_known]
    simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_revealNextAt (committed : C.Party → Mail C E) (i : C.Party) (inbox : Mail C E) :
    cost (callCharge (FreeCharged prims D T parts))
      (free (revealNextAt prims D parts (commitAddress parts) (termMark D parts T) committed i
        inbox)) ≤ (knownTerms D).card := by
  refine (cost_free _ _).trans ?_
  unfold revealNextAt
  refine (cost_bind_le_add (n := 0) (m := (knownTerms D).card) (cost_mapM_le _ (fun _ => 0) (fun k =>
    (cost_liftComp_hash _ _).trans (cost_roSetup_zero prims D T parts _ fun h => ?_)) _ |>.trans
      (by simp)) fun opens => ?_).trans (by simp)
  · obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
    split_ifs at hL <;> cases hL
  · split_ifs
    · refine (cost_bind_le_add (cost_deriveAt prims D T parts i inbox) fun keys =>
        cost_bind_le_add (cost_mapM_le _ (fun _ => 0) (fun j => (cost_liftComp_hash _ _).trans
          (cost_roSetup_zero prims D T parts _ fun h => ?_)) _) fun _ => cost_pure_le _ _ 0).trans
            (by simp)
      obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
      cases hL
    · exact cost_pure_le _ _ _

end Reveal

/-! ## A round of a phase -/

section Level

variable {E : Type} (prims : Primitives hs C) (D : C.Coalition) (T : C.Term)
  (parts : C.Party → Parts C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_levelRound (net : NetAdversary (RoSpec hs C) C E) {X Y β : Type} (fuel : ℕ)
    (state : net.State) (d : C.Party → Option X) (out : C.Party → X → Mail C E)
    (next : C.Party → X → Mail C E → OracleComp (LocalSpec hs C) (Option Y))
    (cont : ℕ → net.State → (C.Party → Option Y) →
      OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option β)))
    (b B : ℕ∞)
    (hnext : ∀ j x inbox, cost (callCharge (FreeCharged prims D T parts)) (free (next j x inbox)) ≤ b)
    (hcont : ∀ f s d', cost (callCharge (FreeCharged prims D T parts)) (cont f s d') ≤ B) :
    cost (callCharge (FreeCharged prims D T parts)) (levelRound D net fuel state d out next cont) ≤
      C.n * b + B := by
  cases fuel with
  | zero => exact cost_pure_le _ _ _
  | succ fuel =>
    rw [levelRound]
    by_cases h1 : ∀ i, i ∉ D.1 → d i = none
    · rw [ite_eq_left h1]
      exact cost_pure_le _ _ _
    rw [ite_eq_right h1]
    refine (cost_bind_le_add (cost_adversary prims D T parts _) fun r => ?_).trans
      (le_of_eq (zero_add _))
    by_cases h2 : ∃ i, i ∉ D.1 ∧ d i = none
    · rw [ite_eq_left h2]
      exact cost_pure_le _ _ _
    rw [ite_eq_right h2]
    refine cost_bind_le_add ((cost_sequenceFin_sum _ (fun _ => b) fun j => ?_).trans
      (le_of_eq ?_)) fun d' => hcont fuel r.1 d'
    · split_ifs <;> (try split) <;> first | exact cost_pure_le _ _ _ | exact hnext _ _ _
    · simp [Finset.sum_const, nsmul_eq_mul]

end Level

/-! ## The reference suffix -/

section Suffix

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem cost_seedGenAt (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (T : C.Term) :
    cost (callCharge (FreeCharged prims D T parts))
      (seedGenAt prims D net state early publicParam dealt parts (commitAddress parts)
        (termMark D parts T)) ≤ ((C.n + 1) * (knownTerms D).card : ℕ) := by
  unfold seedGenAt
  have hdraws : cost (callCharge (FreeCharged prims D T parts))
      (commitDrawsAt prims D (commitAddress parts)) ≤ 0 := by
    unfold commitDrawsAt
    refine (cost_sequenceFin_sum _ (fun _ => 0) fun i => ?_).trans (by simp)
    split_ifs
    · exact cost_pure_le _ _ _
    · refine (cost_free _ _).trans ((cost_mapM_le _ (fun _ => 0) (fun j =>
        (cost_liftComp_hash _ _).trans (cost_roSetup_zero prims D T parts _ fun h => ?_)) _).trans
          (by simp))
      obtain ⟨L, hL, -⟩ := charges_shape prims D T parts h
      cases hL
  have hobs : ∀ (β : Type) (oa : OracleComp (LocalSpec hs C) β),
      cost (callCharge (FreeCharged prims D T parts)) (observe oa) ≤ 0 := fun β oa =>
    (cost_callCharge_le_iff _ _ 0).2 (noFree_observe prims D T parts oa)
  refine (cost_bind_le_add hdraws fun commitments => cost_bind_le_add (hobs _ _) fun r =>
    cost_bind_le_add (cost_programBlock prims D T parts _ _ _ _) fun _ =>
      cost_levelRound prims D T parts net _ _ _ _ _ _ ((knownTerms D).card) (C.n * 0 + 0)
        (fun j _ inbox => cost_revealNextAt prims D T parts _ j inbox) fun f2 s2 d2 =>
          cost_levelRound prims D T parts net _ _ _ _ _ _ 0 0 (fun _ _ _ => ?_) fun _ _ _ =>
            cost_pure_le _ _ _).trans ?_
  · exact (cost_free _ _).trans (cost_pure_le _ _ _)
  · push_cast
    simp only [zero_add, mul_zero, add_zero]
    rw [add_mul, one_mul, add_comm]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The rest of the game makes no free call at a charged cell and no programming call. -/
theorem noFree_secRest (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (parts : C.Party → Parts C) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (st : RealState C A.net.State) :
    IsQueryBoundP ((secRest prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A publicParam
      seeds dealt emu).run' st) (FreeCharged prims D T parts) 0 := by
  have hcases : ∀ t, FreeCharged prims D T parts t → SeedGenCell prims t ∨ WorldProgramQuery t := by
    intro t ht
    rcases freeCharged_cases prims D T parts t ht with h | h
    · rcases t with u | u
      · exact h.elim
      · obtain ⟨q, rfl⟩ := h
        left
        have hc := (freeCharged_free prims D T parts q).1 ht
        obtain ⟨δ, rfl, -⟩ := hc
        exact ⟨_, rfl, rfl⟩
    · exact Or.inr h
  have hprog : NoCall WorldProgramQuery
      ((secRest prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A publicParam seeds dealt
        emu).run' st) := by
    rw [StateT.run'_eq]
    exact noCall_map _ _ (noProg_secRest prims K circuits settings runLimit D _ (fun _ => rfl) A
      publicParam seeds dealt emu st)
  exact FirstCounts.isQueryBoundP_add hcases _ 0 0 ((noCall_iff _ _).1
    (noCall_secRest_seedGenCell prims K circuits settings runLimit D _ (fun _ => rfl) A publicParam
      seeds dealt emu st)) ((noCall_iff _ _).1 hprog)

omit [Fintype E] [DecidableEq E] in
theorem partsWalk : PartsWalk prims K circuits settings runLimit := by
  intro D A T x hT
  rw [suffixAt_eq, ← cost_callCharge_le_iff]
  unfold suffixOf
  refine (cost_bind_le_add (cost_seedGenAt prims D A.net _ _ _ _ x.2.2 T) fun p => ?_).trans
    (le_of_eq (add_zero _))
  refine (cost_bind_le_add ((cost_callCharge_le_iff _ _ 0).2 (noFree_secRest prims K circuits
    settings runLimit D A T x.2.2 _ _ _ _ _)) fun _ => cost_pure_le _ _ 0).trans
      (le_of_eq (add_zero _))

omit [Fintype E] [DecidableEq E] in
theorem partsCount : PartsCount prims K circuits settings runLimit :=
  partsCount_of_walk prims K circuits settings runLimit (partsWalk prims K circuits settings runLimit)

end Suffix

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
