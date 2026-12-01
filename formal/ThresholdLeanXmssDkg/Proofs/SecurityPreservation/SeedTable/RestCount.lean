module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Glue
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.RestCost
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.ClassFacts
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.DealtAgree

/-!
# The calls of the program of the shared rest

By `cost_sharedProgram_le`, the program of the shared rest makes no programming call.
With the charge of a call of the class of the seed generation, a real run costs
`treeFuel * step` and `forge` costs at most its budget `forge`.
These counts give the hops `SharedSeedReal`, `SharedSeedIdeal` and `SharedSeedBound`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (costWith cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## Charges -/

theorem cost_zero_le {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type} (oa : OracleComp spec α) :
    cost (fun _ => (0 : ℕ∞)) oa ≤ 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    rw [cost, costWith_query_bind, zero_add]
    exact iSup_le ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem restForgeCharge_zero {σ : Type} :
    restForgeCharge (hs := hs) (C := C) (σ := σ) (fun _ => 0) = fun _ => 0 := by
  funext t
  rcases t with t | t <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekCharge_program :
    peekCharge (callCharge (WorldProgramQuery (hs := hs) (C := C))) =
      callCharge PeekProgramQuery := by
  funext t
  rcases t with t | t
  · rfl
  · simp [peekCharge, callCharge, PeekProgramQuery]

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cellInClass_of_isSeedGenCell {c : ι} (h : IsSeedGenCell prims c) :
    CellInClass prims .seedGen c := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [cellInClass_setupCell]
  cases q <;> (try cases ‹Phase›) <;> simp_all [isSeedGenQuery, queryClass, phaseClass]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem classCharge_le (t : (PeekSpec hs C).Domain) :
    classCharge prims t ≤ peekCharge (callCharge (ClassCall prims)) t := by
  rcases t with (((x | p) | x) | u)
  · rcases x with n | q | y
    · exact zero_le
    · by_cases h : IsSeedGenCell prims q
      · simp [classCharge, peekCharge, callCharge, ClassCall, InClass, h,
          cellInClass_of_isSeedGenCell prims h]
      · simp [classCharge, h]
    · exact zero_le
  · exact zero_le
  · rcases x with n | q | y
    · exact zero_le
    · by_cases h : IsSeedGenCell prims q
      · simp [classCharge, peekCharge, callCharge, ClassCall, InClass, h,
          cellInClass_of_isSeedGenCell prims h]
      · simp [classCharge, h]
    · exact zero_le
  · exact zero_le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem callCharge_inClass_le_ownCost (t : (LocalSpec hs C).Domain) :
    callCharge (InClass prims .seedGen) t ≤ (ownCost (hs := RoSpec hs C) t : ℕ∞) := by
  rcases t with n | q | y
  · simp [callCharge, InClass]
  · unfold callCharge ownCost
    split_ifs <;> simp
  · unfold callCharge ownCost
    split_ifs <;> simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem restForgeCharge_le_forgeHashCost {σ : Type}
    (t : (LocalSpec hs C + (Tsig.OperatorSpec C + StateSpec σ)).Domain) :
    restForgeCharge (callCharge (InClass prims .seedGen)) t ≤
      (forgeHashCost (hs := RoSpec hs C) (C := C) t : ℕ∞) := by
  rcases t with (n | t) | t
  · simp [restForgeCharge, callCharge, InClass]
  · dsimp only [restForgeCharge, callCharge, forgeHashCost]
    split_ifs <;> simp
  · exact zero_le

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-! ## No programming call -/

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of the shared rest makes no programming query. -/
theorem sharedProgramNoProgram : SharedProgramNoProgram prims K circuits settings runLimit := by
  intro D A state keys
  have h := cost_sharedProgram_le prims K circuits settings runLimit (callCharge WorldProgramQuery)
    (fun _ => 0) D A 0
    (fun state vote _ => (cost_callCharge_le_iff _ _ 0).2
      ((noCall_iff _ _).1 (Collision.noProgram_voteRound D A.net state vote)))
    (fun s tree => by simpa using cost_program_run prims K circuits settings D A.net s tree)
    (fun _ => 0) cost_program_adversary 0
    (fun out => by rw [restForgeCharge_zero]; exact cost_zero_le _)
    (cost_dealerTree prims _ fun oa _ => cost_program_free oa)
    (cost_dealerOracles prims _ fun oa _ => cost_program_free oa)
    (cost_dealerWins prims _ fun oa _ => cost_program_free oa) state keys
  have hrem : FirstCounts.remaining runLimit (fun _ => 0) (fun _ => 0) = 0 := by
    simp [FirstCounts.remaining]
  rw [peekCharge_program, hrem, Nat.cast_zero, add_zero, add_zero] at h
  have hb := (cost_callCharge_le_iff PeekProgramQuery _ 0).1 (by simpa using h)
  exact (isQueryBoundP_zero_iff _ _).1 ((isQueryBoundP_congr_pred fun _ => not_not).2 hb)

/-! ## The calls of the class of the seed generation -/

/-- The potential of the runs at the start and the vote of the seed generation are the bound of the
rounds after the seed generation. -/
theorem remaining_start (step : ℕ) :
    step + FirstCounts.remaining runLimit (fun _ => treeFuel circuits settings * step + step)
        (fun _ => 0) =
      (gameRounds circuits settings runLimit - setupRounds) * step := by
  simp only [FirstCounts.remaining, Nat.sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, gameRounds, Nat.add_sub_cancel_left]
  ring

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The calls of the class of the seed generation in the program of the shared rest are the calls of
the rounds of `A.net` after the seed generation and the calls of `A.forge`. -/
theorem sharedProgramClassBound : SharedProgramClassBound prims K circuits settings runLimit := by
  intro D A step forge hr hf state keys
  have hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (InClass prims .seedGen)
      step := fun state sent =>
    (cost_callCharge_le_iff _ _ _).1 ((PFunctor.FreeM.cost_mono
      (callCharge_inClass_le_ownCost prims) _).trans
        ((queryCostAtMost_iff_cost_le _ _ _).1 (hr state sent)))
  have hforge : ∀ out, cost (restForgeCharge (callCharge (InClass prims .seedGen))) (A.forge out) ≤
      (forge : ℕ∞) := fun out =>
    (PFunctor.FreeM.cost_mono (restForgeCharge_le_forgeHashCost prims) _).trans
      ((queryCostAtMost_iff_cost_le _ _ _).1 (hf out))
  have hvote : ∀ state (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
      cost (callCharge (ClassCall prims)) (voteRound worldRoles D A.net state vote) ≤
        (step : ℕ∞) :=
    fun state vote hin => (cost_callCharge_le_iff _ _ _).2
      (Vote.voteRound_isQueryBoundP D A.net state vote (ClassCall prims) step
        (fun state sent => hround state sent) fun j hashed hj => by
          obtain ⟨q, hq, rfl⟩ := hin j hashed hj
          refine FirstCounts.isQueryBoundP_free_setup prims q _ 0 fun h => ?_
          simp only [ClassCall, InClass, cellInClass_setupCell] at h
          rw [hq] at h
          cases h)
  have h := cost_sharedProgram_le prims K circuits settings runLimit (callCharge (ClassCall prims))
    (fun _ => treeFuel circuits settings * step + step) D A step hvote
    (fun s tree => by
      push_cast
      exact add_le_add (cost_class_run prims K circuits settings D A.net step hround s tree) le_rfl)
    (callCharge (InClass prims .seedGen)) (cost_class_adversary prims) forge hforge
    (cost_dealerTree prims _ fun oa h => cost_class_free prims oa h)
    (cost_dealerOracles prims _ fun oa h => cost_class_free prims oa h)
    (cost_dealerWins prims _ fun oa h => cost_class_free prims oa h) state keys
  rw [← remaining_start]
  refine (PFunctor.FreeM.cost_mono (classCharge_le prims) _).trans (h.trans (le_of_eq ?_))
  push_cast
  ring

/-! ## The hops -/

omit [Fintype E] [DecidableEq E] in
/-- The real end of the seed generation claim with the shared event. -/
theorem sharedSeedReal : SharedSeedReal prims K circuits settings runLimit :=
  sharedSeedReal_of_rest prims K circuits settings runLimit
    (sharedProgramNoProgram prims K circuits settings runLimit)
    (sharedRestTable prims K circuits settings runLimit)
    (sharedRestLogged prims K circuits settings runLimit)

omit [Fintype E] [DecidableEq E] in
/-- The budget of the table adversary with the distinguisher of the shared event. -/
theorem sharedSeedBound : SharedSeedBound prims K circuits settings runLimit :=
  sharedSeedBound_of_rest prims K circuits settings runLimit
    (sharedRestTable prims K circuits settings runLimit)
    (sharedProgramClassBound prims K circuits settings runLimit)

omit [Fintype E] [DecidableEq E] in
/-- The proof of `SharedDealtAgree`. -/
theorem sharedDealtAgree : SharedDealtAgree prims K circuits settings runLimit := fun D A =>
  sharedDealtAgree_holds prims K circuits settings runLimit D A

omit [Fintype E] [DecidableEq E] in
/-- The ideal end of the seed generation claim with the shared event. -/
theorem sharedSeedIdeal : SharedSeedIdeal prims K circuits settings runLimit :=
  sharedSeedIdeal_of_rest prims K circuits settings runLimit
    (sharedProgramNoProgram prims K circuits settings runLimit)
    (sharedRestTable prims K circuits settings runLimit)
    (sharedRestLogged prims K circuits settings runLimit)
    (sharedDealtAgree prims K circuits settings runLimit)

end ThresholdLeanXmssSecurity.DkgSecurityProof
