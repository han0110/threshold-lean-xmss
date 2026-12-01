module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Tree
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Count

/-!
# The free digest calls and the salt draws of the game with the keys of the dealer

The seed generation of the simulator makes no honest call of `TailLocal prims`. The rest of the
game pays the honest calls of each run of a tree from the potential `runsLeft`. So `dealtRun`
makes at most `gameBatches * n * termCount C` honest digest calls and as many salt draws.
-/


@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets
    (PBound PState PartyP HonestP StepBoundP)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.DigestBudgets (ClassBound StateBound)
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

/-! ## The seed generation -/

section SeedGen

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- A zero bound of a bind is a zero bound of the continuation at each result of the support. -/
theorem bound_zero_of_bind {ι α β : Type} {spec : OracleSpec ι} {P : ι → Prop}
    (oa : OracleComp spec α)
    (k : α → OracleComp spec β) (h : IsQueryBoundP (oa >>= k) P 0) : ∀ a ∈ support oa,
        IsQueryBoundP (k a) P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro a' ha'
    simp only [support_pure, Set.mem_singleton_iff] at ha'
    subst ha'
    simpa using h
  | query_bind t f ih =>
    intro a ha
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [mem_support_bind_iff] at ha
    obtain ⟨u, -, hu⟩ := ha
    have hn : ¬P t := h.1.resolve_right (by omega)
    exact ih u (by simpa [hn] using h.2 u) a hu

/-- A free call of a digest cell, which `HonestP (TailLocal prims)` counts. -/
def probe : OracleComp (WorldSpec (RoSpec hs C)) Unit :=
  (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr (.inl (prims.setupCell
      (.digest [] zeroSeed))))))
    : OracleComp
      (WorldSpec (RoSpec hs C)) _) >>= fun _ => pure ()

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A property of the results that each continuation with no honest call of `(TailLocal prims)` on
it may assume holds on the support. -/
theorem support_of_cont {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (Q : α → Prop)
    (h : ∀ k : α → OracleComp (WorldSpec (RoSpec hs C)) Unit, (∀ a, Q a → IsQueryBoundP (k a)
        (HonestP (TailLocal prims)) 0) →
      IsQueryBoundP (oa >>= k) (HonestP (TailLocal prims)) 0) :
    ∀ a ∈ support oa, Q a := by
  intro a ha
  by_contra hq
  have hb := bound_zero_of_bind oa _ (h (fun a => if Q a then pure
      () else probe prims) fun a hqa => by
    simp only [hqa, ↓reduceIte]
    exact isQueryBoundP_pure _ _ _) a ha
  simp only [hq, ↓reduceIte, probe, isQueryBoundP_query_bind_iff] at hb
  have ht : HonestP (TailLocal prims)
      (.inr (.inr (.inl (prims.setupCell (.digest [] zeroSeed))))) := ⟨[], zeroSeed, rfl⟩
  exact hb.1.resolve_right (lt_irrefl 0) ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The adversary role makes no honest call. -/
theorem quiet_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (worldRoles.adversary oa) (HonestP (TailLocal prims)) 0 :=
  SetupBudgets.honestP_adversary (TailLocal prims) oa

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the adversary makes no own call of the honest roles. -/
theorem quiet_round {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP oa (fun t => HonestP (TailLocal prims) (.inl (.inl t))) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih => exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl not_false, fun u =>
      by simpa using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A vote round on inputs of the class `vote` makes no honest call of `(TailLocal prims)`. -/
theorem quiet_voteRound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed))
    (hin : ∀ j hashed, input j = some hashed → FirstCounts.IsVote prims hashed) :
    IsQueryBoundP (voteRound worldRoles D net state input) (HonestP (TailLocal prims)) 0 :=
  Vote.voteRound_isQueryBoundP D net state input _ 0 (fun _ _ => quiet_round prims _)
    fun j hashed hj => by
      obtain ⟨q, hq, rfl⟩ := hin j hashed hj
      refine FirstCounts.isQueryBoundP_free_setup prims q _ 0 fun h => ?_
      obtain ⟨salt, history, he⟩ := h
      rw [prims.setupCell_injective he] at hq
      simp [queryClass] at hq

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A private sample on the free copy makes no call of `(TailLocal prims)`. -/
theorem quiet_free_prob {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (free (liftComp oa (LocalSpec hs C))) (HonestP (TailLocal prims)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have e : free (liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl t))) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u =>
          free (liftComp (k u) (LocalSpec hs C)) := by
      rw [liftComp_bind, free_bind]
      rfl
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, fun u => by simpa using ih u⟩

theorem quiet_observe {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (observe oa) (HonestP (TailLocal prims)) 0 := by
  have h := quiet_adversary prims oa
  rw [← fst_observe] at h
  exact (isQueryBoundP_map_iff _ _ _).1 h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem quiet_programSeed (q : SetupQuery C) (value : Seed) :
    IsQueryBoundP (programSeed prims q value) (HonestP (TailLocal prims)) 0 := by
  unfold programSeed program counted
  erw [simulateQ_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  exact (noCall_iff _ _).1 (noCall_query _ _ (by simp [HonestP]))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The start of honest programs with no call of `(TailLocal prims)` makes none and gives steps with
none. -/
theorem startSteps_cont {α β : Type} (D : C.Coalition) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (hp : ∀ j, j ∉ D.1 → PBound (TailLocal prims) (program j) 0) (k : (C.Party → Step
        (RoSpec hs C) C E RealSpec α) → OracleComp (WorldSpec (RoSpec hs C)) β)
    (hk : ∀ st, (∀ j, StepBoundP (TailLocal prims) (st j) 0) → IsQueryBoundP (k st) (HonestP
        (TailLocal prims)) 0) :
    IsQueryBoundP (startSteps worldRoles D program >>= k) (HonestP (TailLocal prims)) 0 := by
  unfold startSteps
  have he : (fun i => if i ∈ D.1 then pure (Step.done none) else worldRoles.honest (advance
      (program i).run)) =
      fun i => free (advance (if i ∈ D.1 then pure none else (program i).run)) := by
    funext i
    split_ifs
    · simp only [advance_pure, free_pure]
    · rfl
  change IsQueryBoundP ((OverPermutation.sequenceFin _) >>= _) _ _
  rw [he]
  refine (SetupBudgets.sequenceFin_free_advance_bindP (TailLocal prims) _
      (fun _ => 0) ?_ k 0 ?_).mono
      (by simp)
  · intro j
    split_ifs with hj
    · exact isQueryBoundP_pure _ _ _
    · exact hp j hj
  · intro st b hb hs
    have hb0 : b = fun _ => 0 := funext fun i => Nat.le_zero.1 (hb i)
    subst hb0
    simpa using hk st hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One round on the real network from steps with no call of `(TailLocal prims)` makes none and
gives such steps. -/
theorem stepRound_cont {α β : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (h : ∀ j, StepBoundP (TailLocal prims)
        (steps j) 0)
    (k : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option
        (Msg E))) → OracleComp (WorldSpec (RoSpec hs C)) β)
    (hk : ∀ st, (∀ j, StepBoundP (TailLocal prims) (st.2.1 j) 0) → IsQueryBoundP (k st)
        (HonestP (TailLocal prims)) 0) :
    IsQueryBoundP (stepRound worldRoles D A state steps >>= k) (HonestP (TailLocal prims)) 0 := by
  refine (SetupBudgets.stepRound_bind_boundP (TailLocal prims) D A state steps
      (fun _ => 0) h k 0 ?_).mono
      (by simp)
  intro st b hb hs
  have hb0 : b = fun _ => 0 := funext fun i => Nat.le_zero.1 (hb i)
  subst hb0
  simpa using hk st hs

theorem stepRound_observed_quiet {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (h : ∀ j, StepBoundP (TailLocal prims)
        (steps j) 0) :
    IsQueryBoundP (stepRound observedRoles D A state steps).run (HonestP (TailLocal prims)) 0 ∧
      ∀ r ∈ support (stepRound observedRoles D A state steps).run,
        ∀ j, StepBoundP (TailLocal prims) (r.1.2.1 j) 0 := by
  have e := seedGenEraseLog_stepRound D A state steps
  unfold seedGenEraseLog at e
  constructor
  · have hb := stepRound_cont prims D A state steps h pure fun _ _ => isQueryBoundP_pure _ _ _
    rw [bind_pure, ← e] at hb
    exact (isQueryBoundP_map_iff _ _ _).1 hb
  · intro r hr
    have hs := support_of_cont prims (stepRound worldRoles D A state steps)
      (fun st => ∀ j, StepBoundP (TailLocal prims) (st.2.1 j) 0) fun k hk => stepRound_cont prims D
          A state steps
          h k hk
    refine hs r.1 ?_
    rw [← e, support_map]
    exact ⟨r, hr, rfl⟩

theorem executeRounds_observed_quiet {α : Type} (D : C.Coalition) (A : NetAdversary
    (RoSpec hs C) C E) (fuel : ℕ)
    (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
        (h : ∀ j, StepBoundP (TailLocal prims) (steps j) 0) :
    IsQueryBoundP (executeRounds observedRoles D A fuel state steps).run (HonestP
        (TailLocal prims)) 0 := by
  have hb := (SetupBudgets.executeRounds_boundP (TailLocal prims) D A fuel state steps
      (fun _ => 0) h).mono
    (le_of_eq (by simp) : ∑ _j : C.Party, (0 : ℕ) ≤ 0)
  rw [← seedGenEraseLog_executeRounds] at hb
  exact (isQueryBoundP_map_iff _ _ _).1 hb

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem seedGenWith_quiet (i : C.Party) (own : Parts C) :
    PBound (TailLocal prims) (seedGenWith prims.hash i own : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C)) 0 := by
  unfold seedGenWith
  exact PBound.of_classes prims
    (DigestBudgets.ClassBound.bind (n := 0) (m := 0) (DigestBudgets.commitRevealEcho_bound prims
        (phase := .seedGen)
      (by decide) _ _) fun _ => DigestBudgets.ClassBound.pure _)
    (DigestBudgets.ClassBound.bind (n := 0) (m := 0) (DigestBudgets.commitRevealEcho_bound prims
        (phase := .seedGen)
      (by decide) _ _) fun _ => DigestBudgets.ClassBound.pure _)

/-- The seed generation of the simulator makes no honest call of `(TailLocal prims)`. -/
theorem worldSeedGen_quiet (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    IsQueryBoundP (worldSeedGen prims D net) (HonestP (TailLocal prims)) 0 := by
  unfold worldSeedGen
  refine isQueryBoundP_bind (n := 0) (m := 0) (quiet_observe prims _) fun p _ => ?_
  obtain ⟨state, early⟩ := p
  refine isQueryBoundP_bind (n := 0) (m := 0) (quiet_free_prob prims _) fun x _ => ?_
  obtain ⟨parameter, seeds, dealt⟩ := x
  refine isQueryBoundP_bind (n := 0) (m := 0) (quiet_free_prob prims _) fun parts _ => ?_
  refine startSteps_cont prims D _ (fun j _ => seedGenWith_quiet prims j _) _ fun steps hsteps => ?_
  obtain ⟨hround, hsupp⟩ := stepRound_observed_quiet prims D net state steps hsteps
  refine isQueryBoundP_bind (n := 0) (m := 0) hround fun r hr => ?_
  obtain ⟨⟨state', steps', sent⟩, calls⟩ := r
  have hs' := hsupp _ hr
  refine isQueryBoundP_bind (n := 0) (m := 0) (quiet_free_prob prims _) fun high _ => ?_
  refine isQueryBoundP_bind (n := 0) (m := 0) (quiet_programSeed prims _ _) fun _ _ => ?_
  refine isQueryBoundP_bind (n := 0) (m := 0) ((noCall_iff _ _).1
      (noCall_mapM _ _ _ fun T => ?_)) fun _ _ => ?_
  · split
    · exact (noCall_iff _ _).2 (quiet_programSeed prims _ _)
    · exact noCall_pure _ _
  refine isQueryBoundP_bind (n := 0) (m := 0) ((noCall_iff _ _).1 (noCall_mapM _ _ _ fun j =>
    noCall_mapM _ _ _ fun i => ?_)) fun _ _ => ?_
  · split
    · exact (noCall_iff _ _).2 (quiet_programSeed prims _ _)
    · exact noCall_pure _ _
  exact isQueryBoundP_bind (n := 0) (m := 0) (executeRounds_observed_quiet prims D net _ state'
      steps'
      hs') fun _ _ =>
    isQueryBoundP_pure _ _ _

end SeedGen

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The dealer -/

section Dealer

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation with only calls of the signing class makes no call of `TailLocal`. -/
theorem noCall_tail_of_onlySign {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : GameCount.OnlySign prims oa) : NoCall (TailLocal prims) oa :=
  noCall_tail_of_classes prims (DigestBudgets.noCall_of_onlySign prims (by decide) h)
    (DigestBudgets.noCall_of_onlySign prims (by decide) h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A local computation with no call of `TailLocal` makes no honest call of `TailLocal` on the free
copy. -/
theorem quiet_free {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (TailLocal prims) oa) :
    IsQueryBoundP (free oa) (HonestP (TailLocal prims)) 0 := by
  rw [noCall_iff] at h
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬TailLocal prims t := h.1.resolve_right (by omega)
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u => free (k u) := by
      rw [free_bind]
      rfl
    have ht' : ¬HonestP (TailLocal prims) (.inr t) := ht
    rw [e, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl ht', fun u => ?_⟩
    have hu := ih u (by simpa [ht] using h.2 u)
    simpa [ht'] using hu

variable (cW : (WorldSpec (RoSpec hs C)).Domain → ℕ∞)
  (hfree : ∀ {α : Type} (oa : OracleComp (LocalSpec hs C) α), NoCall (TailLocal prims) oa →
    cost cW (free oa) ≤ 0)
include hfree

namespace Salt

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The top tree of the dealer costs nothing when free calls with no call of `TailLocal` cost
nothing. -/
theorem cost_dealerTree (publicParam : PublicParam) (seeds : C.Term → Seed) :
    cost cW (free (Tsig.topTree prims.hash.toHash publicParam seeds)) ≤ 0 :=
  hfree _ (noCall_tail_of_onlySign prims (onlySign_topTree prims publicParam seeds))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing oracles of the dealer cost nothing when free calls with no call of `TailLocal` cost
nothing. -/
theorem cost_dealerOracles (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (q : Tsig.Request C)
    (st : TsigState C) :
    cost cW (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
  hfree _ (noCall_tail_of_onlySign prims
    (onlySign_tsigOracles_dealt prims publicParam seeds dealt top q st))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The win test of the dealer costs nothing when free calls with no call of `TailLocal` cost
nothing. -/
theorem cost_dealerWins (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (st : TsigState C)
    (forgery : Tsig.Forgery) :
    cost cW (free (forgeryWins prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery)) ≤ 0 :=
  hfree _ (noCall_tail_of_onlySign prims
    (onlySign_forgeryWins_dealt prims publicParam seeds dealt top st forgery))

end Salt

end Dealer


/-! ## The rest of the game with no emulated run -/

section Rest

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition) (runCost : Tree → ℕ)

variable {p : (LocalSpec hs C).Domain → Prop} (hp : ∀ t, p t → TailLocal prims t)
  (htree : ∀ (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) (s : RealState C net.State),
    IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
        (HonestP p) (runCost tree))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
include hp in
theorem honestP_of_tail (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : HonestP p t) : HonestP (TailLocal prims) t := by
  rcases t with _ | t
  · exact h.elim
  · exact hp t h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
include hp in
theorem cost_free_tail {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (TailLocal prims) oa) :
    cost (callCharge (HonestP p)) (free oa) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2
    (IsQueryBoundP.of_imp (honestP_of_tail prims hp) (quiet_free prims oa h))

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One real run of `tree` from a state with fewer than `runLimit` runs of `tree` costs its part of
the potential. -/
theorem cost_treeRun (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (hlt : s.runs tree < runLimit) :
    costWith (callCharge (HonestP p)) ((treeRun worldRoles prims.hash circuits settings D
        (treeProgram prims.hash K circuits settings) net noMonitor tree).run s)
      (fun z => runsLeft runLimit runCost z.2) ≤ runsLeft runLimit runCost s := by
  unfold treeRun
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hpot : ((runCost tree : ℕ) : ℕ∞) + ((FirstCounts.remaining runLimit runCost
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞) = runsLeft runLimit runCost s := by
    rw [runsLeft, ← FirstCounts.remaining_update runLimit _ s.runs tree hlt, Nat.cast_add,
      add_comm]
  refine (?_ : RCost (callCharge (HonestP p)) _ (fun _ s' => runsLeft runLimit runCost s')
    fun _ => runsLeft runLimit runCost s) s
  refine RCost.bind (K := fun _ _ => ((FirstCounts.remaining runLimit runCost
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞))
    ((RCost.lift ((cost_callCharge_le_iff _ _ _).2 (htree net tree s)) _).mono
      (fun _ _ => le_rfl) fun _ => hpot.le) fun r => ?_
  obtain ⟨state, outputs⟩ := r
  refine RCost.bind (K := fun _ _ => ((FirstCounts.remaining runLimit runCost
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞))
    ((RCost.lift ((cost_callCharge_le_iff _ _ 0).2 (IsQueryBoundP.of_imp (honestP_of_tail prims hp)
      (quiet_free prims _ (noCall_pure _ _)))) _).mono (fun _ _ => le_rfl) fun _ =>
        le_of_eq (zero_add _)) fun bad => ?_
  refine RCost.bind (K := fun _ _ => ((FirstCounts.remaining runLimit runCost
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞))
    ((RCost.lift ((cost_callCharge_le_iff _ _ 0).2 (IsQueryBoundP.of_imp (honestP_of_tail prims hp)
      (quiet_voteRound prims D net state _ fun _ _ h => isVote_bind_treeVote prims h))) _).mono
        (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _)) fun v => ?_
  exact (RCost.set _ _).mono (fun _ _ => le_rfl) fun _ => le_rfl

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_secRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) (s : RealState C net.State)
    (hlt : s.runs tree < runLimit) :
    costWith (callCharge (HonestP p))
      ((secRun prims K circuits settings m D net publicParam seeds dealt emu tree).run s)
      (fun z => runsLeft runLimit runCost z.2) ≤ runsLeft runLimit runCost s := by
  unfold secRun
  rw [StateT.run_bind, StateT.run_get, pure_bind, ite_eq_right
      (by rw [hm]; exact Nat.not_lt_zero _)]
  exact cost_treeRun prims K circuits settings runLimit D runCost hp htree net tree s hlt

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem rcost_secRuns (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, RCost (callCharge (HonestP p))
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
      (fun _ s => runsLeft runLimit runCost s) (runsLeft runLimit runCost)
  | 0 => RCost.pure _ _
  | count + 1 => by
    have rest := rcost_secRuns m hm net publicParam seeds dealt emu tree count
    unfold secRuns
    refine RCost.get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h, StateT.run_bind, PFunctor.FreeM.costWith_bind']
      refine le_trans (costWith_mono _ fun z => ?_)
        (cost_secRun prims K circuits settings runLimit D runCost hp htree m hm net publicParam
          seeds dealt emu tree s (FirstCounts.mayRun_lt runLimit h))
      exact rest z.2
    · rw [ite_eq_right h]
      exact le_rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- A step of the signing oracles of the dealer on the free copy. -/
theorem rcostT_signLift {σ β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β)
    (hx : ∀ st, cost (callCharge (HonestP p)) (free (x.run st)) ≤ 0) (Ψ : RealState C σ → ℕ∞) :
    RCostT (callCharge (HonestP p)) (signLift (σ := σ) x) (fun _ s => Ψ s) (fun s => 0 + Ψ s) :=
  fun st => RCost.lift (hx st) Ψ

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem rcostT_secOracles (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) (q : Tsig.Request C) :
    RCostT (callCharge (HonestP p))
      (secOracles prims K circuits settings runLimit m D A.net publicParam seeds dealt emu
        (dealtWith prims.hash.toHash publicParam seeds dealt top) q)
      (fun _ s => runsLeft runLimit runCost s) (fun s => 0 + runsLeft runLimit runCost s) := by
  have htsig : ∀ q st, cost (callCharge (HonestP p)) (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
    Salt.cost_dealerOracles prims _ (fun oa h => cost_free_tail prims hp oa h) publicParam seeds
      dealt top
  unfold secOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact (RCostT.pure _ _).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _).symm
  · dsimp only
    unfold secTreeRequest
    refine RCostT.bind (K := fun _ s => runsLeft runLimit runCost s)
      ((rcostT_signLift _ (htsig (.tree b)) _).mono (fun _ _ => le_rfl) fun _ => le_rfl)
        fun answer => ?_
    have tail : RCostT (callCharge (HonestP p)) (StateT.lift get >>= fun s : RealState C
        A.net.State =>
        match heldBottom D s.operators b, answer with
        | some tree, some (_, ρ) => pure (some (tree, ρ))
        | _, _ => pure none : StateT (TsigState C) (WorldRealM hs C A.net.State) _)
        (fun _ s => runsLeft runLimit runCost s) (fun s => runsLeft runLimit runCost s) := by
      refine RCostT.get_bind fun s st => ?_
      split <;> exact le_rfl
    by_cases hc : m.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      exact RCostT.bind (RCostT.lift (rcost_secRuns prims K circuits settings runLimit D runCost hp
        htree m hm A.net publicParam seeds dealt emu _ 1)) fun _ => tail
    · simp only [hc, ↓reduceIte]
      exact tail
  all_goals
    dsimp only
    unfold secSignRequest
    refine RCostT.bind (K := fun _ s => runsLeft runLimit runCost s)
      ((RCostT.lift (RCost.modify _ _)).mono (fun _ _ => le_rfl) fun _ => le_of_eq
          (zero_add _).symm) fun _ => ?_
    refine RCostT.get_bind fun s st => ?_
    split
    · exact ((rcostT_signLift _ (htsig _) _) st s).trans (le_of_eq (zero_add _))
    · exact le_rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem cost_adversary_honest (t : (LocalSpec hs C).Domain) :
    cost (callCharge (HonestP p)) (worldRoles.adversary (OracleComp.lift
        (OracleSpec.query t))) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2 (SetupBudgets.honestP_adversary p _)

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing phase with the answers of the dealer costs the runs that remain. -/
theorem rcost_secSigning (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    RCost (callCharge (HonestP p))
      (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (fun _ _ => 0) (fun s => 0 + runsLeft runLimit runCost s) := by
  unfold secSigning
  refine RCost.get_bind fun s => ?_
  cases topHolder D s with
  | none => exact zero_le
  | some kt =>
    simp only
    unfold worldDealer
    simp only [bind_assoc, pure_bind]
    refine (?_ : RCost (callCharge (HonestP p)) _ (fun _ _ => 0) fun s => 0 + runsLeft runLimit
        runCost s) s
    refine RCost.bind (K := fun _ s => 0 + runsLeft runLimit runCost s)
      ((RCost.lift (Salt.cost_dealerTree prims _ (fun oa h => cost_free_tail prims hp oa h) _ _)
        _).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _)) fun top => ?_
    refine RCost.bind (K := fun _ s => runsLeft runLimit runCost s)
      (((RCostT.simulateQ (c := callCharge (HonestP p)) _ (restForgeCharge (fun _ => 0))
        (runsLeft runLimit runCost) (fun t => ?_) _) _).mono
        (fun _ _ => le_rfl) fun s => add_le_add
          (by rw [restForgeCharge_zero (hs := hs) (C := C)]; exact cost_zero_le _) le_rfl)
        fun z => ?_
    · rcases t with t | q | q
      · exact (RCostT.lift (RCost.lift (cost_adversary_honest t) _)).mono
          (fun _ _ => le_rfl) fun _ => le_rfl
      · exact rcostT_secOracles prims K circuits settings runLimit D runCost hp htree m hm A
          publicParam seeds dealt emu _ q
      · rcases q with _ | state
        · exact (RCostT.lift (RCost.map_get _ _)).mono (fun _ _ => le_rfl) fun _ => le_add_self
        · exact (RCostT.lift (RCost.modify _ _)).mono (fun _ _ => le_rfl) fun _ => le_add_self
    · rcases z with ⟨forgery, st⟩
      exact (RCost.lift (Salt.cost_dealerWins prims _ (fun oa h => cost_free_tail prims hp oa h)
        _ _ _ _ st forgery) fun _ => 0).mono (fun _ _ => le_rfl) fun _ => by simp

omit [Fintype E] [DecidableEq E] in
include hp htree in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem rcost_secRest (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    RCost (callCharge (HonestP p))
      (secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (fun _ _ => 0) (fun s => 0 + runsLeft runLimit runCost s) := by
  unfold secRest
  refine RCost.get_bind fun s => ?_
  refine (RCost.bind (K := fun _ _ => 0 + runsLeft runLimit runCost s) (k := fun _ _ => (0 : ℕ∞))
    ((RCost.lift ((cost_callCharge_le_iff _ _ 0).2 (IsQueryBoundP.of_imp
      (honestP_of_tail prims hp) (quiet_voteRound prims D A.net s.adversary _
        fun _ _ h => isVote_map_voteSeed prims h))) fun _ =>
        0 + runsLeft runLimit runCost s).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _))
    fun v => ?_) s
  obtain ⟨state, ok⟩ := v
  refine RCost.bind ((RCost.set _ (fun _ s => 0 + runsLeft runLimit runCost s)).mono
    (fun _ _ => le_rfl) fun _ => le_rfl) fun _ => ?_
  exact RCost.bind (K := fun _ s => 0 + runsLeft runLimit runCost s)
    ((rcost_secRuns prims K circuits settings runLimit D runCost hp htree m hm A.net publicParam
      seeds dealt (committed ok emu) .top runLimit).frame 0 |>.mono
        (fun _ s => le_of_eq (add_comm _ _)) fun s => le_of_eq (add_comm _ _))
    fun _ => rcost_secSigning prims K circuits settings runLimit D runCost hp htree m hm A
      publicParam seeds dealt (committed ok emu)

end Rest

/-! ## The game -/

section GameCount

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition)

omit [Fintype E] [DecidableEq E] in
/-- `dealtRun` with no emulated run makes at most `runLimit` times the sum of the costs of one run
of each tree of honest calls of a predicate inside `TailLocal`. -/
theorem honest_dealtRun {p : (LocalSpec hs C).Domain → Prop} (hp : ∀ t, p t → TailLocal prims t)
    (runCost : Tree → ℕ)
    (htree : ∀ (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) (s : RealState C net.State),
      IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
        s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
          (HonestP p) (runCost tree))
    (m : Mode) (hm : ∀ tree, m.emulated tree = 0) (A : Adversary (RoSpec hs C) C E) :
    IsQueryBoundP (dealtRun prims K circuits settings runLimit m D A) (HonestP p)
      (runLimit * (runCost .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), runCost (.bottom b))) := by
  rw [← cost_callCharge_le_iff]
  unfold dealtRun
  refine (cost_bind_le_add (n := 0) ((cost_callCharge_le_iff _ _ 0).2
    (IsQueryBoundP.of_imp (honestP_of_tail prims hp) (worldSeedGen_quiet prims D A.net)))
    (m := ((runLimit * (runCost .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), runCost
        (.bottom b)) : ℕ) : ℕ∞))
    fun x => ?_).trans (le_of_eq (zero_add _))
  obtain ⟨state, publicParam, seeds, dealt, emu⟩ := x
  refine (cost_bind_le_add (m := 0) ?_ fun _ => cost_pure_le _ _ _).trans (le_of_eq (add_zero _))
  rw [StateT.run'_eq, cost_map_eq]
  have h := rcost_secRest prims K circuits settings runLimit D runCost hp htree m hm A publicParam
    seeds dealt emu (startState D state fun i => (emu i).map fun _ => dealt i)
  refine h.trans (le_of_eq ?_)
  change 0 + ((FirstCounts.remaining runLimit runCost (fun _ => 0) : ℕ) : ℕ∞) = _
  rw [zero_add, show FirstCounts.remaining runLimit runCost (fun _ => 0) =
    runLimit * (runCost .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), runCost (.bottom b)) by
      simp only [FirstCounts.remaining, Nat.sub_zero, ← Finset.mul_sum]; ring]

omit [Fintype E] [DecidableEq E] in
/-- The game with the keys of the dealer and no emulated run makes at most `gameBatches * n *
termCount C` free calls of a digest cell, under all salts together. -/
theorem digest_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) :
    IsQueryBoundP (dealtRun prims K circuits settings runLimit m D A) (HonestP (DigestCall prims))
      (gameBatches settings runLimit * C.n * termCount C) := by
  refine (honest_dealtRun prims K circuits settings runLimit D (digestCall_tail prims) _
    (fun net tree s => treeDigest prims K circuits settings D net tree s) m hm A).mono
      (le_of_eq ?_)
  unfold gameBatches
  simp only [← Finset.sum_mul]
  ring

omit [Fintype E] [DecidableEq E] in
/-- The game with the keys of the dealer and no emulated run makes at most `gameBatches * n *
termCount C` calls of `PRG` at the stream index 2 and the position 0 under the name of a term,
one for each draw of a salt. -/
theorem salt_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) :
    IsQueryBoundP (dealtRun prims K circuits settings runLimit m D A) (HonestP SaltDraw)
      (gameBatches settings runLimit * C.n * termCount C) := by
  refine (honest_dealtRun prims K circuits settings runLimit D (saltDraw_tail prims) _
    (fun net tree s => treeSalt prims K circuits settings D net tree s) m hm A).mono
      (le_of_eq ?_)
  unfold gameBatches
  simp only [← Finset.sum_mul]
  ring

end GameCount

end ThresholdLeanXmssSecurity.DkgSecurityProof
