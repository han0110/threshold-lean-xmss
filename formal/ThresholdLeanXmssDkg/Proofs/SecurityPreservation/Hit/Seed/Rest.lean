module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.ZipWith
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.UpToTouch
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.IdealCoupling

/-!
# The rest of the game asks no free cell of the seed generation

With no emulated run, the rest of the game `secRest` makes no free call of `H` in the class of the
seed generation. A real run of a tree makes no such call, the adversary calls only the counted
copy, and the dealer, its signing oracles and the win test make none.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open PFunctor.FreeM (costWith cost costWith_mono)
open ThresholdLeanXmssSecurity.DkgSecurityProof (RCost RCostT)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A free call of `H` at a cell of the seed generation, a commitment, a derive cell or a shared key
cell. -/
def SeedGenCell : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t =>
  ∃ q, t = .inr (.inr (.inl (prims.setupCell q))) ∧ isSeedGenQuery q = true

theorem seedGenCell_honestIn (t : (WorldSpec (RoSpec hs C)).Domain) (h : SeedGenCell prims t) :
    HonestIn prims .seedGen t := by
  obtain ⟨q, rfl, hq⟩ := h
  change CellInClass prims .seedGen (prims.setupCell q)
  rw [cellInClass_setupCell]
  cases q <;> (try cases ‹Phase›) <;> simp_all [isSeedGenQuery, queryClass, phaseClass]

theorem cost_seedGen_free {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (InClass prims .seedGen) oa) :
    cost (callCharge (HonestIn prims .seedGen)) (free oa) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2
    (IsQueryBoundP.of_imp (fun _ h => h) (Draws.free_honestP _ oa ((noCall_iff _ _).1 h)))

theorem cost_seedGen_adversary (t : (LocalSpec hs C).Domain) :
    cost (callCharge (HonestIn prims .seedGen))
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2 (DigestBudgets.honestIn_adversary prims .seedGen _)

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (D : C.Coalition)

omit [Fintype E] [DecidableEq E] in
theorem cost_treeRun_seedGen (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    costWith (callCharge (HonestIn prims .seedGen)) ((treeRun worldRoles prims.hash circuits
      settings D (treeProgram prims.hash K circuits settings) net noMonitor tree).run s)
      (fun _ => 0) ≤ 0 := by
  unfold treeRun
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hrun : IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (HonestIn prims .seedGen) 0 := by
    have h := DigestBudgets.executePhase_bound prims .seedGen D net (treeFuel circuits settings)
      s.adversary (fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (fun _ => 0) fun j _ => treeProgram_seedGen prims K circuits settings j _ tree
    simpa using h
  refine (?_ : RCost (callCharge (HonestIn prims .seedGen)) _ (fun _ _ => 0) fun _ => 0) s
  refine RCost.bind (K := fun _ _ => 0)
    ((RCost.lift ((cost_callCharge_le_iff _ _ _).2 hrun) _).mono (fun _ _ => le_rfl)
      fun _ => by simp) fun r => ?_
  obtain ⟨state, outputs⟩ := r
  refine RCost.bind (K := fun _ _ => 0)
    ((RCost.lift (cost_seedGen_free prims _ (noCall_pure _ _)) _).mono (fun _ _ => le_rfl)
      fun _ => by simp) fun bad => ?_
  refine RCost.bind (K := fun _ _ => 0)
    ((RCost.lift ((cost_callCharge_le_iff _ _ _).2 (FirstCounts.voteRound_honestIn prims .seedGen
      (by decide) D net state _ fun _ _ h => isVote_bind_treeVote prims h)) _).mono
        (fun _ _ => le_rfl) fun _ => by simp) fun v => ?_
  exact (RCost.set _ _).mono (fun _ _ => le_rfl) fun _ => le_rfl

omit [Fintype E] [DecidableEq E] in
theorem rcost_secRuns_seedGen (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, RCost (callCharge (HonestIn prims .seedGen))
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
      (fun _ _ => 0) fun _ => 0
  | 0 => RCost.pure _ _
  | count + 1 => by
    have rest := rcost_secRuns_seedGen m hm net publicParam seeds dealt emu tree count
    unfold secRuns
    refine RCost.get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h, StateT.run_bind, PFunctor.FreeM.costWith_bind']
      refine le_trans (costWith_mono _ fun p => rest p.2) ?_
      unfold secRun
      rw [StateT.run_bind, StateT.run_get, pure_bind,
        ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _)]
      exact cost_treeRun_seedGen prims K circuits settings D net tree s
    · rw [ite_eq_right h]
      exact le_rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem rcostT_signLift_seedGen {σ β : Type}
    (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β)
    (hx : ∀ st, cost (callCharge (HonestIn prims .seedGen)) (free (x.run st)) ≤ 0) :
    RCostT (callCharge (HonestIn prims .seedGen)) (signLift (σ := σ) x)
      (fun _ _ => 0) (fun _ => 0 + 0) :=
  fun st => RCost.lift (hx st) fun _ => 0

omit [Fintype E] [DecidableEq E] in
theorem rcostT_secOracles_seedGen (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (q : Tsig.Request C) :
    RCostT (callCharge (HonestIn prims .seedGen))
      (secOracles prims K circuits settings runLimit m D A.net publicParam seeds dealt emu
        (dealtWith prims.hash.toHash publicParam seeds dealt top) q)
      (fun _ _ => 0) (fun _ => 0 + 0) := by
  have htsig : ∀ q st, cost (callCharge (HonestIn prims .seedGen)) (free ((tsigOracles
      prims.hash.toHash (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
    cost_dealerOracles prims _ (fun oa h => cost_seedGen_free prims oa h) publicParam seeds dealt top
  unfold secOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact (RCostT.pure _ _).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _).symm
  · dsimp only
    unfold secTreeRequest
    refine RCostT.bind (K := fun _ _ => 0)
      ((rcostT_signLift_seedGen prims _ (htsig (.tree b))).mono (fun _ _ => le_rfl) fun _ => le_rfl)
        fun answer => ?_
    have tail : RCostT (callCharge (HonestIn prims .seedGen))
        (StateT.lift get >>= fun s : RealState C A.net.State =>
          match heldBottom D s.operators b, answer with
          | some tree, some (_, ρ) => pure (some (tree, ρ))
          | _, _ => pure none : StateT (TsigState C) (WorldRealM hs C A.net.State) _)
        (fun _ _ => 0) (fun _ => 0) := by
      refine RCostT.get_bind fun s st => ?_
      split <;> exact le_rfl
    by_cases hc : m.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      exact RCostT.bind (RCostT.lift (rcost_secRuns_seedGen prims K circuits settings runLimit D m
        hm A.net publicParam seeds dealt emu _ 1)) fun _ => tail
    · simp only [hc, ↓reduceIte]
      exact tail
  all_goals
    dsimp only
    unfold secSignRequest
    refine RCostT.bind (K := fun _ _ => 0)
      ((RCostT.lift (RCost.modify _ _)).mono (fun _ _ => le_rfl) fun _ =>
        le_of_eq (zero_add _).symm) fun _ => ?_
    refine RCostT.get_bind fun s st => ?_
    split
    · exact ((rcostT_signLift_seedGen prims _ (htsig _)) st s).trans (le_of_eq (zero_add _))
    · exact le_rfl

omit [Fintype E] [DecidableEq E] in
theorem rcost_secSigning_seedGen (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) :
    RCost (callCharge (HonestIn prims .seedGen))
      (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (fun _ _ => 0) (fun _ => 0) := by
  unfold secSigning
  refine RCost.get_bind fun s => ?_
  cases topHolder D s with
  | none => exact zero_le
  | some kt =>
    simp only
    unfold worldDealer
    simp only [bind_assoc, pure_bind]
    refine (?_ : RCost (callCharge (HonestIn prims .seedGen)) _ (fun _ _ => 0) fun _ => 0) s
    refine RCost.bind (K := fun _ _ => 0)
      ((RCost.lift (cost_dealerTree prims _ (fun oa h => cost_seedGen_free prims oa h) _ _)
        _).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _)) fun top => ?_
    refine RCost.bind (K := fun _ _ => 0)
      (((RCostT.simulateQ (c := callCharge (HonestIn prims .seedGen)) _ (fun _ => 0) (fun _ => 0)
        (fun t => ?_) _) _).mono (fun _ _ => le_rfl) fun s => by simpa using cost_zero_le _) fun p => ?_
    · rcases t with t | q | q
      · exact RCostT.lift ((RCost.lift (cost_seedGen_adversary prims t) _).mono
          (fun _ _ => le_rfl) fun _ => le_rfl)
      · exact rcostT_secOracles_seedGen prims K circuits settings runLimit D m hm A publicParam
          seeds dealt emu _ q
      · rcases q with _ | state
        · exact (RCostT.lift (RCost.map_get _ _)).mono (fun _ _ => le_rfl) fun _ => le_add_self
        · exact (RCostT.lift (RCost.modify _ _)).mono (fun _ _ => le_rfl) fun _ => le_add_self
    · rcases p with ⟨forgery, st⟩
      exact (RCost.lift (cost_dealerWins prims _ (fun oa h => cost_seedGen_free prims oa h) _ _ _ _
        st forgery) fun _ => 0).mono (fun _ _ => le_rfl) fun _ => by simp

omit [Fintype E] [DecidableEq E] in
/-- With no emulated run, the rest of the game makes no free call in the class of the seed
generation, from each state. -/
theorem noCall_secRest_seedGen (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (st : RealState C A.net.State) :
    NoCall (HonestIn prims .seedGen)
      ((secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu).run' st) := by
  have h : RCost (callCharge (HonestIn prims .seedGen))
      (secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (fun _ _ => 0) (fun _ => 0) := by
    unfold secRest
    refine RCost.get_bind fun s => ?_
    refine (RCost.bind (K := fun _ _ => 0) (k := fun _ _ => (0 : ℕ∞))
      ((RCost.lift ((cost_callCharge_le_iff _ _ _).2 (FirstCounts.voteRound_honestIn prims .seedGen
        (by decide) D A.net s.adversary _ fun _ _ h => isVote_map_voteSeed prims h))
          fun _ => 0).mono (Φ' := fun _ => (0 : ℕ∞)) (fun _ _ => le_rfl) fun _ => by simp)
      fun v => ?_) s
    obtain ⟨state, ok⟩ := v
    refine RCost.bind ((RCost.set _ (fun _ _ => 0)).mono (fun _ _ => le_rfl) fun _ => le_rfl)
      fun _ => ?_
    exact RCost.bind (K := fun _ _ => 0)
      (rcost_secRuns_seedGen prims K circuits settings runLimit D m hm A.net publicParam seeds
        dealt (committed ok emu) .top runLimit)
      fun _ => rcost_secSigning_seedGen prims K circuits settings runLimit D m hm A publicParam
        seeds dealt (committed ok emu)
  rw [noCall_iff, ← cost_callCharge_le_iff, StateT.run'_eq, cost_map_eq]
  have h0 := h st
  simpa [cost] using h0

omit [Fintype E] [DecidableEq E] in
/-- The rest of the game asks no free cell of the seed generation. -/
theorem noCall_secRest_seedGenCell (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (st : RealState C A.net.State) :
    NoCall (SeedGenCell prims)
      ((secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu).run' st) :=
  noCall_mono _ (seedGenCell_honestIn prims) (noCall_secRest_seedGen prims K circuits settings
    runLimit D m hm A publicParam seeds dealt emu st)

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
