module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.SetupFrame
public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Counts
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Birthday
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.OneKey
public import ThresholdLeanXmssDkg.Proofs.QueryCost
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Cost

/-!
# The calls of the pieces of the shared rest

A real run of a tree makes at most `treeFuel * step` calls of the class of the seed generation,
all by the adversary. The dealer, its signing oracles and the win test call `H` only off the setup
cells, so they make none. No piece makes a programming call.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_map onlySign_pure Only onlyVal allQueries_onlyVal onlyHash mapHash_onlyHash
  lanesAgree_signLanes)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open PFunctor.FreeM (costWith cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## Counts as costs -/

section Charge

variable {κ : Type} {spec : OracleSpec.{0, 0} κ}

/-- `QueryCostAtMost` is a bound on the worst-case cost. -/
theorem queryCostAtMost_iff_cost_le {α : Type} (x : OracleComp spec α) (w : κ → ℕ) (n : ℕ) :
    QueryCostAtMost x w n ↔ cost (fun t => (w t : ℕ∞)) x ≤ n :=
  (PFunctor.FreeM.isChargeBound_iff_isRollBound_nat x w n).symm.trans
    PFunctor.FreeM.isChargeBound_iff_cost_natCast_le

/-- One for each call of `p`. -/
def callCharge (p : κ → Prop) (t : κ) : ℕ∞ := ((if p t then 1 else 0 : ℕ) : ℕ∞)

theorem cost_callCharge_le_iff (p : κ → Prop) {α : Type} (oa : OracleComp spec α) (n : ℕ) :
    cost (callCharge p) oa ≤ n ↔ IsQueryBoundP oa p n :=
  ((queryCostAtMost_iff_cost_le _ _ _).symm.trans
    (SigningStronglyUnforgeable.isQueryBoundP_iff_queryCostAtMost oa p n).symm)

theorem cost_map_eq (c : κ → ℕ∞) {α β : Type} (f : α → β) (oa : OracleComp spec α) :
    cost c (f <$> oa) = cost c oa :=
  PFunctor.FreeM.costWith_map' _ _ _

end Charge

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-! ## A real run of a tree -/

section Run

variable {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The record of a phase changes no cost. -/
theorem cost_executePhaseR (c : (WorldSpec (RoSpec hs C)).Domain → ℕ∞) {κ : Type}
    {G : OracleSpec κ} {α ρ : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (blank : ρ) (fuel : ℕ) (st : A.State)
    (program : C.Party → OracleComp (PartySpec (RoSpec hs C) C E G) (Option α × ρ)) :
    cost c (executePhaseR worldRoles D A blank fuel st program) =
      cost c (executePhase worldRoles D A fuel st fun i => dropRecord (program i)) := by
  rw [executePhaseR_erase worldRoles (fun g oa => worldRoles_honest_map g oa) D A blank,
    cost_map_eq]

end Run

/-! ## The dealer -/

section Dealer

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `Eval'` calls `H` only off the setup cells. -/
theorem onlySign_eval (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) : OnlySign prims (Tsig.eval prims.hash.toHash keys i J x message) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← eval_withLanes (L := GameCount.signLanes prims), ← mapHash_onlyHash,
    ← Reduction.MapMonad.eval_map_monad (m := Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Round 2 of signing calls `H` only off the setup cells, when its shares do. -/
theorem onlySign_signRound2With (share : Tsig.Point → OracleComp (LocalSpec hs C) Digest)
    (hshare : ∀ x, OnlySign prims (share x)) (publicParam : PublicParam) (J : C.Quorum)
    (c : Digest) (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    OnlySign prims
      (Reduction.signRound2With prims.hash.toHash share publicParam J c e message parts) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← signRound2With_withLanes hL, ← mapHash_onlyHash]
  have e : onlyVal (Reduction.signRound2With (onlyHash prims)
      (fun x => (⟨share x, (onlySign_iff prims _).1 (hshare x)⟩ :
        Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims) Digest))
      publicParam J c e message parts) =
      Reduction.signRound2With (mapHash onlyVal (onlyHash prims)) share publicParam J c e message
        parts :=
    Reduction.MapMonad.signRound2With_map_monad (m := Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) onlyVal (fun _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _
  rw [← e]
  exact allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest signature of the dealer calls `H` only off the setup cells. -/
theorem onlySign_honestSignature (dealer : Tsig.Dealer C) (e : LeafIndex) (message : Message) :
    OnlySign prims (Tsig.honestSignature prims.hash.toHash dealer e message) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← honestSignature_withLanes hL, ← mapHash_onlyHash,
    ← Reduction.MapMonad.honestSignature_map_monad (m := Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Verification calls `H` only off the setup cells. -/
theorem onlySign_verifyWith (pk : PublicKey) (message : Message) (signature : Signature) :
    OnlySign prims (verifyWith prims.hash.toHash.lanes pk message signature) := by
  have hL := lanesAgree_signLanes prims
  have hl : (fun x => onlyVal ((onlyHash prims).lanes x)) = GameCount.signLanes prims := by
    funext x
    simp only [onlyHash, onlyVal]
  have h := allQueries_onlyVal (verifyWith (onlyHash prims).lanes pk message signature)
  rw [verifyWith_map_monad (m := Only (spec := LocalSpec hs C) (GameCount.LocalSignCall prims))
    onlyVal (fun _ => rfl) (fun _ _ => rfl), hl, hL.verifyWith_eq] at h
  rw [onlySign_iff]
  exact h

/-- A program of the signing layer calls `H` only off the setup cells, from each state. -/
def SignOnly {α : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) : Prop :=
  ∀ t, OnlySign prims (x.run t)

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SignOnly.bind {α β : Type} {x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α}
    {f : α → StateT (TsigState C) (OracleComp (LocalSpec hs C)) β} (hx : SignOnly prims x)
    (hf : ∀ a, SignOnly prims (f a)) : SignOnly prims (x >>= f) := fun t => by
  rw [StateT.run_bind]
  exact onlySign_bind prims (hx t) fun p => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_pure {α : Type} (a : α) :
    SignOnly prims (pure a : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) := fun t => by
  rw [StateT.run_pure]
  exact onlySign_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_get_bind {α : Type}
    {f : TsigState C → StateT (TsigState C) (OracleComp (LocalSpec hs C)) α}
    (h : ∀ t, OnlySign prims ((f t).run t)) : SignOnly prims (get >>= f) := fun t => by
  rw [run_get_bind]
  exact h t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_set (t' : TsigState C) :
    SignOnly prims (set t' : StateT (TsigState C) (OracleComp (LocalSpec hs C)) PUnit) :=
  fun t => by
  rw [StateT.run_set]
  exact onlySign_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_modify (f : TsigState C → TsigState C) :
    SignOnly prims (modify f : StateT (TsigState C) (OracleComp (LocalSpec hs C)) PUnit) :=
  fun t => by
  rw [StateT.run_modify]
  exact onlySign_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_liftM {α : Type} {oa : OracleComp (LocalSpec hs C) α} (h : OnlySign prims oa) :
    SignOnly prims (liftM oa : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α) :=
  fun t => by
  change OnlySign prims (oa >>= fun a => pure (a, t))
  exact onlySign_bind prims h fun _ => onlySign_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_map {α β : Type} {x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) α}
    (f : α → β) (hx : SignOnly prims x) : SignOnly prims (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun _ => signOnly_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signOnly_bottomOnce (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    SignOnly prims (bottomOnce (dealtWith prims.hash.toHash publicParam seeds dealt top) b) := by
  unfold bottomOnce
  refine signOnly_get_bind prims fun t => ?_
  split
  · exact signOnly_pure prims _ t
  · exact ((signOnly_liftM prims (onlySign_bottomTree prims publicParam seeds top b)).bind
      fun _ => (signOnly_modify prims _).bind fun _ => signOnly_pure prims _) t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing oracles on the dealt keys call `H` only off the setup cells. -/
theorem onlySign_tsigOracles_dealt (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (q : Tsig.Request C)
    (t : TsigState C) :
    OnlySign prims ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run t) := by
  revert t
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · unfold tsigOracles corruptOracle
    refine signOnly_get_bind prims fun t => ?_
    split_ifs
    · exact signOnly_pure prims _ t
    · exact ((signOnly_set prims _).bind fun _ => signOnly_pure prims _) t
  · unfold tsigOracles treeOracle
    refine (signOnly_bottomOnce prims publicParam seeds dealt top b).bind fun o => ?_
    rcases o with _ | tree
    · exact signOnly_pure prims _
    · exact (signOnly_liftM prims (FirstCounts.onlySign_F prims _ _)).bind fun _ =>
        signOnly_pure prims _
  · unfold tsigOracles round1Oracle
    refine signOnly_get_bind prims fun t => ?_
    split_ifs
    · exact signOnly_pure prims _ t
    · exact ((signOnly_set prims _).bind fun _ =>
        signOnly_map prims _ (signOnly_liftM prims (onlySign_eval prims _ _ _ _ _))) t
  · unfold tsigOracles round2Oracle
    refine signOnly_get_bind prims fun t => ?_
    split_ifs
    · exact signOnly_pure prims _ t
    · refine ((signOnly_bottomOnce prims publicParam seeds dealt top _).bind fun o => ?_) t
      rcases o with _ | tree
      · exact signOnly_pure prims _
      refine (signOnly_liftM prims (onlySign_eval prims _ _ _ _ _)).bind fun own => ?_
      refine (signOnly_liftM prims (onlySign_signRound2With prims _
        (fun x => onlySign_eval prims _ _ _ _ _) _ _ _ _ _ _)).bind fun r => ?_
      rcases r with _ | values
      · exact signOnly_pure prims _
      · exact (signOnly_modify prims _).bind fun _ => signOnly_pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing oracles on the dealt keys make no call of the class of the seed generation. -/
theorem noCall_tsigOracles_dealt (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (q : Tsig.Request C)
    (t : TsigState C) :
    NoCall (InClass prims .seedGen) ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run t) :=
  DigestBudgets.noCall_of_onlySign prims (by decide)
    (onlySign_tsigOracles_dealt prims publicParam seeds dealt top q t)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The win test on the dealt keys calls `H` only off the setup cells. -/
theorem onlySign_forgeryWins_dealt (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (st : TsigState C)
    (forgery : Tsig.Forgery) :
    OnlySign prims (forgeryWins prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery) := by
  unfold forgeryWins
  refine onlySign_bind prims (onlySign_verifyWith prims _ _ _) fun verified => ?_
  dsimp only
  split_ifs
  · simp only [pure_bind]
    exact onlySign_pure prims _
  · simp only [pure_bind]
    exact onlySign_bind prims (onlySign_honestSignature prims _ _ _) fun _ =>
      onlySign_pure prims _

variable (cW : (WorldSpec (RoSpec hs C)).Domain → ℕ∞)
  (hfree : ∀ {α : Type} (oa : OracleComp (LocalSpec hs C) α),
    NoCall (InClass prims .seedGen) oa → cost cW (free oa) ≤ 0)
include hfree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_dealerTree (publicParam : PublicParam) (seeds : C.Term → Seed) :
    cost cW (free (Tsig.topTree prims.hash.toHash publicParam seeds)) ≤ 0 :=
  hfree _ (DigestBudgets.noCall_of_onlySign prims (by decide)
    (onlySign_topTree prims publicParam seeds))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_dealerOracles (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (q : Tsig.Request C)
    (st : TsigState C) :
    cost cW (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
  hfree _ (noCall_tsigOracles_dealt prims publicParam seeds dealt top q st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_dealerWins (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (top : Tsig.TopTree) (st : TsigState C)
    (forgery : Tsig.Forgery) :
    cost cW (free (forgeryWins prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery)) ≤ 0 :=
  hfree _ (DigestBudgets.noCall_of_onlySign prims (by decide)
    (onlySign_forgeryWins_dealt prims publicParam seeds dealt top st forgery))

end Dealer

/-! ## Programming calls -/

section Program

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_program_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    cost (callCharge WorldProgramQuery) (free oa) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2 ((noCall_iff _ _).1 (Collision.noProgram_free _))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_program_adversary (t : (LocalSpec hs C).Domain) :
    cost (callCharge WorldProgramQuery)
      (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))) ≤ 0 :=
  (cost_callCharge_le_iff _ _ 0).2 ((noCall_iff _ _).1 (Collision.noProgram_adversary _))

variable {E : Type} [Field E] [Algebra Bit E]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_program_run (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (s : RealState C net.State)
    (tree : Tree) :
    cost (callCharge WorldProgramQuery) (executePhaseR worldRoles D net ([] : Record C E)
      (treeFuel circuits settings) s.adversary fun i =>
        (passTree prims.hash K circuits settings plainShares none i (s.operators i)
          tree).run.run) ≤ 0 := by
  rw [cost_executePhaseR]
  exact (cost_callCharge_le_iff _ _ 0).2
    ((noCall_iff _ _).1 (Collision.noProgram_executePhase D net _ _ _))

end Program

/-! ## Calls of the class of the seed generation -/

section Class

/-- A call of the class of the seed generation, on the counted copy or on the free copy. -/
def ClassCall : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => InClass prims .seedGen t
  | .inl (.inr _) => False
  | .inr t => InClass prims .seedGen t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_class_free {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (InClass prims .seedGen) oa) :
    cost (callCharge (ClassCall prims)) (free oa) ≤ 0 := by
  refine (cost_callCharge_le_iff _ _ 0).2 (FirstCounts.isQueryBoundP_add (fun t ht => ?_) (free oa)
    0 0 (Draws.free_honestP _ oa ((noCall_iff _ _).1 h))
    ((noCall_iff _ _).1 (FirstCounts.ownAdds_free prims .seedGen oa)))
  rcases t with (t | t) | t
  · exact Or.inr ht
  · exact ht.elim
  · exact Or.inl ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cost_class_adversary (t : (LocalSpec hs C).Domain) :
    cost (callCharge (ClassCall prims))
        (worldRoles.adversary (OracleComp.lift (OracleSpec.query t))) ≤
      callCharge (InClass prims .seedGen) t := by
  rw [adversary_query]
  exact (cost_query_le _).trans le_rfl

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings)

open DigestBudgets in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree at one operator make no call of the class of the seed generation. It
is `newTree_bound` for the class `seedGen`. -/
theorem newTree_seedGen (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    ClassBound prims .seedGen (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _) 0 := by
  have hrun := ceremonyOutput_bound prims settings (GameCount.signLanes prims) (c := .seedGen)
    (by decide) (fun x => noCall_of_onlySign prims (by decide)
      (GameCount.onlySign_signLanes prims x)) keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys) _
    (fun jobs => ceremonyRun_bound prims K circuits settings (by decide) (by decide) (by decide)
      (by decide) i keys jobs) held tree (0, 0)
  have hzero : digestCost C .seedGen + copyCost C .seedGen = 0 := by simp [digestCost, copyCost]
  rw [hzero, Nat.mul_zero] at hrun
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine (ClassBound.bind (m := 0) ?_ fun out => ?_).mono (Nat.add_zero _).le
  · unfold StateT.run'
    unfold ClassBound at hrun ⊢
    simp only [OptionT.run_map]
    exact (isQueryBoundP_map_iff _ _ _).2 hrun
  · rcases out with _ | output
    · exact ClassBound.failure
    · exact ClassBound.pure _

open DigestBudgets in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of a tree makes no call of the class of the seed
generation. -/
theorem treeProgram_seedGen (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    ClassBound prims .seedGen (treeProgram prims.hash K circuits settings i operator tree) 0 := by
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact ClassBound.failure
    · simp only [treeProgram, hk]
      exact newTree_seedGen prims K circuits settings _ _ _ _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact ClassBound.failure
    · simp only [treeProgram, hk]
      exact ClassBound.failure
    · simp only [treeProgram, hk, ht]
      exact ClassBound.failure
    · simp only [treeProgram, hk, ht]
      exact newTree_seedGen prims K circuits settings _ _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A real run of a tree makes at most `treeFuel * step` calls of the class of the seed
generation, all of them by the adversary. -/
theorem cost_class_run (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims .seedGen) step)
    (s : RealState C net.State) (tree : Tree) :
    cost (callCharge (ClassCall prims)) (executePhaseR worldRoles D net ([] : Record C E)
      (treeFuel circuits settings) s.adversary fun i =>
        (passTree prims.hash K circuits settings plainShares none i (s.operators i)
          tree).run.run) ≤
      (treeFuel circuits settings * step : ℕ) := by
  rw [cost_executePhaseR, ← treeProgram_eq_drop prims K circuits settings s.operators tree,
    cost_callCharge_le_iff]
  have own := FirstCounts.ownAdds_executePhase prims .seedGen D net step hround
    (treeFuel circuits settings) s.adversary
    fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree
  have honest := DigestBudgets.executePhase_bound prims .seedGen D net
    (treeFuel circuits settings) s.adversary
    (fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree) (fun _ => 0)
    fun j _ => treeProgram_seedGen prims K circuits settings j _ tree
  simp only [Finset.sum_const_zero] at honest
  refine FirstCounts.isQueryBoundP_add (fun t ht => ?_) _ _ _ own honest
  rcases t with (t | t) | t
  · exact Or.inl ht
  · exact ht.elim
  · exact Or.inr ht

end Class

end ThresholdLeanXmssSecurity.DkgSecurityProof
