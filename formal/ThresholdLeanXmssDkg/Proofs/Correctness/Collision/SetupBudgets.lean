module

public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets

/-!
# The honest budgets of the echo hashes and of the derived keys of the PRSS setups

The network bound of `HonestBudgets.lean` holds for each predicate `p` on the local calls.
`treeHonestP` bounds the honest calls of `p` in one run of a tree by `n` times the calls of one
operator, when the calls of `p` are in the class `prssSetup`.
The PRSS setup of one operator makes at most `n` echo hashes and at most `termCount C + n`
derivations.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace SetupBudgets

open DigestBudgets (ClassBound StateBound)

attribute [local instance] Classical.propDecidable

/-! ## The PRSS setup of one operator -/

section Setup

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {p : (LocalSpec hs C).Domain → Prop} (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup hash of `real` in the world with `PRG` makes at most `n` calls of `q`, when its cell is
a call of `q` only if `0 < n`. -/
theorem setup_queryBound (r : (LocalSpec hs C).Domain → Prop) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + hs) Seed) (h : setupCall prims.real q = some oa) (n : ℕ)
    (hn : r (.inr (.inl (prims.setupCell q))) → 0 < n) :
    IsQueryBoundP (liftStreams (C := C) oa) r n := by
  rw [prims.setup_eq q oa h]
  simp only [liftStreams, simulateQ_map, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 hn

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The PRSS setup of one operator makes the calls of `p` of its derivation and of its `n` echo
hashes, when its commitments make none. -/
theorem commitRevealEcho_pbound (hp : ∀ t, p t → InClass prims .prssSetup t) (i : C.Party)
    (own : Parts C) (a b : ℕ)
    (hcommit : ∀ j k l, ¬ p (.inr (.inl (prims.setupCell (.commit .prss j k l)))))
    (hderive : ∀ view, IsQueryBoundP (deriveKeys prims.hash .prss i view) p a)
    (hshared : ∀ l, IsQueryBoundP (prims.hash.sharedKeys .prss l) p b) :
    PBound p (commitRevealEcho prims.hash .prss i own : PartyM (RoSpec hs C) C E RealSpec _)
        (a + C.parties.length * b) := by
  have hc : ∀ j k l, IsQueryBoundP (prims.hash.commit .prss j k l) p 0 :=
    fun j k l => setup_queryBound prims p (.commit .prss j k l) _ rfl 0
      fun h => absurd h (hcommit j k l)
  have hzero : ∀ (l : List C.Party) (f : C.Party → C.Party × C.Party × List Seed),
      IsQueryBoundP (l.mapM fun j => prims.hash.commit .prss (f j).1 (f j).2.1 (f j).2.2) p 0 :=
    fun l f => by
      simpa using queryBound_mapM _ _ 0 l fun j _ => hc (f j).1 (f j).2.1 (f j).2.2
  have hex : ∀ outbox : Mail C E, PBound p (exchange outbox : PartyM
      (RoSpec hs C) C E RealSpec _) 0 :=
    fun outbox => PBound.of_class prims hp (DigestBudgets.ClassBound.exchange outbox)
  have hreq : ∀ q : Prop, PBound p (require q : PartyM (RoSpec hs C) C E RealSpec Unit) 0 :=
    fun q => PBound.of_class prims hp (DigestBudgets.ClassBound.require q)
  unfold commitRevealEcho
  refine (PBound.bind (n := 0) (PBound.localStep (hzero _ fun j => (i, j, _))) fun _ =>
    PBound.bind (n := 0) (hex _) fun _ => PBound.bind (n := 0) (hex _) fun _ =>
    PBound.bind (n := 0) (PBound.localStep (hzero _ fun j => (j, i, _))) fun _ =>
    PBound.bind (n := 0) (hreq _) fun _ => PBound.bind (PBound.localStep (hderive _)) fun _ =>
    PBound.bind (PBound.localStep (queryBound_mapM _ _ b C.parties fun j _ => hshared _)) fun _ =>
    PBound.bind (n := 0) (hex _) fun _ => PBound.bind (n := 0)
        (hreq _) fun _ => PBound.pure _).mono (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The PRSS setup of one operator, with its sampled parts. -/
theorem prssSetup_pbound (hp : ∀ t, p t → InClass prims .prssSetup t) (i : C.Party) (a b : ℕ)
    (hcommit : ∀ j k l, ¬ p (.inr (.inl (prims.setupCell (.commit .prss j k l)))))
    (hderive : ∀ view, IsQueryBoundP (deriveKeys prims.hash .prss i view) p a)
    (hshared : ∀ l, IsQueryBoundP (prims.hash.sharedKeys .prss l) p b) :
    PBound p (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _)
      (a + C.parties.length * b) := by
  unfold prssSetup prssSetupWith
  refine (PBound.bind (n := 0) (PBound.localStep ((DigestBudgets.liftComp_prob_bound prims
      .prssSetup _).of_imp hp))
    fun own => PBound.bind (m := 0) (commitRevealEcho_pbound prims hp i own a b hcommit hderive
      hshared) fun _ => PBound.pure _).mono (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A derivation of the PRSS setup makes at most `termCount C + n` calls. -/
theorem deriveKeys_count (q : (LocalSpec hs C).Domain → Prop) (i : C.Party)
    (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys prims.hash .prss i view) q (C.terms.length + C.parties.length) := by
  have h1 : ∀ kind l, IsQueryBoundP (prims.hash.derive .prss kind l) q 1 := fun kind l =>
    setup_queryBound prims q (.derive .prss kind l) _ rfl 1 fun _ => Nat.one_pos
  unfold deriveKeys
  refine (isQueryBoundP_bind (n := 0) ?_ fun _ _ => isQueryBoundP_bind
      (queryBound_mapM q _ 1 _ fun T _ => ?_)
    fun _ _ => isQueryBoundP_bind (queryBound_mapM q _ 1 _ fun j _ => ?_)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  · exact isQueryBoundP_pure _ _ _
  · split_ifs
    · exact h1 _ _
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · split
    · exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · exact h1 _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A derivation of the PRSS setup makes no call of `p` when no derived key is a call of `p`. -/
theorem deriveKeys_zero (i : C.Party) (view : C.Party → Parts C)
    (hq : ∀ kind l, ¬ p (.inr (.inl (prims.setupCell (.derive .prss kind l))))) :
    IsQueryBoundP (deriveKeys prims.hash .prss i view) p 0 := by
  have h0 : ∀ kind l, IsQueryBoundP (prims.hash.derive .prss kind l) p 0 := fun kind l =>
    setup_queryBound prims p (.derive .prss kind l) _ rfl 0 fun h => absurd h (hq kind l)
  unfold deriveKeys
  refine (isQueryBoundP_bind (n := 0) ?_ fun _ _ => isQueryBoundP_bind
      (queryBound_mapM p _ 0 _ fun T _ => ?_)
    fun _ _ => isQueryBoundP_bind (queryBound_mapM p _ 0 _ fun j _ => ?_)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  · exact isQueryBoundP_pure _ _ _
  · split_ifs
    · exact h0 _ _
    · exact isQueryBoundP_pure _ _ _
  · split
    · exact isQueryBoundP_pure _ _ _
    · exact h0 _ _

end Setup

/-! ## The runs of a tree -/

section Tree

open DigestBudgets

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) {p : (LocalSpec hs C).Domain → Prop} (prims : Primitives hs C)

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState.zero_bind {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {m : ℕ} (h : PState p prog 0)
    (hf : ∀ a, PState p (f a) m) : PState p (prog >>= f) m :=
  (PState.bind h hf).mono (Nat.zero_add m).le

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState.bind_le {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n m k : ℕ} (h : PState p prog n)
        (hf : ∀ a, PState p (f a) m)
    (hk : n + m ≤ k) : PState p (prog >>= f) k :=
  (PState.bind h hf).mono hk

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony makes the calls of `p` of its PRSS setup and none in its batches. -/
theorem ceremonyRun_pbound (hp : ∀ t, p t → InClass prims .prssSetup t) (R : ℕ)
    (hsetup : ∀ i, PBound p (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _) R)
    (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    PState p (ceremonyRun prims.hash K circuits settings (fun ctx _ _ =>
        realRunBuildingBlocks prims.hash K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _) R := by
  have e : (ceremonyRun prims.hash K circuits settings (fun ctx _ _ =>
        realRunBuildingBlocks prims.hash K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _) =
      ceremonyRun (signHash prims) K circuits settings (fun ctx _ _ =>
        realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs := by
    simp only [ceremonyRun_withLanes, realRunBuildingBlocks_withLanes]
  rw [e]
  unfold ceremonyRun
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine PState.bind_le (PState.lift (hsetup i)) (fun prss => PState.of_class prims hp ?_)
      (Nat.add_zero R).le
  unfold batched
  dsimp only
  refine StateBound.bind_zero' prims ((StateBound.mapM _ (digestCost C .prssSetup +
      copyCost C .prssSetup) (fun batch => ?_) _).mono (by simp [digestCost, copyCost]))
    fun _ => StateBound.pure _
  refine StateBound.zero_bind prims StateBound.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine StateBound.zero_bind prims (StateBound.lift_zero prims ((ClassBound.mapM _ 0
    (fun job => inputShares_bound prims _ (by decide) job) _).mono (by simp))) fun inputs => ?_
  refine StateBound.bind_zero' prims (StateBound.lift (runJobs_bound prims K _ (by decide)
      (by decide) _ _ _ _)) fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact StateBound.bind_zero prims (StateBound.set _) fun _ => StateBound.pure _

variable (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A ceremony step with no call in class `prssSetup`. -/
theorem quiet_pstate (hp : ∀ t, p t → InClass prims .prssSetup t) {α : Type}
    (x : Quiet (E := E) prims .prssSetup α) : PState p (quietVal prims x) 0 :=
  PState.of_class prims hp x.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The ceremonies of a tree make the calls of `p` of `treeSetups tree` runs, when each hash call is
a ceremony step with no call in class `prssSetup`. -/
theorem ceremonyOutput_pbound_of (hp : ∀ t, p t → InClass prims .prssSetup t)
    (H : Tsig.Hash C (Quiet (E := E) prims .prssSetup)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit)))) (R : ℕ)
    (hrun : ∀ jobs, PState p (run jobs) R) (held : HeldTop) (tree : Tree) :
    PState p (ceremonyOutput (Reduction.MapMonad.mapHash (quietVal prims) H) publicParam run held tree)
      (treeSetups tree * R) := by
  have hmap : ∀ {β : Type} (b : β),
      quietVal prims (pure b : Quiet (E := E) prims .prssSetup β) = pure b := fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : Quiet (E := E) prims .prssSetup β)
      (g : β → Quiet (E := E) prims .prssSetup γ),
      quietVal prims (x >>= g) = quietVal prims x >>= fun b => quietVal prims (g b) :=
    fun _ _ => rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine PState.bind_le (hrun topJobs) (m := 0) (fun out => ?_) (by simp [treeSetups])
    rcases out with _ | outputs
    · exact PState.pure _
    dsimp only
    rw [← topOutputOf_map_monad (m := Quiet (E := E) prims .prssSetup) (quietVal prims) hmap
      hbind, map_eq_bind_pure_comp]
    exact PState.zero_bind (quiet_pstate prims hp _) fun _ => PState.pure _
  | bottom b =>
    unfold ceremonyOutput
    refine PState.bind_le (hrun (bottomJobs b)) (m := R) (fun out => ?_)
        (by simp [treeSetups]; omega)
    rcases out with _ | outputs
    · exact (PState.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := Quiet (E := E) prims .prssSetup)
      (quietVal prims) hmap hbind]
    refine PState.zero_bind ?_ ?_
    · exact quiet_pstate prims hp _
    intro root
    refine PState.zero_bind ?_ ?_
    · exact quiet_pstate prims hp (H.lanes _)
    intro base
    rw [show (Reduction.MapMonad.mapHash (quietVal prims) H).lanes =
      fun x => quietVal prims (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := Quiet (E := E) prims .prssSetup) (quietVal prims) hmap
      hbind]
    refine PState.zero_bind ?_ ?_
    · exact quiet_pstate prims hp _
    intro found
    rcases found with _ | ⟨randomizer, x⟩
    · exact (PState.pure _).mono (Nat.zero_le _)
    dsimp only
    refine PState.bind_le (hrun _) (m := 0) (fun out => ?_) (by omega)
    rcases out with _ | values
    · exact PState.pure _
    dsimp only
    rw [← heldPath_map_monad (m := Quiet (E := E) prims .prssSetup) (quietVal prims) hmap hbind]
    refine PState.zero_bind ?_ ?_
    · exact quiet_pstate prims hp _
    intro path
    rw [← layerRoot_map_monad (m := Quiet (E := E) prims .prssSetup) (quietVal prims) hmap hbind]
    refine PState.zero_bind ?_ ?_
    · exact quiet_pstate prims hp _
    intro topRoot
    split_ifs
    · exact PState.pure _
    · exact PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The ceremonies of a tree make the calls of `p` of `treeSetups tree` runs, with a lanes hash `L`
with no call in class `prssSetup`. -/
theorem ceremonyOutput_pbound (hp : ∀ t, p t → InClass prims .prssSetup t)
    (hL : ∀ x, NoCall (InClass prims .prssSetup) (L x)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit)))) (R : ℕ)
    (hrun : ∀ jobs, PState p (run jobs) R) (held : HeldTop) (tree : Tree) :
    PState p (ceremonyOutput (laneCeremonyHash (E := E) prims L) publicParam run held tree)
      (treeSetups tree * R) := by
  rw [← mapHash_quietHash prims L (show HashClass.prssSetup ≠ .signing by decide) hL]
  exact ceremonyOutput_pbound_of prims hp _ publicParam run R hrun held tree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree at one operator make the calls of `p` of `treeSetups tree` PRSS
setups. -/
theorem newTree_pbound (hp : ∀ t, p t → InClass prims .prssSetup t) (R : ℕ)
    (hsetup : ∀ i, PBound p (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _) R)
    (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PBound p (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _) (treeSetups tree * R) := by
  have hc : HashClass.prssSetup ≠ .signing := by decide
  have hrun := ceremonyOutput_pbound prims (GameCount.signLanes prims) hp
    (fun x => noCall_of_onlySign prims hc (GameCount.onlySign_signLanes prims x)) keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys) R
    (fun jobs => by
      have h := ceremonyRun_pbound K circuits settings prims hp R hsetup i keys jobs
      simpa only [ceremonyRun_withLanes, realRunBuildingBlocks_withLanes] using h) held tree
    (0, 0)
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine (PBound.bind (m := 0) ?_ fun out => ?_).mono (Nat.add_zero _).le
  · unfold StateT.run'
    unfold PBound at hrun ⊢
    simp only [OptionT.run_map]
    exact (isQueryBoundP_map_iff _ _ _).2 hrun
  · rcases out with _ | output
    · exact isQueryBoundP_pure _ _ _
    · exact PBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of a tree makes the calls of `p` of `treeSetups tree` PRSS
setups. -/
theorem treeProgram_pbound (hp : ∀ t, p t → InClass prims .prssSetup t) (R : ℕ)
    (hsetup : ∀ i, PBound p (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _) R)
    (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    PBound p (treeProgram prims.hash K circuits settings i operator tree)
        (treeSetups tree * R) := by
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact newTree_pbound K circuits settings prims hp R hsetup _ _ _ _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact newTree_pbound K circuits settings prims hp R hsetup _ _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One run of a tree on the network makes at most `n * (treeSetups tree * R)` honest calls of `p`,
when the PRSS setup of each operator makes at most `R`. -/
theorem treeHonestP (hp : ∀ t, p t → InClass prims .prssSetup t) (R : ℕ)
    (hsetup : ∀ i, PBound p (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _) R)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings) s.adversary
      fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree) (HonestP p)
        (C.n * (treeSetups tree * R)) := by
  refine (executePhase_boundP p D net _ _ _ (fun _ => treeSetups tree * R)
    fun j _ => treeProgram_pbound K circuits settings prims hp R hsetup j _ tree).mono
      (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Tree

end SetupBudgets

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
