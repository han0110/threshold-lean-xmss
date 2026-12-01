module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Represent
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Cost
public import ThresholdLeanXmssDkg.Proofs.Correctness.Counts

/-!
# The cost of the program of the shared rest

`GameCostT` carries `RedCost` of `Cost.lean` through the state of the signing game.
`cost_sharedProgram_le` bounds the cost of `sharedProgram` for each charge `cW` of the calls of the
world. Each of the at most `runLimit` real runs of a tree costs `R tree`, and `forge` costs `F`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## A cost calculus through the state of the signing game -/

section Calculus

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} (c : ι → ℕ∞) {X : Type} {C : Committee}

/-- `RedCost` from every state of the signing game. -/
def GameCostT {σ α : Type}
    (m : StateT (TsigState C) (StateT (RealState C σ) (StateT X (OracleComp spec))) α)
    (k : α → RealState C σ → ℕ∞) (Φ : RealState C σ → ℕ∞) : Prop :=
  ∀ st, RedCost c (m.run st) (fun p s => k p.1 s) Φ

variable {c} {σ α β : Type}

theorem redCost_set (t : RealState C σ) (k : PUnit → RealState C σ → ℕ∞) :
    RedCost c (MonadStateOf.set t : StateT (RealState C σ) (StateT X (OracleComp spec)) PUnit) k
      fun _ => k () t :=
  fun _ => StCost.pure (PUnit.unit, t) _

theorem redCost_map_get (f : RealState C σ → α) (k : α → RealState C σ → ℕ∞) :
    RedCost c (f <$> (get : StateT (RealState C σ) (StateT X (OracleComp spec)) _)) k
      (fun s => k (f s) s) := by
  rw [map_eq_bind_pure_comp]
  exact RedCost.get_bind fun _ => StCost.pure _ _

namespace GameCostT

theorem mono {m : StateT (TsigState C) (StateT (RealState C σ) (StateT X (OracleComp spec))) α}
    {k k' : α → RealState C σ → ℕ∞} {Φ Φ' : RealState C σ → ℕ∞} (h : GameCostT c m k Φ)
    (hk : ∀ a s, k' a s ≤ k a s) (hΦ : ∀ s, Φ s ≤ Φ' s) : GameCostT c m k' Φ' := fun st =>
  (h st).mono (fun p s => hk p.1 s) hΦ

theorem pure (a : α) (k : α → RealState C σ → ℕ∞) :
    GameCostT c (Pure.pure a : StateT (TsigState C) (StateT (RealState C σ)
      (StateT X (OracleComp spec))) α) k (k a) := fun _ => RedCost.pure _ _

theorem bind {m : StateT (TsigState C) (StateT (RealState C σ) (StateT X (OracleComp spec))) α}
    {f : α → StateT (TsigState C) (StateT (RealState C σ) (StateT X (OracleComp spec))) β}
    {K : α → RealState C σ → ℕ∞} {k : β → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞}
    (h : GameCostT c m K Φ) (hf : ∀ a, GameCostT c (f a) k (K a)) :
    GameCostT c (m >>= f) k Φ := fun st => by
  rw [StateT.run_bind]
  exact RedCost.bind (h st) fun p => hf p.1 p.2

theorem frame {m : StateT (TsigState C) (StateT (RealState C σ) (StateT X (OracleComp spec))) α}
    {k : α → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞} (h : GameCostT c m k Φ) (r : ℕ∞) :
    GameCostT c m (fun a s => k a s + r) (fun s => Φ s + r) := fun st => (h st).frame r

theorem lift {m : StateT (RealState C σ) (StateT X (OracleComp spec)) α}
    {k : α → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞} (h : RedCost c m k Φ) :
    GameCostT c (StateT.lift m : StateT (TsigState C) (StateT (RealState C σ)
      (StateT X (OracleComp spec))) α) k Φ := fun _ =>
  RedCost.bind h fun _ => RedCost.pure _ _

theorem get_bind {f : RealState C σ → StateT (TsigState C) (StateT (RealState C σ)
      (StateT X (OracleComp spec))) α}
    {k : α → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞}
    (h : ∀ s st, StCost c (((f s).run st).run s) (fun p => k p.1.1 p.2) (Φ s)) :
    GameCostT c (StateT.lift get >>= f) k Φ := fun st s => by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, StateT.run_get]
  exact h s st

/-- A program through a stateful handler costs at most the charges `d` of its calls plus the
potential `Φ`, when each step costs at most its charge and the drop of `Φ`. -/
theorem simulateQ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (impl : QueryImpl spec' (StateT (TsigState C) (StateT (RealState C σ)
      (StateT X (OracleComp spec)))))
    (d : ι' → ℕ∞) (Φ : RealState C σ → ℕ∞)
    (hstep : ∀ t, GameCostT c (impl t) (fun _ s => Φ s) (fun s => d t + Φ s))
    (oa : OracleComp spec' α) :
    GameCostT c (simulateQ impl oa) (fun _ s => Φ s) (fun s => cost d oa + Φ s) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa [cost] using GameCostT.pure (c := c) a fun _ s => Φ s
  | query_bind t f ih =>
    rw [simulateQ_query_bind, cost, costWith_query_bind]
    refine bind (K := fun u s => cost d (f u) + Φ s) ?_ ih
    refine ((hstep t).frame (⨆ u, cost d (f u))).mono (fun u s => ?_) (fun s => ?_)
    · rw [add_comm (cost d (f u))]
      exact add_le_add le_rfl (le_iSup (fun u => cost d (f u)) u)
    · rw [add_assoc, add_comm (Φ s), ← add_assoc]
      rfl

end GameCostT

end Calculus

/-! ## Programs with reads -/

section Peek

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-- The charge of a call of the world with reads. A read costs nothing. -/
def peekCharge (cW : (WorldSpec (RoSpec hs C)).Domain → ℕ∞) : (PeekSpec hs C).Domain → ℕ∞
  | .inl t => cW t
  | .inr _ => 0

variable (cW : (WorldSpec (RoSpec hs C)).Domain → ℕ∞)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world as a computation with reads costs its calls of the world. -/
theorem stCost_simulateQ_peek {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β)
    (k : β → ℕ∞) : StCost (peekCharge cW) (simulateQ peekHandler oa) k (costWith cW oa k) := by
  induction oa using OracleComp.inductionOn with
  | pure b => intro v; simp
  | query_bind t f ih =>
    intro v
    rw [simulateQ_query_bind, StateT.run_bind, costWith_query_bind]
    simp only [peekHandler, liftM, monadLift_self, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_mk, bind_assoc, pure_bind]
    change costWith (peekCharge cW) (liftM ((PeekSpec hs C).query (.inl t)) >>= fun r =>
      liftM ((PeekSpec hs C).query (.inr ())) >>= fun w =>
        (simulateQ peekHandler (f r)).run w) _ ≤ _
    simp only [costWith_query_bind, peekCharge, zero_add]
    gcongr with r
    exact iSup_le fun w => ih r w

variable {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world in the game costs its calls of the world. -/
theorem gameCost_inWorld {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) {B : ℕ∞}
    (h : cost cW oa ≤ B) (Ψ : RealState C σ → ℕ∞) :
    RedCost (peekCharge cW) (inWorld peekHandler oa :
      SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β)
      (fun _ s => Ψ s) (fun s => B + Ψ s) :=
  RedCost.lift fun s => (stCost_simulateQ_peek cW oa fun _ => Ψ s).mono (fun _ => le_rfl)
    ((costWith_le_cost_add _ _).trans (add_le_add h (iSup_le fun _ => le_rfl)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A read of the stream state costs nothing. -/
theorem gameCost_read_bind {β : Type}
    {f : StreamState hs C → SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β}
    {k : β → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞}
    (h : ∀ u, RedCost (peekCharge cW) (f u) k Φ) :
    RedCost (peekCharge cW) (StateT.lift (id <$> get) >>= f) k Φ := fun s v => by
  have e := h v s v
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_get, map_pure,
    pure_bind, id, StateT.run_pure]
  exact e

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step of the signing oracles of the dealer on the free copy costs its calls of the world. -/
theorem gameCostT_signLift {β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β)
    (hx : ∀ st, cost cW (free (x.run st)) ≤ 0) (Ψ : RealState C σ → ℕ∞) :
    GameCostT (peekCharge cW) (sharedSignLift (σ := σ) peekHandler x) (fun _ s => Ψ s)
      (fun s => 0 + Ψ s) := fun st =>
  gameCost_inWorld cW _ (hx st) Ψ

end Peek

/-! ## The cost of the shared rest -/

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (cW : (WorldSpec (RoSpec hs C)).Domain → ℕ∞) (R : Tree → ℕ) (D : C.Coalition)

/-- The potential of the runs that remain, with the cost `R tree` for each run of `tree`. -/
def runsLeft {σ : Type} (s : RealState C σ) : ℕ∞ := (FirstCounts.remaining runLimit R s.runs : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isVote_bind_treeVote {tree : Tree} {output : Option TreeOutput}
    {hashed : OracleComp (LocalSpec hs C) Seed}
    (h : output.bind (treeVote prims.hash tree) = some hashed) :
    FirstCounts.IsVote prims hashed := by
  cases output with
  | none => cases h
  | some output => exact FirstCounts.isVote_treeVote prims tree output hashed h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isVote_map_voteSeed {keys : Option (Tsig.Keys C)}
    {hashed : OracleComp (LocalSpec hs C) Seed}
    (h : keys.map (fun k : Tsig.Keys C => prims.hash.voteSeed k.publicParam) = some hashed) :
    FirstCounts.IsVote prims hashed := by
  cases keys with
  | none => cases h
  | some keys =>
    cases h
    exact FirstCounts.isVote_voteSeed prims _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One real run of `tree` from a state with fewer than `runLimit` runs of `tree` costs its part of
the potential. -/
theorem stCost_sharedRun (net : NetAdversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D net state vote) ≤ V)
    (hrun : ∀ (s : RealState C net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) (s : RealState C net.State)
    (hlt : s.runs tree < runLimit) :
    StCost (peekCharge cW) ((sharedRun prims K circuits settings peekHandler id Mode.real D net
      publicParam seeds dealt emu tree).run s) (fun p => runsLeft runLimit R p.2)
      (runsLeft runLimit R s) := by
  unfold sharedRun
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hnot : ¬ s.runs tree < Mode.real.emulated tree := by simp [Mode.real]
  rw [ite_eq_right hnot]
  unfold sharedRunWith
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hpot : (R tree : ℕ∞) + ((FirstCounts.remaining runLimit R
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞) = runsLeft runLimit R s := by
    rw [runsLeft, ← FirstCounts.remaining_update runLimit R s.runs tree hlt, Nat.cast_add,
      add_comm]
  refine (?_ : RedCost (peekCharge cW) _ (fun _ s => runsLeft runLimit R s)
    fun _ => runsLeft runLimit R s) s
  refine gameCost_read_bind cW fun before => ?_
  refine RedCost.bind (K := fun _ _ =>
    V + ((FirstCounts.remaining runLimit R (Function.update s.runs tree (s.runs tree + 1)) : ℕ) :
      ℕ∞))
    ((gameCost_inWorld cW _ le_rfl _).mono (fun _ _ => le_rfl) fun _ => by
      rw [← add_assoc, ← hpot]
      exact add_le_add (hrun s tree) le_rfl) fun r => ?_
  refine gameCost_read_bind cW fun after => ?_
  refine RedCost.bind (K := fun _ _ =>
    ((FirstCounts.remaining runLimit R (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞))
    ((gameCost_inWorld cW _ (hvote _ _ fun _ _ => isVote_bind_treeVote prims) _).mono
      (fun _ _ => le_rfl) fun _ => le_rfl) fun v => ?_
  exact (redCost_set _ _).mono (fun _ _ => le_rfl) fun _ => le_rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The runs of `tree` cost the drop of the potential. -/
theorem gameCost_sharedRuns (net : NetAdversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D net state vote) ≤ V)
    (hrun : ∀ (s : RealState C net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, RedCost (peekCharge cW)
      (sharedRuns prims K circuits settings runLimit peekHandler id Mode.real D net publicParam
        seeds dealt emu tree count)
      (fun _ s => runsLeft runLimit R s) (runsLeft runLimit R)
  | 0 => RedCost.pure _ _
  | count + 1 => by
    have rest := gameCost_sharedRuns net V hvote hrun publicParam seeds dealt emu tree count
    unfold sharedRuns
    refine RedCost.get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h, StateT.run_bind]
      exact StCost.bind (stCost_sharedRun prims K circuits settings runLimit cW R D net V hvote hrun
        publicParam seeds dealt emu tree s (FirstCounts.mayRun_lt runLimit h)) fun p => rest p.2
    · rw [ite_eq_right h]
      exact StCost.pure _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem gameCostT_dealerOracles (net : NetAdversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D net state vote) ≤ V)
    (hrun : ∀ (s : RealState C net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (d : Dealt C (OracleComp (LocalSpec hs C)))
    (htsig : ∀ q st, cost cW (free ((tsigOracles prims.hash.toHash d q).run st)) ≤ 0)
    (q : Tsig.Request C) :
    GameCostT (peekCharge cW)
      (sharedDealerOracles prims K circuits settings runLimit peekHandler id Mode.real D net
        publicParam seeds dealt emu d q)
      (fun _ s => runsLeft runLimit R s) (fun s => 0 + runsLeft runLimit R s) := by
  unfold sharedDealerOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact (GameCostT.pure _ _).mono (fun _ _ => le_rfl) fun _ => le_of_eq (zero_add _).symm
  · dsimp only
    refine GameCostT.bind (K := fun _ s => runsLeft runLimit R s)
      ((gameCostT_signLift cW _ (htsig (.tree b)) _).mono (fun _ _ => le_rfl)
        fun _ => le_rfl) fun answer => ?_
    have tail : GameCostT (peekCharge cW) (StateT.lift get >>= fun s : RealState C net.State =>
        match heldBottom D s.operators b, answer with
        | some tree, some (_, ρ) => pure (some (tree, ρ))
        | _, _ => pure none : StateT (TsigState C)
          (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) net.State) _)
        (fun _ s => runsLeft runLimit R s) (fun s => runsLeft runLimit R s) := by
      refine GameCostT.get_bind fun s st => ?_
      split <;> exact StCost.pure _ _
    by_cases hc : Mode.real.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      exact GameCostT.bind (GameCostT.lift (gameCost_sharedRuns prims K circuits settings runLimit
        cW R D net V hvote hrun publicParam seeds dealt emu _ 1)) fun _ => tail
    · simp only [hc, ↓reduceIte]
      exact tail
  all_goals
    dsimp only
    refine GameCostT.bind (K := fun _ s => runsLeft runLimit R s)
      ((GameCostT.lift (RedCost.modify _ _)).mono (fun _ _ => le_rfl)
        fun _ => le_of_eq (zero_add _).symm) fun _ => ?_
    refine GameCostT.get_bind fun s st => ?_
    split
    · exact (gameCostT_signLift cW _ (htsig _) _ st s).mono (fun _ => le_rfl)
        (le_of_eq (zero_add _))
    · exact StCost.pure _ _

/-- The charge of a call of `forge` in the shared rest. A call of the local oracles costs `fc`, and
a call of the signing oracles or of the state costs nothing, because the runs pay from the
potential. -/
def restForgeCharge {σ : Type} (fc : (LocalSpec hs C).Domain → ℕ∞) :
    (LocalSpec hs C + (Tsig.OperatorSpec C + StateSpec σ)).Domain → ℕ∞
  | .inl t => fc t
  | .inr _ => 0

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem gameCost_dealerSigning (A : Adversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : A.net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D A.net state vote) ≤ V)
    (hrun : ∀ (s : RealState C A.net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D A.net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (fc : (LocalSpec hs C).Domain → ℕ∞)
    (hforger : ∀ t, cost cW (worldRoles.adversary
      (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))) ≤ fc t)
    (F : ℕ∞) (hforge : ∀ out, cost (restForgeCharge fc) (A.forge out) ≤ F)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C))
    (hdealer : cost cW (free (Tsig.topTree prims.hash.toHash publicParam seeds)) ≤ 0)
    (htsig : ∀ top q st, cost cW (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0)
    (hwins : ∀ top st forgery, cost cW (free (forgeryWins prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery)) ≤ 0) :
    RedCost (peekCharge cW)
      (sharedSigning prims K circuits settings runLimit peekHandler id false Mode.real D A
        publicParam seeds dealt emu)
      (fun _ _ => 0) (fun s => F + runsLeft runLimit R s) := by
  unfold sharedSigning
  refine RedCost.get_bind fun s => ?_
  cases topHolder D s with
  | none => exact (StCost.pure _ _).mono (fun _ => le_rfl) zero_le
  | some out =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sharedDealer sharedLift
    simp only [bind_assoc, pure_bind]
    refine (?_ : RedCost (peekCharge cW) _ (fun _ _ => 0) fun s => F + runsLeft runLimit R s) s
    refine RedCost.bind (K := fun _ s => F + runsLeft runLimit R s)
      ((gameCost_inWorld cW _ hdealer _).mono (fun _ _ => le_rfl)
        fun _ => le_of_eq (zero_add _)) fun top => ?_
    refine RedCost.bind (K := fun _ s => runsLeft runLimit R s)
      (((GameCostT.simulateQ (c := peekCharge cW) _ (restForgeCharge fc) (runsLeft runLimit R)
        (fun t => ?_) _) _).mono (fun _ _ => le_rfl)
          fun s => add_le_add (hforge _) le_rfl) fun p => ?_
    · rcases t with t | q | q
      · exact GameCostT.lift (gameCost_inWorld cW _ (hforger t) _)
      · exact gameCostT_dealerOracles prims K circuits settings runLimit cW R D A.net V hvote hrun
          publicParam seeds dealt emu _ (htsig top) q
      · rcases q with _ | state
        · exact (GameCostT.lift (redCost_map_get _ _)).mono (fun _ _ => le_rfl)
            fun _ => le_add_self
        · exact (GameCostT.lift (RedCost.modify _ _)).mono (fun _ _ => le_rfl)
            fun _ => le_add_self
    · rcases p with ⟨forgery, st⟩
      exact (gameCost_inWorld cW _ (hwins top st forgery) fun _ => 0).mono
        (fun _ _ => le_rfl) fun _ => by simp

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The cost of the shared rest with reads. -/
theorem stCost_sharedRestOf (A : Adversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : A.net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D A.net state vote) ≤ V)
    (hrun : ∀ (s : RealState C A.net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D A.net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (fc : (LocalSpec hs C).Domain → ℕ∞)
    (hforger : ∀ t, cost cW (worldRoles.adversary
      (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))) ≤ fc t)
    (F : ℕ∞) (hforge : ∀ out, cost (restForgeCharge fc) (A.forge out) ≤ F)
    (hdealer : ∀ publicParam seeds,
      cost cW (free (Tsig.topTree prims.hash.toHash publicParam seeds)) ≤ 0)
    (htsig : ∀ publicParam seeds dealt top q st, cost cW (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0)
    (hwins : ∀ publicParam seeds dealt top st forgery, cost cW (free (forgeryWins
      prims.hash.toHash (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery)) ≤ 0)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) :
    StCost (peekCharge cW) (sharedRestOf prims K circuits settings runLimit peekHandler id false D A
      state keys) (fun _ => 0) (V + (F + runsLeft runLimit R (startState D state keys))) := by
  unfold sharedRestOf sharedRest
  refine StCost.bind (K := fun _ => (0 : ℕ∞)) ?_ fun p => by
    rcases p with ⟨win, s⟩
    exact StCost.pure _ _
  refine RedCost.get_bind (k := fun _ _ => (0 : ℕ∞))
    (Φ := fun s => V + (F + runsLeft runLimit R s)) (fun s => ?_) (startState D state keys)
  refine RedCost.bind (K := fun _ _ => F + runsLeft runLimit R s) (k := fun _ _ => (0 : ℕ∞))
    (gameCost_inWorld cW (voteRound worldRoles D A.net s.adversary fun i =>
      ((s.operators i).keys).map fun (k : Tsig.Keys C) => prims.hash.voteSeed k.publicParam)
      (hvote _ _ fun _ _ => isVote_map_voteSeed prims) fun _ => F + runsLeft runLimit R s)
    (fun v => ?_) s
  obtain ⟨state', ok⟩ := v
  refine RedCost.bind ((redCost_set _ (fun _ s => F + runsLeft runLimit R s)).mono
    (fun _ _ => le_rfl) fun _ => le_rfl) fun _ => ?_
  exact RedCost.bind (K := fun _ s => F + runsLeft runLimit R s)
    ((gameCost_sharedRuns prims K circuits settings runLimit cW R D A.net V hvote hrun
      (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
      (committed ok fun _ => none) .top runLimit).frame F |>.mono
        (fun _ s => le_of_eq (add_comm _ _)) fun s => le_of_eq (add_comm _ _))
    fun _ => gameCost_dealerSigning prims K circuits settings runLimit cW R D A V hvote hrun fc
      hforger F hforge (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
      (committed ok fun _ => none) (hdealer _ _) (htsig _ _ _) (hwins _ _ _)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The cost of the program of the shared rest. The vote of the seed generation costs at most `V`,
the runs with their votes cost `R tree` each, at most `runLimit` runs of each tree, and `forge`
costs at most `F`. The dealer and the win test cost nothing. -/
theorem cost_sharedProgram_le (A : Adversary (RoSpec hs C) C E)
    (V : ℕ∞) (hvote : ∀ (state : A.net.State)
      (vote : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
      (∀ j hashed, vote j = some hashed → FirstCounts.IsVote prims hashed) →
        cost cW (voteRound worldRoles D A.net state vote) ≤ V)
    (hrun : ∀ (s : RealState C A.net.State) (tree : Tree),
      cost cW (executePhaseR worldRoles D A.net ([] : Record C E) (treeFuel circuits settings)
        s.adversary fun i => (passTree prims.hash K circuits settings plainShares none i
          (s.operators i) tree).run.run) + V ≤ R tree)
    (fc : (LocalSpec hs C).Domain → ℕ∞)
    (hforger : ∀ t, cost cW (worldRoles.adversary
      (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))) ≤ fc t)
    (F : ℕ∞) (hforge : ∀ out, cost (restForgeCharge fc) (A.forge out) ≤ F)
    (hdealer : ∀ publicParam seeds,
      cost cW (free (Tsig.topTree prims.hash.toHash publicParam seeds)) ≤ 0)
    (htsig : ∀ publicParam seeds dealt top q st, cost cW (free ((tsigOracles prims.hash.toHash
      (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0)
    (hwins : ∀ publicParam seeds dealt top st forgery, cost cW (free (forgeryWins
      prims.hash.toHash (dealtWith prims.hash.toHash publicParam seeds dealt top) st forgery)) ≤ 0)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) :
    cost (peekCharge cW) (sharedProgram prims K circuits settings runLimit D A state keys) ≤
      V + (F + (FirstCounts.remaining runLimit R (fun _ => 0) : ℕ)) := by
  have h := stCost_sharedRestOf prims K circuits settings runLimit cW R D A V hvote hrun fc hforger
    F hforge hdealer htsig hwins state keys
  unfold sharedProgram programOf
  change costWith (peekCharge cW) (liftM ((PeekSpec hs C).query (.inr ())) >>= fun w =>
    (sharedRestOf prims K circuits settings runLimit peekHandler id false D A state keys).run' w)
      (fun _ => 0) ≤ _
  rw [costWith_query_bind]
  simp only [peekCharge, zero_add]
  refine iSup_le fun w => ?_
  rw [StateT.run'_eq]
  exact (le_of_eq (PFunctor.FreeM.costWith_map' _ _ _)).trans (h w)

end Walk

end ThresholdLeanXmssSecurity.DkgSecurityProof
