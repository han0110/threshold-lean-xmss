module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Rename
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops

/-!
# The game with a permuted table of fresh keys

`keyParametric` proves `UsedHit.KeyParametric`. The game with the table `σ ∘ F` is the game with
the table `F` in which each honest call of `PRG` under a hidden name has the key `σ key`. The
proof follows the game from each state whose runs are at most `runLimit`, so each allowed run of
a tree takes its slots below `gameSetups`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open _root_.ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The runs of the trees grow -/

section Grow

variable (runLimit : ℕ)

variable {S : Type}

/-- The runs of `s'` are at least the runs of `s`, and they are at most `runLimit` when the runs
of `s` are. -/
def RunsGrow (s s' : RealState C S) : Prop :=
  (∀ t, s.runs t ≤ s'.runs t) ∧ ((∀ t, s.runs t ≤ runLimit) → ∀ t, s'.runs t ≤ runLimit)

/-- Each end of `x` from `s` has runs that grow from `s`. -/
def Grows {α : Type} (x : WorldM hs C S α) : Prop :=
  ∀ s, ∀ r ∈ support (x.run s), RunsGrow runLimit s r.2

theorem runsGrow_refl (s : RealState C S) : RunsGrow runLimit s s := ⟨fun _ => le_rfl, id⟩

theorem RunsGrow.trans {s s' s'' : RealState C S} (h : RunsGrow runLimit s s')
    (h' : RunsGrow runLimit s' s'') : RunsGrow runLimit s s'' :=
  ⟨fun t => (h.1 t).trans (h'.1 t), fun hs => h'.2 (h.2 hs)⟩

theorem RunsGrow.of_runs {s s' : RealState C S} (h : s'.runs = s.runs) : RunsGrow runLimit s s' :=
  ⟨fun t => by rw [h], fun hs => by rw [h]; exact hs⟩

theorem grows_pure {α : Type} (a : α) : Grows runLimit (pure a : WorldM hs C S α) := by
  intro s r hr
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact runsGrow_refl runLimit s

theorem grows_bind {α β : Type} {x : WorldM hs C S α} {f : α → WorldM hs C S β}
    (hx : Grows runLimit x) (hf : ∀ a, Grows runLimit (f a)) : Grows runLimit (x >>= f) := by
  intro s r hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  exact (hx s y hy).trans runLimit (hf y.1 y.2 r hr)

theorem grows_lift {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) :
    Grows runLimit (StateT.lift x : WorldM hs C S α) := by
  intro s r hr
  simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact runsGrow_refl runLimit s

theorem grows_get : Grows runLimit (get : WorldM hs C S (RealState C S)) := by
  intro s r hr
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact runsGrow_refl runLimit s

theorem grows_get_bind {α : Type} {f : RealState C S → WorldM hs C S α}
    (hf : ∀ s, Grows runLimit (f s)) : Grows runLimit (get >>= f) :=
  grows_bind runLimit (grows_get runLimit) hf

theorem grows_modify (g : RealState C S → RealState C S) (hg : ∀ s, (g s).runs = s.runs) :
    Grows runLimit (modify g : WorldM hs C S Unit) := by
  intro s r hr
  simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact RunsGrow.of_runs runLimit (hg s)

theorem setupsBefore_mono {runs runs' : Tree → ℕ} (h : ∀ t, runs t ≤ runs' t) :
    setupsBefore runs ≤ setupsBefore runs' := by
  unfold setupsBefore
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (h _))
    (Finset.sum_le_sum fun b _ => Nat.mul_le_mul_right _ (h _))

theorem setupsBefore_update (runs : Tree → ℕ) (tree : Tree) :
    setupsBefore (Function.update runs tree (runs tree + 1)) = setupsBefore runs + treeSetups tree := by
  unfold setupsBefore
  cases tree with
  | top =>
    simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
    ring
  | bottom b =>
    have hsum : ∑ b' : Fin (2 ^ LAYER_HEIGHT), Function.update runs (.bottom b)
        (runs (.bottom b) + 1) (.bottom b') * treeSetups (.bottom b') =
        ∑ b' : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b') * treeSetups (.bottom b') +
          treeSetups (.bottom b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      rw [Finset.sum_congr rfl fun b' hb' => by
        rw [Function.update_of_ne (by simpa using (Finset.ne_of_mem_erase hb'))]]
      simp only [Function.update_self]
      ring
    rw [hsum, Function.update_of_ne (by simp)]
    ring

end Grow

/-! ## The renaming through the game -/

section Support

theorem support_renameComp (D : C.Coalition) (σ : Equiv.Perm Seed) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) {a : α} (h : a ∈ support (renameComp D σ oa)) :
    a ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa [renameComp] using h
  | query_bind t k ih =>
    rw [renameComp_bind, mem_support_bind_iff] at h
    obtain ⟨u, -, hu⟩ := h
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u hu⟩

theorem bind_congr_support {α β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β} (h : ∀ a ∈ support oa, f a = g a) :
    oa >>= f = oa >>= g := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using h x (by simp)
  | query_bind t k ih =>
    simp only [bind_assoc]
    refine congrArg (_ >>= ·) (funext fun u => ih u fun a ha => h a ?_)
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩

end Support

section Param

variable (runLimit : ℕ) (D : C.Coalition) (σ : Equiv.Perm Seed) {S : Type}

/-- The runs of each tree are at most `runLimit`. -/
def RunsInv (s : RealState C S) : Prop := ∀ t, s.runs t ≤ runLimit

/-- `x'` from `s` is the renaming of `x` from `s`. -/
def RenAt {α : Type} (s : RealState C S) (x' x : WorldM hs C S α) : Prop :=
  x'.run s = renameComp D σ (x.run s)

/-- `x'` is the renaming of `x` from each state with runs at most `runLimit`. -/
def Ren {α : Type} (x' x : WorldM hs C S α) : Prop := ∀ s, RunsInv runLimit s → RenAt D σ s x' x

variable {runLimit D σ}

theorem renAt_bind {α β : Type} {s : RealState C S} {x x' : WorldM hs C S α}
    {f f' : α → WorldM hs C S β}
    (hx : RenAt D σ s x' x) (hsupp : ∀ p ∈ support (x.run s), RunsInv runLimit p.2)
    (hf : ∀ a, Ren runLimit D σ (f' a) (f a)) : RenAt D σ s (x' >>= f') (x >>= f) := by
  unfold RenAt at hx ⊢
  rw [StateT.run_bind, StateT.run_bind, hx, renameComp_bind]
  exact bind_congr_support _ fun p hp => hf p.1 p.2 (hsupp p (support_renameComp D σ _ hp))

theorem ren_bind' {α β : Type} {x x' : WorldM hs C S α} {f f' : α → WorldM hs C S β}
    (hx : Ren runLimit D σ x' x) (hgrow : Grows runLimit x)
    (hf : ∀ a, Ren runLimit D σ (f' a) (f a)) :
    Ren runLimit D σ (x' >>= f') (x >>= f) :=
  fun s hs => renAt_bind (hx s hs) (fun p hp => (hgrow s p hp).2 hs) hf

theorem ren_self {α : Type} (x : WorldM hs C S α) (hx : ∀ s, renameComp D σ (x.run s) = x.run s) :
    Ren runLimit D σ x x :=
  fun s _ => (hx s).symm

theorem ren_pure' {α : Type} (a : α) : Ren runLimit D σ (pure a : WorldM hs C S α) (pure a) :=
  ren_self _ fun _ => renameComp_pure D σ _

theorem ren_liftW {α : Type} {y y' : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : y' = renameComp D σ y) :
    Ren runLimit D σ (StateT.lift y' : WorldM hs C S α) (StateT.lift y) := fun _ _ => by
  unfold RenAt
  rw [StateT.run_lift, StateT.run_lift, renameComp_bind, h]
  simp only [renameComp_pure]

theorem ren_get_bind {β : Type} {f f' : RealState C S → WorldM hs C S β}
    (hf : ∀ s, RunsInv runLimit s → RenAt D σ s (f' s) (f s)) :
    Ren runLimit D σ (get >>= f') (get >>= f) :=
  fun s hs => by
    unfold RenAt at hf ⊢
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    exact hf s hs

theorem ren_bind_pure {α β : Type} {x x' : WorldM hs C S α} (g : α → β)
    (hx : Ren runLimit D σ x' x) :
    Ren runLimit D σ (x' >>= fun a => pure (g a)) (x >>= fun a => pure (g a)) := fun s hs => by
  unfold RenAt
  rw [StateT.run_bind, StateT.run_bind, hx s hs, renameComp_bind]
  simp only [StateT.run_pure, renameComp_pure]

theorem grows_simulateQ {κ : Type} {spec : OracleSpec κ} {α : Type}
    (impl : QueryImpl spec (WorldM hs C S)) (himpl : ∀ q, Grows runLimit (impl q))
    (oa : OracleComp spec α) : Grows runLimit (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact grows_pure runLimit a
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact grows_bind runLimit (himpl q) ih

theorem ren_simulateQ {κ : Type} {spec : OracleSpec κ} {α : Type}
    (impl impl' : QueryImpl spec (WorldM hs C S))
    (himpl : ∀ q, Ren runLimit D σ (impl' q) (impl q)) (hgrow : ∀ q, Grows runLimit (impl q))
    (oa : OracleComp spec α) : Ren runLimit D σ (simulateQ impl' oa) (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ren_pure' a
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact ren_bind' (himpl q) (hgrow q) ih

end Param

/-! ## The game with the renamed table -/

section KeyParam

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (D : C.Coalition) (σ : Equiv.Perm Seed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of the monitor is no honest call of `PRG`. -/
theorem monitorCall_not_stream {t : (WorldSpec (RoSpec hs C)).Domain}
    (h : GameCount.MonitorCall prims t) : ¬ HonestIn prims .stream t := by
  rcases t with _ | (_ | q | _)
  · exact h.elim
  · exact h.elim
  · rintro (⟨q', hq', -⟩ | ⟨-, -, hc⟩)
    · exact (h : ∀ q', prims.setupCell q' ≠ q) q' hq'
    · exact absurd hc (by decide)
  · exact h.elim

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A computation on the free copy with calls of `H` off the setup cells only is its renaming. -/
theorem renameComp_honest_onlySign {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : GameCount.OnlySign prims oa) :
    renameComp D σ (worldRoles.honest oa) = worldRoles.honest oa := by
  rw [worldRoles_honest]
  exact renameComp_eq_self D σ prims _ ((isQueryBoundP_congr_pred fun _ => not_not).1
    ((isQueryBoundP_zero_iff _ _).2 ((GameCount.allQueries_free prims h).mono
      fun _ ht => monitorCall_not_stream prims ht)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem tableFresh_rename {n : ℕ} (F : Table C n) (slot : ℕ) :
    tableFresh (fun x => σ (F x)) slot = (tableFresh F slot).map (renameFresh σ) := by
  unfold tableFresh
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A run of a tree that the game allows takes its slots below `gameSetups`. -/
theorem setupsBefore_add_le (runs : Tree → ℕ) (hruns : ∀ t, runs t ≤ runLimit) (tree : Tree)
    (htree : runs tree < runLimit) : setupsBefore runs + treeSetups tree ≤ gameSetups runLimit := by
  rw [← setupsBefore_update]
  calc setupsBefore (Function.update runs tree (runs tree + 1)) ≤
        setupsBefore (fun _ => runLimit) :=
        setupsBefore_mono fun t => by
          by_cases ht : t = tree
          · subst ht; simp; omega
          · simp [Function.update_of_ne ht, hruns t]
    _ = gameSetups runLimit := by
        simp [setupsBefore, gameSetups, treeSetups, Finset.sum_const, Finset.card_univ]
        ring

omit [Fintype E] [DecidableEq E] in
/-- The monitor makes no call of `PRG`. -/
theorem renameComp_wrongOutput (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    renameComp D σ (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs)) =
      worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs) :=
  renameComp_eq_self D σ prims _ ((noCall_iff _ _).1
    (GameCount.wrongOutput_noCall prims D _ (fun _ ht => monitorCall_not_stream prims ht) keys
      tree outputs))

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The vote round of a tree makes no call of `PRG`. -/
theorem renameComp_voteRound (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (tree : Tree) (outputs : C.Party → Option TreeOutput) :
    renameComp D σ (voteRound worldRoles D net state fun i =>
        (outputs i).bind (treeVote prims.hash tree)) =
      voteRound worldRoles D net state fun i => (outputs i).bind (treeVote prims.hash tree) :=
  renameComp_eq_self D σ prims _ (FirstCounts.voteRound_honestIn prims .stream (by decide) D net
    state _ fun j q hq => by
      obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
      exact FirstCounts.isVote_treeVote prims tree o q ho)

omit [Fintype E] [DecidableEq E] in
/-- A signing request makes no call of `PRG`. -/
theorem renameComp_signRequest {S : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) (s : RealState C S) :
    renameComp D σ ((signRequest worldRoles prims.hash D i leafIndex request :
        WorldM hs C S _).run s) =
      (signRequest worldRoles prims.hash D i leafIndex request : WorldM hs C S _).run s := by
  unfold signRequest
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc, renameComp_bind, renameComp_pure,
    renameComp_honest_onlySign prims D σ _ (DigestBudgets.onlySign_heldAnswer prims D _ _ _)]

/-- The run of `tree` after the draw of its fresh keys. -/
def treeRest (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (fresh : List (Option (FreshKeys C))) :
    WorldM hs C net.State Unit := do
  let (state, outputs) ← StateT.lift (executePhase worldRoles D net (treeFuel circuits settings)
    s.adversary fun i =>
      slotProgram prims K circuits settings D (fun c => fresh.getD c none) i (s.operators i) tree)
  let bad ← StateT.lift (worldRoles.honest (monitor (fun i => (s.operators i).keys) tree outputs))
  let (state, ok) ← StateT.lift (voteRound worldRoles D net state fun i =>
    (outputs i).bind (treeVote prims.hash tree))
  set (afterRun D s state outputs bad ok tree)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem drawTreeRun_eq (draw : ℕ → ProbComp (Option (FreshKeys C)))
    (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    drawTreeRun prims K circuits settings draw monitor D net tree = (do
      let s ← get
      let fresh ← StateT.lift (worldRoles.honest (liftComp ((List.range (treeSetups tree)).mapM
        fun c => draw (setupsBefore s.runs + c)) _))
      treeRest prims K circuits settings D monitor net tree s fresh) := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem treeRest_runs (monitor : TreeMonitor (RoSpec hs C) C)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (fresh : List (Option (FreshKeys C))) (s' : RealState C net.State) :
    ∀ r ∈ support ((treeRest prims K circuits settings D monitor net tree s fresh).run s'),
      r.2.runs = Function.update s.runs tree (s.runs tree + 1) := by
  intro r hr
  simp only [treeRest, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
    mem_support_bind_iff, StateT.run_set, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hr
  rfl

variable {runLimit D σ}

omit [Fintype E] [DecidableEq E] in
theorem treeRest_rename (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (l l' : List (Option (FreshKeys C)))
    (hprog : ∀ i, slotProgram prims K circuits settings D (fun c => l'.getD c none) i
        (s.operators i) tree =
      renamePM D σ (slotProgram prims K circuits settings D (fun c => l.getD c none) i
        (s.operators i) tree))
    (s' : RealState C net.State) :
    RenAt D σ s' (treeRest prims K circuits settings D (wrongOutput prims.hash.toHash D) net tree
        s l')
      (treeRest prims K circuits settings D (wrongOutput prims.hash.toHash D) net tree s l) := by
  have hP : (fun i => slotProgram prims K circuits settings D (fun c => l'.getD c none) i
      (s.operators i) tree) =
      fun i => renamePM D σ (slotProgram prims K circuits settings D (fun c => l.getD c none) i
        (s.operators i) tree) :=
    funext hprog
  unfold RenAt treeRest
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rw [hP, executePhase_rename, renameComp_bind]
  refine congrArg (_ >>= ·) (funext fun p => ?_)
  rcases p with ⟨state, outputs⟩
  simp only [renameComp_bind, renameComp_wrongOutput, renameComp_voteRound, StateT.run_set,
    renameComp_pure]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem drawTreeRun_runs (draw : ℕ → ProbComp (Option (FreshKeys C)))
    (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) :
    ∀ r ∈ support ((drawTreeRun prims K circuits settings draw monitor D net tree).run s),
      r.2.runs = Function.update s.runs tree (s.runs tree + 1) := by
  intro r hr
  rw [drawTreeRun_eq] at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    mem_support_bind_iff] at hr
  obtain ⟨l, -, hr⟩ := hr
  exact treeRest_runs prims K circuits settings D monitor net tree s l s r hr

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem le_update_succ (runs : Tree → ℕ) (tree t : Tree) :
    runs t ≤ Function.update runs tree (runs tree + 1) t := by
  by_cases ht : t = tree
  · subst ht; simp
  · simp [Function.update_of_ne ht]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem runsGrow_update {S : Type} (s s' : RealState C S) (tree : Tree)
    (htree : s.runs tree < runLimit)
    (h : s'.runs = Function.update s.runs tree (s.runs tree + 1)) : RunsGrow runLimit s s' := by
  refine ⟨fun t => h ▸ le_update_succ s.runs tree t, fun hs t => ?_⟩
  · rw [h]
    by_cases ht : t = tree
    · subst ht; simp; omega
    · simp [Function.update_of_ne ht, hs t]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem grows_drawTreeRuns (draw : ℕ → ProbComp (Option (FreshKeys C)))
    (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, Grows runLimit
      (drawTreeRuns prims K circuits settings runLimit draw monitor D net tree count)
  | 0 => grows_pure runLimit ()
  | count + 1 => by
    intro s r hr
    simp only [drawTreeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split_ifs at hr with hm
    · simp only [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨y, hy, hr⟩ := hr
      exact (runsGrow_update s y.2 tree (FirstCounts.mayRun_lt runLimit hm)
        (drawTreeRun_runs prims K circuits settings draw monitor net tree s y hy)).trans runLimit
        (grows_drawTreeRuns draw monitor net tree count y.2 r hr)
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact runsGrow_refl runLimit s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem getD_range_map {α : Type} (n c : ℕ) (f : ℕ → Option α) (h : c < n) :
    ((List.range n).map f).getD c none = f c := by
  simp [h]

omit [Fintype E] [DecidableEq E] in
theorem drawTreeRuns_rename (F : Table C (gameSetups runLimit))
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ∀ count, Ren runLimit D σ
      (drawTreeRuns prims K circuits settings runLimit (fun slot => pure (tableFresh
        (fun x => σ (F x)) slot)) (wrongOutput prims.hash.toHash D) D net tree count)
      (drawTreeRuns prims K circuits settings runLimit (fun slot => pure (tableFresh F slot))
        (wrongOutput prims.hash.toHash D) D net tree count)
  | 0 => ren_pure' ()
  | count + 1 => by
    simp only [drawTreeRuns]
    refine ren_get_bind fun s hs => ?_
    split_ifs with hm
    · have hlt := FirstCounts.mayRun_lt runLimit hm
      have hle := setupsBefore_add_le runLimit s.runs hs tree hlt
      refine renAt_bind ?_ (fun p hp => (runsGrow_update s p.2 tree hlt
        (drawTreeRun_runs prims K circuits settings _ _ net tree s p hp)).2 hs)
          fun _ => drawTreeRuns_rename F net tree count
      unfold RenAt
      rw [drawTreeRun_eq, drawTreeRun_eq]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, List.mapM_pure,
        liftComp_pure, worldRoles_honest, free_pure]
      refine treeRest_rename prims K circuits settings net tree s _ _ (fun i => ?_) s
      refine slotProgram_rename prims D K circuits settings _ _ tree (fun c hc => ?_)
        (fun c hc => ?_) i (s.operators i)
      · rw [getD_range_map _ _ _ hc]
        have h : setupsBefore s.runs + c < gameSetups runLimit := by omega
        exact ⟨(fun T => F (⟨_, h⟩, .inl T), fun p => F (⟨_, h⟩, .inr p)), by simp [tableFresh, h]⟩
      · rw [getD_range_map _ _ _ hc, getD_range_map _ _ _ hc, tableFresh_rename]
    · exact ren_pure' () s hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem grows_drawTreeRequest (draw : ℕ → ProbComp (Option (FreshKeys C)))
    (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Grows runLimit (drawTreeRequest prims K circuits settings runLimit draw monitor D net b) := by
  unfold drawTreeRequest
  refine grows_bind runLimit (grows_drawTreeRuns prims K circuits settings _ _ _ _ 1) fun _ =>
    grows_get_bind runLimit fun s => ?_
  split
  · exact grows_bind runLimit (grows_lift runLimit _) fun _ => grows_pure runLimit _
  · exact grows_pure runLimit _

omit [Fintype E] [DecidableEq E] in
theorem drawTreeRequest_rename (F : Table C (gameSetups runLimit))
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) : Ren runLimit D σ
      (drawTreeRequest prims K circuits settings runLimit (fun slot => pure (tableFresh
        (fun x => σ (F x)) slot)) (wrongOutput prims.hash.toHash D) D net b)
      (drawTreeRequest prims K circuits settings runLimit (fun slot => pure (tableFresh F slot))
        (wrongOutput prims.hash.toHash D) D net b) := by
  unfold drawTreeRequest
  refine ren_bind' (drawTreeRuns_rename prims K circuits settings F net _ 1)
    (grows_drawTreeRuns prims K circuits settings _ _ _ _ 1) fun _ => ren_get_bind fun s hs => ?_
  split
  · refine (ren_bind_pure _ (ren_liftW ?_)) s hs
    exact (renameComp_honest_onlySign prims D σ _ (FirstCounts.onlySign_F prims _ _)).symm
  · exact ren_pure' _ s hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem signRequest_grows {S : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Grows runLimit (signRequest worldRoles prims.hash D i leafIndex request : WorldM hs C S _) := by
  intro s r hr
  unfold signRequest at hr
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact RunsGrow.of_runs runLimit rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem grows_drawOracles (draw : ℕ → ProbComp (Option (FreshKeys C)))
    (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (q : Tsig.Request C) :
    Grows runLimit (drawOracles prims K circuits settings runLimit draw monitor D net q) := by
  cases q with
  | corrupt i => exact grows_pure runLimit _
  | tree b => exact grows_drawTreeRequest prims K circuits settings draw monitor net b
  | round1 i J e message => exact signRequest_grows prims i e _
  | round2 i J e message parts => exact signRequest_grows prims i e _

omit [Fintype E] [DecidableEq E] in
theorem drawOracles_rename (F : Table C (gameSetups runLimit))
    (net : NetAdversary (RoSpec hs C) C E) (q : Tsig.Request C) : Ren runLimit D σ
      (drawOracles prims K circuits settings runLimit (fun slot => pure (tableFresh
        (fun x => σ (F x)) slot)) (wrongOutput prims.hash.toHash D) D net q)
      (drawOracles prims K circuits settings runLimit (fun slot => pure (tableFresh F slot))
        (wrongOutput prims.hash.toHash D) D net q) := by
  cases q with
  | corrupt i => exact ren_pure' _
  | tree b => exact drawTreeRequest_rename prims K circuits settings F net b
  | round1 i J e message => exact ren_self _ fun s => renameComp_signRequest prims D σ i e _ s
  | round2 i J e message parts => exact ren_self _ fun s => renameComp_signRequest prims D σ i e _ s

omit [Fintype E] [DecidableEq E] in
theorem drawSigning_rename (F : Table C (gameSetups runLimit)) (A : Adversary (RoSpec hs C) C E) :
    Ren runLimit D σ
      (drawSigning prims K circuits settings runLimit (fun slot => pure (tableFresh
        (fun x => σ (F x)) slot)) (wrongOutput prims.hash.toHash D) D A)
      (drawSigning prims K circuits settings runLimit (fun slot => pure (tableFresh F slot))
        (wrongOutput prims.hash.toHash D) D A) := by
  unfold drawSigning
  refine ren_get_bind fun s hs => ?_
  split
  · exact ren_pure' _ s hs
  · refine renAt_bind (ren_simulateQ _ _ (fun q => ?_) (fun q => ?_) _ s hs)
      (fun p hp => (grows_simulateQ _ (fun q => ?_) _ s p hp).2 hs) fun p => ?_
    · rcases q with q | q | q
      · exact ren_self _ fun s => by
          simp only [drawForgeImpl, StateT.run_lift, renameComp_bind, renameComp_adversary,
            renameComp_pure]
      · exact drawOracles_rename prims K circuits settings F A.net q
      · cases q with
        | read => exact ren_self _ fun s => rfl
        | write state => exact ren_self _ fun s => rfl
    · rcases q with q | q | q
      · exact grows_lift runLimit _
      · exact grows_drawOracles prims K circuits settings _ _ A.net q
      · cases q with
        | read => exact grows_bind runLimit (grows_get runLimit) fun _ => grows_pure runLimit _
        | write state => exact grows_modify runLimit _ fun _ => rfl
    · rcases q with q | q | q
      · exact grows_lift runLimit _
      · exact grows_drawOracles prims K circuits settings _ _ A.net q
      · cases q with
        | read => exact grows_bind runLimit (grows_get runLimit) fun _ => grows_pure runLimit _
        | write state => exact grows_modify runLimit _ fun _ => rfl
    · refine ren_get_bind fun s' _ => ?_
      unfold RenAt
      rw [StateT.run_lift, renameComp_bind,
        renameComp_honest_onlySign prims D σ _ (onlySign_checkHeld prims D _ _ _)]
      simp only [renameComp_pure]

omit [Fintype E] [DecidableEq E] in
variable (runLimit) in
/-- The game with the permuted table is the game with the hidden keys of the honest calls
renamed. -/
theorem keyParametric : KeyParametric prims K circuits settings runLimit := by
  intro D A F σ
  unfold tableGame drawGame drawRun
  have hseed : renameComp D σ (do
      let state ← (worldRoles (hs := RoSpec hs C)).adversary A.net.start
      executePhase worldRoles D A.net setupRounds state fun i =>
        (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) =
      (do
        let state ← (worldRoles (hs := RoSpec hs C)).adversary A.net.start
        executePhase worldRoles D A.net setupRounds state fun i =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) :=
    renameComp_eq_self D σ prims _ ((GameCount.bound_iff _ _ _).1
      (DigestBudgets.seedHonest prims (c := .stream) (E := E) (by decide) D A.net))
  rw [renameComp_map]
  conv_lhs => rw [← bind_assoc]
  conv_rhs => rw [← bind_assoc]
  rw [renameComp_bind, hseed]
  refine congrArg (_ <$> ·) (congrArg (_ >>= ·) (funext fun x => ?_))
  rcases x with ⟨state, keys⟩
  dsimp only
  rw [renameComp_bind, renameComp_eq_self D σ prims _ (FirstCounts.voteRound_honestIn prims .stream
    (by decide) D A.net state _ fun j q hq => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact FirstCounts.isVote_voteSeed prims _)]
  refine congrArg (_ >>= ·) (funext fun v => ?_)
  rcases v with ⟨state, ok⟩
  dsimp only
  rw [renameComp_bind]
  have hb := ren_bind' (drawTreeRuns_rename (D := D) (σ := σ) prims K circuits settings F A.net .top
    runLimit)
    (grows_drawTreeRuns (D := D) prims K circuits settings _ (wrongOutput prims.hash.toHash D)
      A.net .top runLimit)
    (fun _ => drawSigning_rename (D := D) (σ := σ) prims K circuits settings F A)
    (seedState D state keys ok) (fun t => by simp [seedState])
  unfold RenAt at hb
  erw [hb]
  simp only [renameComp_pure]

end KeyParam

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
