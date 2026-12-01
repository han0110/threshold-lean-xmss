module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Param

/-!
# The eager draw of the fresh keys

`eagerDraw` proves `UsedHit.EagerDraw`.
A run of a tree draws the rows of its slots from `setupsBefore` of the runs on, and the runs
only grow, so the game draws each row at most one time.
`Good X` states that the runs of `X` grow, that `X` reads only later rows, and that the lazy
draw and the uniform table give one law before `X`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit SetupBudgets DigestBudgets FirstCounts

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

section Draws

variable {S : Type}

/-- Each end of `x` from `s` has at least the runs of `s`. -/
def Ups {α : Type} (x : WorldM hs C S α) : Prop :=
  ∀ s, ∀ r ∈ support (x.run s), ∀ t, s.runs t ≤ r.2.runs t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Grows.ups {α : Type} {x : WorldM hs C S α} (h : Grows runLimit x) : Ups x :=
  fun s r hr => (h s r hr).1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ups_bind {α β : Type} {x : WorldM hs C S α} {f : α → WorldM hs C S β} (hx : Ups x)
    (hf : ∀ a, Ups (f a)) : Ups (x >>= f) := by
  intro s r hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  exact fun t => (hx s y hy t).trans (hf y.1 y.2 r hr t)

/-- The draw of the fresh keys of a slot. -/
abbrev Draw (C : Committee) := ℕ → ProbComp (Option (FreshKeys C))

/-- The lazy draw of the hybrid in which each slot below `gameSetups` has fresh keys. -/
abbrev lazyDraw : Draw C := sampleSlot (gameSetups runLimit)

/-- The draw of the table `F`. -/
abbrev tableDraw (F : Table C (gameSetups runLimit)) : Draw C := fun slot => pure (tableFresh F slot)

end Draws

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem hybridTreeRuns_eq_draw (j : ℕ) (monitor : TreeMonitor (RoSpec hs C) C) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, hybridTreeRuns prims K circuits settings runLimit j monitor D net tree count =
      drawTreeRuns prims K circuits settings runLimit (sampleSlot j) monitor D net tree count
  | 0 => rfl
  | count + 1 => by
    simp only [hybridTreeRuns, drawTreeRuns, hybridTreeRuns_eq_draw j monitor D net tree count]
    rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `hybridGame j` is `drawGame` with the draw of hybrid `j`. -/
theorem hybridGame_eq_drawGame (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    hybridGame prims K circuits settings runLimit j D A = drawGame prims K circuits settings runLimit
        (sampleSlot j) D A := by
  have horacles : hybridOracles prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D A.net =
      drawOracles prims K circuits settings runLimit (sampleSlot j) (wrongOutput prims.hash.toHash D) D A.net := by
    funext q
    cases q with
    | tree b =>
      simp only [hybridOracles, drawOracles, hybridTreeRequest, drawTreeRequest,
          hybridTreeRuns_eq_draw]
      rfl
    | _ => rfl
  have hsigning : hybridSigning prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D A =
      drawSigning prims K circuits settings runLimit (sampleSlot j) (wrongOutput prims.hash.toHash D) D A := by
    have hforge : hybridForgeImpl prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D A = drawForgeImpl prims K circuits settings runLimit
          (sampleSlot j) (wrongOutput prims.hash.toHash D) D A := by
      funext t
      rcases t with t | q | q
      · rfl
      · simp only [hybridForgeImpl, drawForgeImpl, horacles]
      · rfl
    simp only [hybridSigning, drawSigning, hforge]
    rfl
  simp only [hybridGame, drawGame, hybridRun, drawRun, hybridTreeRuns_eq_draw, hsigning]


omit [Fintype E] [DecidableEq E] in
/-- The test at run limit `0`.
No slot has fresh keys and each table gives the hybrid game. -/
example : EagerDraw prims K circuits settings 0 := by
  intro D A
  have hgame : ∀ F : Table C (gameSetups 0),
      tableGame prims K circuits settings 0 F D A = hybridGame prims K circuits settings 0
          (gameSetups 0) D A := by
    intro F
    rw [hybridGame_eq_drawGame, tableGame]
    congr 1
  simp only [hgame]
  exact (OracleComp.EvalDistEq.bind_const _ _).symm


/-! ## The runs of the game in the world -/

section Sem

variable (D : C.Coalition) {σ : Type}

/-- Two tables agree on each slot from `b` on. -/
def RowsAgree {n : ℕ} (b : ℕ) (F F' : Table C n) : Prop := ∀ x : Entry C n, b ≤ x.1.val → F x = F' x

theorem RowsAgree.mono {n b b' : ℕ} {F F' : Table C n} (h : RowsAgree b F F') (hb : b ≤ b') :
    RowsAgree b' F F' := fun x hx => h x (hb.trans hx)

/-- The run of `x` from the state `s` in `jointKeyWorld` from the state `w`. -/
def sem {α : Type} (x : WorldM hs C σ α) (s : RealState C σ) (w : KeyJointState hs C) :
    ProbComp ((α × RealState C σ) × KeyJointState hs C) :=
  (simulateQ (jointKeyWorld prims D false) (x.run s)).run w

theorem sem_bind {α β : Type} (x : WorldM hs C σ α) (f : α → WorldM hs C σ β) (s : RealState C σ)
    (w : KeyJointState hs C) :
    sem prims D (x >>= f) s w = sem prims D x s w >>= fun r => sem prims D (f r.1.1) r.1.2 r.2 := by
  simp only [sem, StateT.run_bind, simulateQ_bind]

theorem mem_support_sem {α : Type} {x : WorldM hs C σ α} {s : RealState C σ} {w : KeyJointState hs C}
    {r : (α × RealState C σ) × KeyJointState hs C} (hr : r ∈ support (sem prims D x s w)) :
    r.1 ∈ support (x.run s) := by
  apply support_simulateQ_run'_subset (jointKeyWorld prims D false) (x.run s) w
  simp only [StateT.run', support_map, Set.mem_image]
  exact ⟨r, hr, rfl⟩

/-- The eager draw for one piece `X` of the game.
Before each continuation that reads only the slots of the table from the runs at its start on,
the lazy draw and the table give one law. -/
def EagerOK {α : Type} (X : Draw C → WorldM hs C σ α) : Prop :=
  ∀ (s : RealState C σ) (w : KeyJointState hs C) {β : Type}
    (k : Table C (gameSetups runLimit) → (α × RealState C σ) × KeyJointState hs C → ProbComp β),
    (∀ F F' r, RowsAgree (setupsBefore r.1.2.runs) F F' → k F r =ᵈ k F' r) →
    (($ᵗ Table C (gameSetups runLimit)) >>= fun F => sem prims D (X
        (lazyDraw runLimit)) s w >>= k F) =ᵈ
      (($ᵗ Table C (gameSetups runLimit)) >>= fun F => sem prims D (X
          (tableDraw runLimit F)) s w >>= k F)

/-- The piece `X` from `s` reads only the slots of the table from the runs of `s` on. -/
def LocalOK {α : Type} (X : Draw C → WorldM hs C σ α) : Prop :=
  ∀ (s : RealState C σ) (w : KeyJointState hs C) (F F' : Table C (gameSetups runLimit)),
    RowsAgree (setupsBefore s.runs) F F' →
      sem prims D (X (tableDraw runLimit F)) s w =ᵈ sem prims D (X (tableDraw runLimit F')) s w

/-- The three facts of a piece of the game for the eager draw. -/
structure Good {α : Type} (X : Draw C → WorldM hs C σ α) : Prop where
  ups : ∀ d, Ups (X d)
  locally : LocalOK prims runLimit D X
  eager : EagerOK prims runLimit D X

theorem good_const {α : Type} (x : WorldM hs C σ α) (hx : Grows runLimit x) :
    Good prims runLimit D (fun _ => x) :=
  ⟨fun _ => hx.ups, fun _ _ _ _ _ => EvalDistEq.rfl, fun _ _ _ _ _ => EvalDistEq.rfl⟩

theorem sem_agree {α : Type} {x : WorldM hs C σ α} (hx : Ups x) {s : RealState C σ}
    {w : KeyJointState hs C} {r : (α × RealState C σ) × KeyJointState hs C} (hr : r ∈ support
        (sem prims D x s w))
    {F F' : Table C (gameSetups runLimit)} (h : RowsAgree (setupsBefore s.runs) F F') :
    RowsAgree (setupsBefore r.1.2.runs) F F' :=
  h.mono (setupsBefore_mono (hx s r.1 (mem_support_sem prims D hr)))

theorem good_bind {α β : Type} {X : Draw C → WorldM hs C σ α} {f : Draw C → α → WorldM hs C σ β}
    (hX : Good prims runLimit D X) (hf : ∀ a, Good prims runLimit D fun d => f d a) :
    Good prims runLimit D fun d => X d >>= f d := by
  refine ⟨fun d => ups_bind (hX.ups d) fun a => (hf a).ups d, ?_, ?_⟩
  · intro s w F F' h
    rw [sem_bind, sem_bind]
    refine (EvalDistEq.bind_left (hX.locally s w F F' h) _).trans
      (OracleComp.EvalDistEq.bind_congr_of_support _ fun r hr => ?_)
    exact (hf r.1.1).locally r.1.2 r.2 F F' (sem_agree prims runLimit D (hX.ups _) hr h)
  · intro s w β k hk
    simp only [sem_bind, bind_assoc]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    have h1 : (sem prims D (X (lazyDraw runLimit)) s w >>= fun b => ($ᵗ Table C
        (gameSetups runLimit)) >>= fun a =>
          sem prims D (f (lazyDraw runLimit) b.1.1) b.1.2 b.2 >>= k a) =ᵈ
        (sem prims D (X (lazyDraw runLimit)) s w >>= fun b => ($ᵗ Table C
            (gameSetups runLimit)) >>= fun a =>
          sem prims D (f (tableDraw runLimit a) b.1.1) b.1.2 b.2 >>= k a) :=
      _root_.EvalDistEq.bind_right _ fun r => (hf r.1.1).eager r.1.2 r.2 k hk
    refine h1.trans ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_)
    refine hX.eager s w (fun F r => sem prims D (f (tableDraw runLimit F) r.1.1) r.1.2 r.2 >>= k F)
        ?_
    intro F F' r h
    refine (EvalDistEq.bind_left ((hf r.1.1).locally r.1.2 r.2 F F' h) _).trans
      (OracleComp.EvalDistEq.bind_congr_of_support _ fun r' hr' => ?_)
    exact hk F F' r' (sem_agree prims runLimit D ((hf r.1.1).ups _) hr' h)

theorem good_pure {α : Type} (a : α) : Good prims runLimit D fun _ => (pure a : WorldM hs C σ α) :=
  good_const prims runLimit D _ (grows_pure runLimit a)

theorem good_get_bind {β : Type} {f : Draw C → RealState C σ → WorldM hs C σ β}
    (hf : ∀ s, Good prims runLimit D fun d => f d s) : Good prims runLimit D fun d => get >>= f d :=
  good_bind prims runLimit D (good_const prims runLimit D _ (grows_get runLimit)) hf

theorem good_ite {α : Type} (p : Prop) [Decidable p] {X Y : Draw C → WorldM hs C σ α}
    (hX : p → Good prims runLimit D X) (hY : ¬ p → Good prims runLimit D Y) :
    Good prims runLimit D fun d => if p then X d else Y d := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using hX h
  · simpa only [h, ↓reduceIte] using hY h

end Sem

/-! ## One slot of a uniform table -/

section Slot

/-- The fresh keys of one row of a table. -/
def rowFresh (u : C.Term ⊕ C.Pair → Seed) : FreshKeys C := (fun T => u (.inl T), fun p => u
    (.inr p))

theorem rowFresh_uniform :
    rowFresh <$> ($ᵗ (C.Term ⊕ C.Pair → Seed)) =ᵈ (sampleFresh : ProbComp (FreshKeys C)) := by
  have hb : Function.Bijective (rowFresh (C := C)) := (Equiv.sumArrowEquivProdArrow C.Term C.Pair
      Seed).bijective
  refine (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).trans ?_
  apply EvalDistEq.of_eq
  simp [sampleFresh, uniformSample, SampleableType.selectElem, seq_eq_bind_map]

/-- The table of the rows `G`. -/
def uncurryTable {n : ℕ} (G : Fin n → C.Term ⊕ C.Pair → Seed) : Table C n := fun x => G x.1 x.2

/-- A uniform table is a uniform function from the slots to the rows. -/
theorem uniform_table_bind {n : ℕ} {γ : Type} (g : Table C n → ProbComp γ) :
    (($ᵗ Table C n) >>= g) =ᵈ (($ᵗ (Fin n → C.Term ⊕ C.Pair → Seed)) >>= fun G => g
        (uncurryTable G)) := by
  have hb : Function.Bijective (uncurryTable (C := C) (n := n)) :=
      (Equiv.curry _ _ _).symm.bijective
  refine (EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).symm
      g).trans ?_
  rw [bind_map_left]

/-- The lazy draw of one slot before a continuation that reads only the later slots of the table is
the row of the slot in a uniform table. -/
theorem eager_slot (b : ℕ) {β : Type} (H : Table C (gameSetups runLimit) → Option
    (FreshKeys C) → ProbComp β)
    (hH : ∀ F F' x, RowsAgree (b + 1) F F' → H F x =ᵈ H F' x) :
    (($ᵗ Table C (gameSetups runLimit)) >>= fun F => lazyDraw runLimit b >>= H F) =ᵈ
      (($ᵗ Table C (gameSetups runLimit)) >>= fun F => H F (tableFresh F b)) := by
  by_cases hb : b < gameSetups runLimit
  · refine (uniform_table_bind _).trans (EvalDistEq.trans ?_ (uniform_table_bind _).symm)
    have hupd := evalDistEq_uniformSample_bind_update (D := Fin (gameSetups runLimit))
      (R := C.Term ⊕ C.Pair → Seed) ⟨b, hb⟩
      (fun G => H (uncurryTable G) (tableFresh (uncurryTable G) b))
    refine EvalDistEq.trans ?_ hupd
    have h2 : ∀ (u : C.Term ⊕ C.Pair → Seed) (G : Fin (gameSetups runLimit) → C.Term ⊕ C.Pair →
        Seed),
        H (uncurryTable (Function.update G ⟨b, hb⟩ u)) (tableFresh (uncurryTable
            (Function.update G ⟨b, hb⟩ u)) b) =ᵈ
          H (uncurryTable G) (some (rowFresh u)) := by
      intro u G
      have ht : tableFresh (uncurryTable (Function.update G ⟨b, hb⟩ u)) b = some (rowFresh u) := by
        simp [tableFresh, hb, uncurryTable, rowFresh]
      rw [ht]
      refine hH _ _ _ fun x hx => ?_
      have hne : x.1 ≠ ⟨b, hb⟩ := fun h => by rw [h] at hx; simp at hx
      simp [uncurryTable, Function.update_of_ne hne]
    refine EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_right _ fun u =>
      _root_.EvalDistEq.bind_right _ fun G => (h2 u G).symm)
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    refine _root_.EvalDistEq.bind_right _ fun G => ?_
    have hl : lazyDraw (C := C) runLimit b = some <$> sampleFresh := by simp [sampleSlot, hb]
    rw [hl]
    refine (_root_.EvalDistEq.bind_left (rowFresh_uniform.symm.map some) _).trans ?_
    simp only [Functor.map_map, bind_map_left]
    exact EvalDistEq.rfl
  · have hl : lazyDraw (C := C) runLimit b = pure none := by simp [sampleSlot, hb]
    have ht : ∀ F : Table C (gameSetups runLimit), tableFresh F b = none := by simp [tableFresh, hb]
    simp only [hl, ht, pure_bind]
    exact EvalDistEq.rfl

theorem tableFresh_congr {n slot : ℕ} {F F' : Table C n} (h : RowsAgree slot F F') :
    tableFresh F slot = tableFresh F' slot := by
  unfold tableFresh
  split_ifs with hs
  · congr 2
    · funext T; exact h _ le_rfl
    · funext p; exact h _ le_rfl
  · rfl

/-- The lazy draws of `n` consecutive slots from `b` on, before a continuation that reads only the
slots of the table from `b + n` on, are the rows of these slots in a uniform table. -/
theorem eager_draws (n : ℕ) : ∀ (b : ℕ) {β : Type}
    (H : Table C (gameSetups runLimit) → List (Option (FreshKeys C)) → ProbComp β),
    (∀ F F' l, RowsAgree (b + n) F F' → H F l =ᵈ H F' l) →
    (($ᵗ Table C (gameSetups runLimit)) >>= fun F =>
        ((List.range n).mapM fun c => lazyDraw runLimit (b + c)) >>= H F) =ᵈ
      (($ᵗ Table C (gameSetups runLimit)) >>= fun F => H F ((List.range n).map fun c => tableFresh
          F (b + c))) := by
  induction n with
  | zero =>
    intro b β H _
    simp only [List.range_zero, List.mapM_nil, pure_bind, List.map_nil]
    exact EvalDistEq.rfl
  | succ n ih =>
    intro b β H hH
    have hc : ∀ c, b + (c + 1) = (b + 1) + c := by omega
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    simp only [List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_zero, bind_assoc, pure_bind]
    have h1 : (fun x => lazyDraw (C := C) runLimit (b + (x + 1))) = fun x => lazyDraw runLimit
        (b + 1 + x) :=
      funext fun x => by rw [hc]
    have h2 : ∀ F : Table C (gameSetups runLimit), (fun x => tableFresh F (b +
        (x + 1))) = fun x => tableFresh F (b + 1 + x) :=
      fun F => funext fun x => by rw [hc]
    simp only [h1, h2]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (_root_.EvalDistEq.bind_right _ fun x => ih (b + 1) (fun F xs => H F
        (x :: xs)) fun F F' l h =>
      hH F F' _ (h.mono (by omega))).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine eager_slot runLimit b (fun F x => H F (x :: (List.range n).map fun c => tableFresh F
        (b + 1 + c)))
      fun F F' x h => ?_
    have hl : ((List.range n).map fun c => tableFresh F (b + 1 + c)) =
        (List.range n).map fun c => tableFresh F' (b + 1 + c) :=
      List.map_congr_left fun c _ => tableFresh_congr (h.mono (by omega))
    rw [hl]
    exact hH F F' _ (h.mono (by omega))

end Slot

/-! ## One run of a tree -/

section TreeRun

variable (D : C.Coalition) {σ : Type}

/-- A private draw on the free copy keeps the state of `jointKeyWorld`. -/
theorem simulateQ_joint_free_liftComp {α : Type} (p : ProbComp α) :
    simulateQ (jointKeyWorld prims D false) (free (liftComp p
        (LocalSpec hs C))) = StateT.lift p := by
  induction p using OracleComp.inductionOn with
  | pure a => apply StateT.ext; intro w; simp
  | query_bind u k ih =>
    have e : free (liftComp (liftM (OracleSpec.query u) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl u))) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun x =>
          free (liftComp (k x) (LocalSpec hs C)) := by
      rw [liftComp_bind, free_bind]
      rfl
    rw [e, simulateQ_bind]
    simp only [ih, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    apply StateT.ext
    intro w
    simp [jointKeyWorld, jointKeyWorldCore, jointLocal, onJointHash, keyJointRisk, unifFwdImpl,
        StateT.run_lift]

omit [Fintype E] [DecidableEq E] in
theorem sem_drawTreeRun (draw : Draw C) (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (w : KeyJointState hs C) :
    sem prims D (drawTreeRun prims K circuits settings draw monitor D net tree) s w =
      ((List.range (treeSetups tree)).mapM fun c => draw (setupsBefore s.runs + c)) >>= fun l =>
        sem prims D (treeRest prims K circuits settings D monitor net tree s l) s w := by
  rw [drawTreeRun_eq]
  simp only [sem, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, simulateQ_bind,
    worldRoles_honest, simulateQ_joint_free_liftComp, bind_assoc]

omit [Fintype E] [DecidableEq E] in
/-- One run of a tree is a good piece. -/
theorem good_drawTreeRun (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    Good prims runLimit D fun d => drawTreeRun prims K circuits settings d monitor D net tree := by
  have hruns : ∀ (s : RealState C net.State) l w r,
      r ∈ support (sem prims D (treeRest prims K circuits settings D monitor net tree s l) s w) →
        r.1.2.runs = Function.update s.runs tree (s.runs tree + 1) :=
    fun s l w r hr => treeRest_runs prims K circuits settings D monitor net tree s l s r.1
        (mem_support_sem prims D hr)
  refine ⟨fun d s r hr => ?_, fun s w F F' h => ?_, fun s w β k hk => ?_⟩
  · rw [drawTreeRun_runs prims K circuits settings d monitor net tree s r hr]
    exact le_update_succ s.runs tree
  · rw [sem_drawTreeRun, sem_drawTreeRun, List.mapM_pure, List.mapM_pure, pure_bind, pure_bind]
    have hl : ((List.range (treeSetups tree)).map fun c => tableFresh F (setupsBefore s.runs + c)) =
        (List.range (treeSetups tree)).map fun c => tableFresh F' (setupsBefore s.runs + c) :=
      List.map_congr_left fun c _ => tableFresh_congr (h.mono (by omega))
    rw [hl]
  · simp only [sem_drawTreeRun, List.mapM_pure, pure_bind, bind_assoc]
    refine eager_draws runLimit (treeSetups tree) (setupsBefore s.runs)
      (fun F l => sem prims D (treeRest prims K circuits settings D monitor net tree s l) s w >>= k F)
      fun F F' l h => OracleComp.EvalDistEq.bind_congr_of_support _ fun r hr => hk F F' r ?_
    rw [hruns s l w r hr, setupsBefore_update]
    exact h

end TreeRun

/-! ## The walk of the game -/

section Walk

variable (D : C.Coalition)

omit [Fintype E] [DecidableEq E] in
theorem good_drawTreeRuns (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ∀ count, Good prims runLimit D fun d => drawTreeRuns prims K circuits settings runLimit d monitor D
        net tree count
  | 0 => good_pure prims runLimit D ()
  | count + 1 => by
    simp only [drawTreeRuns]
    refine good_get_bind prims runLimit D fun s => good_ite prims runLimit D _
        (fun _ => ?_) fun _ => good_pure _ _ _ _
    exact good_bind prims runLimit D (good_drawTreeRun prims K circuits settings runLimit D monitor
        net tree)
      fun _ => good_drawTreeRuns monitor net tree count

omit [Fintype E] [DecidableEq E] in
theorem good_drawTreeRequest (monitor : TreeMonitor (RoSpec hs C) C) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Good prims runLimit D fun d => drawTreeRequest prims K circuits settings runLimit d monitor D net
        b := by
  unfold drawTreeRequest
  refine good_bind prims runLimit D (good_drawTreeRuns prims K circuits settings runLimit D monitor
      net _ 1)
    fun _ => good_get_bind prims runLimit D fun s => good_const prims runLimit D _ ?_
  split
  · exact grows_bind runLimit (grows_lift runLimit _) fun _ => grows_pure runLimit _
  · exact grows_pure runLimit _

variable {σ : Type}

omit [Fintype E] [DecidableEq E] in
theorem good_simulateQ {κ : Type} {spec : OracleSpec κ} {α : Type}
    (impl : Draw C → QueryImpl spec (WorldM hs C σ))
    (himpl : ∀ q, Good prims runLimit D fun d => impl d q) (oa : OracleComp spec α) :
    Good prims runLimit D fun d => simulateQ (impl d) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    exact good_pure prims runLimit D a
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact good_bind prims runLimit D (himpl q) ih

omit [Fintype E] [DecidableEq E] in
theorem good_drawOracles (monitor : TreeMonitor (RoSpec hs C) C)
    (net : NetAdversary (RoSpec hs C) C E) (q : Tsig.Request C) :
    Good prims runLimit D fun d => drawOracles prims K circuits settings runLimit d monitor D net q := by
  cases q with
  | corrupt i => exact good_pure prims runLimit D _
  | tree b =>
      exact good_drawTreeRequest prims K circuits settings runLimit D monitor net b
  | round1 i J e message => exact good_const prims runLimit D _ (signRequest_grows prims i e _)
  | round2 i J e message parts =>
      exact good_const prims runLimit D _ (signRequest_grows prims i e _)

omit [Fintype E] [DecidableEq E] in
theorem good_drawSigning (monitor : TreeMonitor (RoSpec hs C) C) (A : Adversary (RoSpec hs C) C E) :
    Good prims runLimit D fun d => drawSigning prims K circuits settings runLimit d monitor D A := by
  unfold drawSigning
  refine good_get_bind prims runLimit D fun s => ?_
  split
  · exact good_pure prims runLimit D _
  · refine good_bind prims runLimit D (good_simulateQ prims runLimit D _ (fun q => ?_) _)
      fun forgery => ?_
    · rcases q with q | q | q
      · exact good_const prims runLimit D _ (grows_lift runLimit _)
      · exact good_drawOracles prims K circuits settings runLimit D monitor A.net q
      · cases q with
        | read =>
          exact good_const prims runLimit D _
            (grows_bind runLimit (grows_get runLimit) fun _ => grows_pure runLimit _)
        | write state =>
          exact good_const prims runLimit D _ (grows_modify runLimit _ fun _ => rfl)
    · exact good_get_bind prims runLimit D fun s' => good_const prims runLimit D _
        (grows_lift runLimit _)

omit [Fintype E] [DecidableEq E] in
theorem jointRun_drawGame (draw : Draw C) (A : Adversary (RoSpec hs C) C E) :
    jointRun prims D (drawGame prims K circuits settings runLimit draw D A) =
      (simulateQ (jointKeyWorld prims D false) (worldRoles.adversary A.net.start >>= fun state =>
          executePhase worldRoles D A.net setupRounds state fun i =>
            (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))).run
          keyJointInitial >>=
        fun p => (simulateQ (jointKeyWorld prims D false) (voteRound worldRoles D A.net p.1.1
          fun i => (p.1.2 i).map fun k => prims.hash.voteSeed k.publicParam)).run p.2 >>=
        fun v => sem prims D (drawTreeRuns prims K circuits settings runLimit draw
            (wrongOutput prims.hash.toHash D) D A.net .top runLimit >>=
          fun _ => drawSigning prims K circuits settings runLimit draw
            (wrongOutput prims.hash.toHash D) D A) (seedState D v.1.1 p.1.2 v.1.2) v.2 >>=
          fun r => pure (r.1.2.flag, r.2) := by
  simp only [jointRun, drawGame, drawRun, sem, map_bind, simulateQ_bind, StateT.run_bind,
    bind_assoc, map_pure, simulateQ_pure, StateT.run_pure]

end Walk


omit [Fintype E] [DecidableEq E] in
/-- The eager draw. -/
theorem eagerDraw : EagerDraw prims K circuits settings runLimit := by
  intro D A
  rw [hybridGame_eq_drawGame]
  change jointRun prims D (drawGame prims K circuits settings runLimit (lazyDraw runLimit) D A) =ᵈ
    (($ᵗ Table C (gameSetups runLimit)) >>= fun F =>
      jointRun prims D (drawGame prims K circuits settings runLimit (tableDraw runLimit F) D A))
  simp only [jointRun_drawGame]
  have hgood := good_bind prims runLimit D
    (good_drawTreeRuns prims K circuits settings runLimit D (wrongOutput prims.hash.toHash D) A.net .top runLimit)
    fun _ => good_drawSigning prims K circuits settings runLimit D (wrongOutput prims.hash.toHash D) A
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
  refine _root_.EvalDistEq.bind_right _ fun p => ?_
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
  refine _root_.EvalDistEq.bind_right _ fun v => ?_
  refine (OracleComp.EvalDistEq.bind_const ($ᵗ Table C (gameSetups runLimit)) _).symm.trans ?_
  exact hgood.eager _ _ (fun _ r => pure (r.1.2.flag, r.2)) fun _ _ _ _ => EvalDistEq.rfl

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
