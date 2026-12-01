module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts

/-!
# The end points of the two numberings

Each run that `mayRun` allows starts with at most `runLimit` runs of each tree, so each of its slots
is below `gameSetups runLimit` in both numberings (`slots_lt_gameSetups`).
At the end point both hybrids draw fresh keys for each such slot, so a run is the same program in
both (`fixedTreeRun_eq_hybrid`).
The bound of the runs holds through the whole game, and `endPointsAgree` proves `EndPointsAgree`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

/-- Two handlers that agree from each state with an invariant, and the first keeps the invariant.
Then the two simulations agree from each such state. -/
theorem simulateQ_run_congr_inv {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ α : Type} (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hagree : ∀ t s, Inv s → (impl₁ t).run s = (impl₂ t).run s)
    (hinv : ∀ t s, Inv s → ∀ r ∈ support ((impl₁ t).run s), Inv r.2)
    (oa : OracleComp spec α) :
    ∀ s, Inv s → (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _; simp
  | query_bind t k ih =>
    intro s hs
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    calc (impl₁ t).run s >>= (fun p => (simulateQ impl₁ (k p.1)).run p.2)
        = (impl₁ t).run s >>= (fun p => (simulateQ impl₂ (k p.1)).run p.2) :=
          bind_congr_of_forall_mem_support _ fun p hp => ih p.1 p.2 (hinv t s hs p hp)
      _ = (impl₂ t).run s >>= (fun p => (simulateQ impl₂ (k p.1)).run p.2) := by
          rw [hagree t s hs]

theorem stateT_run_bind_congr {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (x y : StateT σ m α) (k : α → StateT σ m β) (s : σ) (h : x.run s = y.run s) :
    (x >>= k).run s = (y >>= k).run s := by
  rw [StateT.run_bind, StateT.run_bind, h]

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- Each tree has at most `runLimit` runs. -/
def RunsBounded {σ : Type} (s : RealState C σ) : Prop := ∀ t, s.runs t ≤ runLimit

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each slot of a run that starts with fewer than `runLimit` runs of its tree, and with at most
`runLimit` runs of each tree, is below `gameSetups` in both numberings. -/
theorem slots_lt_gameSetups (runs : Tree → ℕ) (hle : ∀ t, runs t ≤ runLimit) (tree : Tree)
    (hlt : runs tree < runLimit) (c : ℕ) (hc : c < treeSetups tree) :
    fixedSlot runLimit runs tree + c < gameSetups runLimit ∧
      setupsBefore runs + c < gameSetups runLimit := by
  have hsum : ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) * treeSetups (.bottom b) =
      2 * ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) := by
    simp only [treeSetups, Finset.mul_sum, Nat.mul_comm]
  have hall : ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) ≤ runLimit * 2 ^ LAYER_HEIGHT := by
    calc ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) ≤ ∑ _b : Fin (2 ^ LAYER_HEIGHT), runLimit :=
          Finset.sum_le_sum fun b _ => hle _
      _ = runLimit * 2 ^ LAYER_HEIGHT := by simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm]
  simp only [fixedSlot, setupsBefore, gameSetups, hsum] at hc ⊢
  cases tree with
  | top =>
    simp only [treeSetups] at hc ⊢
    generalize ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) = T at hall ⊢
    generalize 2 ^ LAYER_HEIGHT = B at hall ⊢
    constructor <;> nlinarith
  | bottom b =>
    have hone : ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) + 1 ≤
        runLimit * 2 ^ LAYER_HEIGHT := by
      have := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun b' : Fin (2 ^ LAYER_HEIGHT) => runs (.bottom b'))
        (g := fun _ => runLimit) (fun b' _ => hle _) ⟨b, Finset.mem_univ _, hlt⟩
      simpa [Finset.sum_const, Finset.card_univ, Nat.mul_comm] using this
    simp only [treeSetups] at hc ⊢
    have htop := hle .top
    generalize ∑ b : Fin (2 ^ LAYER_HEIGHT), runs (.bottom b) = T at hone ⊢
    generalize 2 ^ LAYER_HEIGHT = B at hone ⊢
    constructor <;> nlinarith

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem sampleSlot_gameSetups (x : ℕ) (hx : x < gameSetups runLimit) :
    sampleSlot (C := C) (gameSetups runLimit) x = some <$> sampleFresh := by
  simp only [sampleSlot, hx, ite_true]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- At the end point a run that `mayRun` allows is the same program in both numberings. -/
theorem fixedTreeRun_eq_hybrid (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (hs : RunsBounded runLimit s)
    (hlt : s.runs tree < runLimit) :
    (fixedTreeRun prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D net tree).run s =
      (hybridTreeRun prims K circuits settings (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D net tree).run s := by
  have e : (List.range (treeSetups tree)).mapM
        (fun c => sampleSlot (C := C) (gameSetups runLimit) (fixedSlot runLimit s.runs tree + c)) =
      (List.range (treeSetups tree)).mapM
        (fun c => sampleSlot (C := C) (gameSetups runLimit) (setupsBefore s.runs + c)) := by
    have hmap : ∀ (l : List ℕ), (∀ c ∈ l, c < treeSetups tree) →
        l.mapM (fun c => sampleSlot (C := C) (gameSetups runLimit)
          (fixedSlot runLimit s.runs tree + c)) =
        l.mapM (fun c => sampleSlot (C := C) (gameSetups runLimit) (setupsBefore s.runs + c)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c l ih =>
        intro hl
        have h := slots_lt_gameSetups runLimit s.runs hs tree hlt c (hl c List.mem_cons_self)
        rw [List.mapM_cons, List.mapM_cons, sampleSlot_gameSetups runLimit _ h.1,
          sampleSlot_gameSetups runLimit _ h.2, ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')]
    exact hmap _ fun c hc => List.mem_range.1 hc
  simp only [fixedTreeRun, hybridTreeRun, StateT.run_bind, StateT.run_get, pure_bind, e]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A run adds one to the runs of its tree, so a run that `mayRun` allows keeps the bound. -/
theorem fixedTreeRun_bounded (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (hs : RunsBounded runLimit s)
    (hlt : s.runs tree < runLimit) :
    ∀ r ∈ support ((fixedTreeRun prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net tree).run s), RunsBounded runLimit r.2 := by
  intro r hr t
  rw [fixedTreeRun_runs prims K circuits settings runLimit j D net tree s r hr]
  by_cases ht : t = tree
  · subst ht
    simp only [Function.update_self]
    omega
  · rw [Function.update_of_ne ht]
    exact hs t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- At the end point the runs of a tree are the same program in both numberings, and keep the
bound. -/
theorem fixedTreeRuns_eq_hybrid (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C net.State), RunsBounded runLimit s →
      (fixedTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
          (wrongOutput prims.hash.toHash D) D net tree count).run s =
        (hybridTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
          (wrongOutput prims.hash.toHash D) D net tree count).run s ∧
      ∀ r ∈ support ((fixedTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D net tree count).run s), RunsBounded runLimit r.2
  | 0, s, hs => by
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [fixedTreeRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact hs
  | count + 1, s, hs => by
    simp only [fixedTreeRuns, hybridTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hm
    · have hlt := FirstCounts.mayRun_lt runLimit hm
      rw [StateT.run_bind, StateT.run_bind]
      refine ⟨?_, fun r hr => ?_⟩
      · calc (fixedTreeRun prims K circuits settings runLimit (gameSetups runLimit)
              (wrongOutput prims.hash.toHash D) D net tree).run s >>=
              (fun p => (fixedTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
                (wrongOutput prims.hash.toHash D) D net tree count).run p.2)
            = (fixedTreeRun prims K circuits settings runLimit (gameSetups runLimit)
              (wrongOutput prims.hash.toHash D) D net tree).run s >>=
              (fun p => (hybridTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
                (wrongOutput prims.hash.toHash D) D net tree count).run p.2) :=
              bind_congr_of_forall_mem_support _ fun p hp =>
                (fixedTreeRuns_eq_hybrid D net tree count p.2 (fixedTreeRun_bounded prims K circuits
                  settings runLimit _ D net tree s hs hlt p hp)).1
          _ = _ := by
            rw [fixedTreeRun_eq_hybrid prims K circuits settings runLimit D net tree s hs hlt]
      · rw [mem_support_bind_iff] at hr
        obtain ⟨p, hp, hr⟩ := hr
        exact (fixedTreeRuns_eq_hybrid D net tree count p.2
          (fixedTreeRun_bounded prims K circuits settings runLimit _ D net tree s hs hlt p hp)).2 r
            hr
    · refine ⟨rfl, fun r hr => ?_⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- At the end point a request of a bottom tree is the same program in both numberings, and keeps
the bound. -/
theorem fixedTreeRequest_eq_hybrid (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (hs : RunsBounded runLimit s) :
    (fixedTreeRequest prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D net b).run s =
        (hybridTreeRequest prims K circuits settings runLimit (gameSetups runLimit)
          (wrongOutput prims.hash.toHash D) D net b).run s ∧
      ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D net b).run s), RunsBounded runLimit r.2 := by
  obtain ⟨heq, hbd⟩ := fixedTreeRuns_eq_hybrid prims K circuits settings runLimit D net (.bottom b)
    1 s hs
  unfold fixedTreeRequest hybridTreeRequest
  rw [StateT.run_bind, StateT.run_bind, heq]
  refine ⟨rfl, fun r hr => ?_⟩
  rw [← heq, mem_support_bind_iff] at hr
  obtain ⟨p, hp, hr⟩ := hr
  rw [(requestRest_adds prims D b p.2).2 r hr]
  exact hbd p hp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- At the end point the signing phase is the same program in both numberings from each state with
the bound. -/
theorem fixedSigning_eq_hybrid (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) (hbound : RunsBounded runLimit s) :
    (fixedSigning prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D A).run s =
      (hybridSigning prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D A).run s := by
  unfold fixedSigning hybridSigning
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases topHolder D s with _ | out
  · rfl
  · refine stateT_run_bind_congr _ _ _ s ?_
    refine simulateQ_run_congr_inv _ _ (RunsBounded runLimit) (fun t s' hs' => ?_)
      (fun t s' hs' r hr => ?_) _ _ hbound
    · rcases t with t | (i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩) | (_ | state)
      · rfl
      · rfl
      · exact (fixedTreeRequest_eq_hybrid prims K circuits settings runLimit D A.net b s' hs').1
      · rfl
      · rfl
      · rfl
      · rfl
    · rcases t with t | (i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩) | (_ | state)
      · change r ∈ support ((StateT.lift (worldRoles.adversary (liftM
          ((unifSpec + RoSpec hs C).query t))) : WorldM hs C A.net.State _).run s') at hr
        rw [StateT.run_lift] at hr
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨_, _, rfl⟩ := hr
        exact hs'
      · change r ∈ support ((pure none : WorldM hs C A.net.State _).run s') at hr
        simp only [StateT.run_pure, support_pure] at hr
        rw [hr]
        exact hs'
      · exact (fixedTreeRequest_eq_hybrid prims K circuits settings runLimit D A.net b s'
          hs').2 r hr
      · intro t'
        rw [(signRequest_quiet prims D i e (.round1 i J e message) s').2 r hr]
        exact hs' t'
      · intro t'
        rw [(signRequest_quiet prims D i e (.round2 i J e message parts) s').2 r hr]
        exact hs' t'
      · change r ∈ support (pure (s'.adversary, s') :
          OracleComp (WorldSpec (RoSpec hs C)) _) at hr
        obtain rfl : r = (s'.adversary, s') := hr
        exact hs'
      · change r ∈ support (pure (PUnit.unit, { s' with adversary := state }) :
          OracleComp (WorldSpec (RoSpec hs C)) _) at hr
        obtain rfl : r = (PUnit.unit, { s' with adversary := state }) := hr
        exact hs'

omit [Fintype E] [DecidableEq E] in
/-- `EndPointsAgree`.
The end points of the fixed and of the old numbering have one probability. -/
theorem endPointsAgree : EndPointsAgree prims K circuits settings runLimit := by
  intro D A
  have hrun : ∀ B : Adversary (RoSpec hs C) C E,
      fixedRun prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D B =
      hybridRun prims K circuits settings runLimit (gameSetups runLimit)
        (wrongOutput prims.hash.toHash D) D B := by
    intro B
    unfold fixedRun hybridRun
    refine bind_congr fun state => ?_
    refine bind_congr fun p => ?_
    obtain ⟨state, keys⟩ := p
    dsimp only
    refine bind_congr fun v => ?_
    obtain ⟨state, ok⟩ := v
    dsimp only
    have hs : RunsBounded runLimit (seedState D state keys ok) := fun _ => Nat.zero_le _
    obtain ⟨heq, hbd⟩ := fixedTreeRuns_eq_hybrid prims K circuits settings runLimit D B.net .top
      runLimit _ hs
    rw [StateT.run_bind, StateT.run_bind]
    congr 1
    calc (fixedTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
            (wrongOutput prims.hash.toHash D) D B.net .top runLimit).run
              (seedState D state keys ok) >>=
          (fun p => (fixedSigning prims K circuits settings runLimit (gameSetups runLimit)
            (wrongOutput prims.hash.toHash D) D B).run p.2)
        = (fixedTreeRuns prims K circuits settings runLimit (gameSetups runLimit)
            (wrongOutput prims.hash.toHash D) D B.net .top runLimit).run
              (seedState D state keys ok) >>=
          (fun p => (hybridSigning prims K circuits settings runLimit (gameSetups runLimit)
            (wrongOutput prims.hash.toHash D) D B).run p.2) :=
          bind_congr_of_forall_mem_support _ fun p hp =>
            fixedSigning_eq_hybrid prims K circuits settings runLimit D B p.2 (hbd p hp)
      _ = _ := by rw [heq]
  unfold fixedProb hybridProb fixedGame hybridGame
  rw [hrun]

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
