module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.IdealCoupling
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Cost
public import ThresholdLeanXmssDkg.Proofs.QueryCost

/-!
# The budget of the table adversary

Only a call of the class of the seed generation and the private sampling of `tableNet` and of a
rest on `tableWorld` reach the outer oracles, and a private sample is no counted call. So the
budget of `tableNet` with a distinguisher follows from the budget of the adversary and the counted
calls of the distinguisher (`isQueryBounded_table`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open SeedPartition SeedEmulation
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Partitioned (isPrivate)

attribute [local instance] Classical.propDecidable

open ThresholdLeanXmssSecurity.DkgCorrectnessProof (StreamState)
open PFunctor.FreeM (cost)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- A counted call costs one. -/
def countedCharge (t : (LocalSpec hs C).Domain) : ℕ∞ := ((if prims.Counted t then 1 else 0 : ℕ) :
    ℕ∞)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_of_cost {α : Type} {oa : OracleComp (LocalSpec hs C) α} {n : ℕ}
    (h : cost (countedCharge prims) oa ≤ n) : IsQueryBoundP oa prims.Counted n :=
  (isQueryBoundP_iff_cost_le oa prims.Counted n).2 h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The cost of a computation of the adversary is at most its budget of own calls. -/
theorem cost_ownCost_le {α : Type} {oa : OracleComp (LocalSpec hs C) α} {n : ℕ}
    (h : QueryCostAtMost oa (ownCost (hs := RoSpec hs C)) n) :
    cost (fun t => (ownCost (hs := RoSpec hs C) t : ℕ∞)) oa ≤ n := by
  rw [ownCost_eq, queryCostAtMost_ite_iff] at h
  rw [ownCost_eq]
  exact (isQueryBoundP_iff_cost_le _ _ _).1 h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Private sampling is no counted call. -/
theorem cost_liftComp_counted {α : Type} (p : ProbComp α) :
    cost (countedCharge prims) (liftComp p (LocalSpec hs C)) ≤ 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inl t)) : OracleComp
            (LocalSpec hs C) _) >>= fun u => liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    refine (cost_bind_le_add (n := 0) (m := 0) ((cost_query_le (c := countedCharge prims)
        (.inl t)).trans
      (by simp [countedCharge, Primitives.Counted])) ih).trans (by simp)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem countedCharge_le_ownCost (t : (LocalSpec hs C).Domain) : countedCharge prims t ≤
    (ownCost (hs := RoSpec hs C) t : ℕ∞) := by
  rcases t with n | q | x
  · simp [countedCharge, ownCost, Primitives.Counted]
  · unfold countedCharge ownCost
    split_ifs <;> simp
  · unfold countedCharge ownCost
    split_ifs <;> simp

/-- The counted calls of a computation under the private table are at most its own calls. -/
theorem cost_tableLocal {α : Type} (oa : OracleComp (LocalSpec hs C) α) (T : hs.QueryCache) :
    cost (countedCharge prims) ((simulateQ (DkgCorrectnessProof.Partitioned.tableLocal prims
        (seedGenOutside prims)) oa).run T) ≤
      cost (fun t => (ownCost (hs := RoSpec hs C) t : ℕ∞)) oa := by
  induction oa using OracleComp.inductionOn generalizing T with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    have hk : cost (fun t => (ownCost (hs := RoSpec hs C) t : ℕ∞)) (liftM
        (OracleSpec.query t) >>= k) =
        (ownCost (hs := RoSpec hs C) t : ℕ∞) + ⨆ u, cost (fun t => (ownCost
            (hs := RoSpec hs C) t : ℕ∞)) (k u) := by
      rw [cost, costWith_query_bind]
      rfl
    rw [hk]
    refine cost_bind_le_add ?_ fun a => (ih a.1 a.2).trans (le_iSup (fun u => cost _ (k u)) a.1)
    by_cases hp : isPrivate prims (seedGenOutside prims) t = true
    · have e : (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims) t).run T =
          liftComp ((prims.localAnswer t).run T) (LocalSpec hs C) := by
        simp [DkgCorrectnessProof.Partitioned.tableLocal, hp]
      rw [e]
      exact (cost_liftComp_counted prims _).trans bot_le
    · have hf : isPrivate prims (seedGenOutside prims) t = false := by simpa using hp
      have e : (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims) t).run T =
          (liftM ((LocalSpec hs C).query t) : OracleComp (LocalSpec hs C) _) >>= fun a => pure
              (a, T) := by
        simp only [DkgCorrectnessProof.Partitioned.tableLocal, hf, Bool.false_eq_true, ite_false]
        rw [StateT.run_monadLift, monadLift_self]
      rw [e]
      refine (cost_bind_le_add (m := 0) (cost_query_le _) fun _ => cost_pure_le _ _ _).trans ?_
      simpa using countedCharge_le_ownCost prims t

/-- A call of `H` in the class of the seed generation, on either copy, costs one.
Every other query of a rest with reads costs nothing. -/
def classCharge : (PeekSpec hs C).Domain → ℕ∞
  | .inl (.inl (.inl (.inr (.inl q)))) => if IsSeedGenCell prims q then 1 else 0
  | .inl (.inr (.inr (.inl q))) => if IsSeedGenCell prims q then 1 else 0
  | _ => 0

/-- The counted calls of one local call under the private table. -/
def localClassCharge : (LocalSpec hs C).Domain → ℕ∞
  | .inr (.inl q) => if IsSeedGenCell prims q then 1 else 0
  | _ => 0

theorem cost_tableLocal_step (u : (LocalSpec hs C).Domain) (T : hs.QueryCache) :
    cost (countedCharge prims) ((DkgCorrectnessProof.Partitioned.tableLocal prims
        (seedGenOutside prims) u).run T) ≤ localClassCharge prims u := by
  by_cases hp : isPrivate prims (seedGenOutside prims) u = true
  · have e : (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims) u).run T =
        liftComp ((prims.localAnswer u).run T) (LocalSpec hs C) := by
      simp [DkgCorrectnessProof.Partitioned.tableLocal, hp]
    rw [e]
    exact (cost_liftComp_counted prims _).trans bot_le
  · have hf : isPrivate prims (seedGenOutside prims) u = false := by simpa using hp
    have e : (DkgCorrectnessProof.Partitioned.tableLocal prims (seedGenOutside prims) u).run T =
        (liftM ((LocalSpec hs C).query u) : OracleComp (LocalSpec hs C) _) >>= fun a => pure
            (a, T) := by
      simp only [DkgCorrectnessProof.Partitioned.tableLocal, hf, Bool.false_eq_true, ite_false]
      rw [StateT.run_monadLift, monadLift_self]
    rw [e]
    refine (cost_bind_le_add (m := 0) (cost_query_le _) fun _ => cost_pure_le _ _ _).trans ?_
    rcases u with n | q | x
    · simp [countedCharge, Primitives.Counted]
    · have hq : IsSeedGenCell prims q := by
        simpa [isPrivate, seedGenOutside] using hf
      simp only [localClassCharge, hq, ↓reduceIte, add_zero, countedCharge]
      split_ifs <;> simp
    · have hx := seedGenOutside_streamKey prims x.1.2
      simp only [isPrivate] at hf
      rw [hx] at hf
      exact absurd hf (by decide)

/-- The counted calls of a rest with reads on `tableWorld` are its calls of the class. -/
theorem cost_tableWorld (D : C.Coalition) {α : Type} (P : OracleComp (PeekSpec hs C) α)
    (w : StreamState hs C) :
    cost (countedCharge prims) ((simulateQ (withPeek prims (tableWorld prims D) id) P).run w) ≤
        cost (classCharge prims)
        P := by
  have local_le : ∀ (u : (LocalSpec hs C).Domain) (T : hs.QueryCache) (H : HiddenCache C) (c : ℕ∞),
      localClassCharge prims u ≤ c → cost (countedCharge prims) ((fun r => (r.1, (r.2, H))) <$>
        (DkgSecurityProof.tableLocal prims u).run T) ≤ c := fun u T H c hc => by
    rw [tableLocal_eq]
    exact cost_map_le _ ((cost_tableLocal_step prims u T).trans hc)
  induction P using OracleComp.inductionOn generalizing w with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    have hk : cost (classCharge prims) (liftM (OracleSpec.query t) >>= k) =
        (classCharge prims) t + ⨆ u, cost (classCharge prims) (k u) := by
      rw [cost, costWith_query_bind]
      rfl
    rw [hk]
    refine cost_bind_le_add ?_ fun a => (ih a.1 a.2).trans (le_iSup (fun u => cost _ (k u)) a.1)
    obtain ⟨T, H⟩ := w
    rcases t with ((((n | q | x) | p) | (n | q | x)) | u)
    · exact local_le (.inl n) T H _ (by simp [localClassCharge])
    · exact local_le (.inr (.inl q)) T H _ (by simp [localClassCharge, classCharge])
    · exact local_le (.inr (.inr x)) T H _ (by simp [localClassCharge])
    · exact cost_pure_le _ _ _
    · exact local_le (.inl n) T H _ (by simp [localClassCharge])
    · exact local_le (.inr (.inl q)) T H _ (by simp [localClassCharge, classCharge])
    · change cost (countedCharge prims) ((tableWorld prims D (.inr (.inr (.inr x)))).run (T, H)) ≤ _
      simp only [tableWorld]
      split_ifs
      · exact cost_map_le _ ((cost_liftComp_counted prims _).trans bot_le)
      · exact local_le (.inr (.inr x)) T H _ (by simp [localClassCharge])
    · change cost (countedCharge prims) (((fun w => blind prims (id w)) <$> get : StateT
        (StreamState hs C)
        (OracleComp (LocalSpec hs C)) _).run (T, H)) ≤ _
      simp only [StateT.run_map, StateT.run_get]
      exact cost_map_le _ (cost_pure_le _ _ _)

/-- The budget of `tableNet` with a distinguisher, from the budget of the start and the rounds of
the adversary and a count of the counted calls of the distinguisher. -/
theorem isQueryBounded_table (net : NetAdversary (RoSpec hs C) C E)
    (Z : Distinguisher hs C (tableNet prims net).State (Tsig.Keys C)) (start step final q : ℕ)
    (hq : start + setupRounds * step + final ≤ q)
    (hstart : QueryCostAtMost (net.start) (ownCost (hs := RoSpec hs C)) start)
    (hround : ∀ state sent, QueryCostAtMost (net.round state sent) (ownCost
        (hs := RoSpec hs C)) step)
    (hZ : ∀ r, IsQueryBoundP (Z r) prims.Counted final) :
    IsQueryBounded prims (tableNet prims net) Z setupRounds q := by
  refine ⟨start, step, final, hq, ?_, fun st sent => ?_, hZ⟩
  · have h := isQueryBoundP_of_cost prims ((cost_tableLocal prims (net.start) ∅).trans
      (cost_ownCost_le hstart))
    rw [← tableNet_start] at h
    exact h
  · have h := isQueryBoundP_of_cost prims (cost_map_le (fun r => ((r.1.1, r.2), r.1.2))
      ((cost_tableLocal prims (net.round st.1 sent) st.2).trans
        (cost_ownCost_le (hround st.1 sent))))
    rw [tableNet_round prims net st sent]
    exact h

end ThresholdLeanXmssSecurity.DkgSecurityProof
