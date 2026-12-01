module

public import ThresholdLeanXmssDkg.Proofs.Execution
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Couplings and query bounds

This module holds small lemmas on couplings, on handlers, on uniform samples and on counted
calls.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open OracleComp.ProgramLogic.Relational

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

/-! ## Handlers and uniform samples -/

section Fuse
variable {ι κ : Type} {spec : OracleSpec ι} {spec₂ : OracleSpec κ} {σ τ : Type}

/-- One handler into a state over the oracles of an outer handler, as one handler on both states. -/
def fuse (inner : QueryImpl spec (StateT σ (OracleComp spec₂))) (outer : QueryImpl spec₂
    (StateT τ ProbComp)) :
    QueryImpl spec (StateT (σ × τ) ProbComp) := fun q => StateT.mk fun st =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ outer ((inner q).run st.1)).run st.2

end Fuse

section Uniform

/-- Distributional state projection, including samplers with different representations. -/
theorem evalDist_simulateQ_state_projection {ι σ τ α : Type} {spec : OracleSpec ι}
    (I : QueryImpl spec (StateT σ ProbComp)) (J : QueryImpl spec (StateT τ ProbComp))
    (π : σ → τ)
    (hstep : ∀ q s, (Prod.map id π <$> (I q).run s) =ᵈ (J q).run (π s))
    (game : OracleComp spec α) (s : σ) :
    (Prod.map id π <$> (simulateQ I game).run s) =ᵈ (simulateQ J game).run (π s) := by
  induction game using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right ((I q).run s) fun p => ih p.1 p.2).trans ?_
    have he : ((I q).run s >>= fun p => (simulateQ J (k p.1)).run (π p.2)) =
        (Prod.map id π <$> (I q).run s) >>= fun p => (simulateQ J (k p.1)).run p.2 := by
      simp only [bind_map_left, Prod.map, id_eq]
    rw [he]
    exact (hstep q s).bind_left _

end Uniform

/-! ## Hitting a hidden secret -/

section Hit

open ENNReal

variable {κ σ S β : Type} {spec : OracleSpec κ}

variable {P : Type} [Fintype P] [DecidableEq P] [SampleableType P]

/-- One coordinate of `k` uniform secret points equals a fixed point with probability `1 / |P|`. -/
theorem probEvent_uniform_coord_eq {k : ℕ} (j : Fin k) (x : P) :
    Pr{let s ← $ᵗ (Fin k → P)}[s j = x] = (Fintype.card P : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  have hfil : (Finset.univ.filter fun s : Fin k → P => s j = x).card = Fintype.card P ^
      (k - 1) := by
    have := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset P) j
        (Finset.mem_univ x)
    simpa using this
  have hk : k = (k - 1) + 1 := by have := j.2; omega
  have hP : (Fintype.card P : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this.ne'
  rw [hfil, Fintype.card_fun, Fintype.card_fin, hk, pow_succ, Nat.cast_mul, Nat.add_sub_cancel]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast (pow_ne_zero _
      (by exact_mod_cast hP))))
    (Or.inl (by simp))]
  rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (pow_ne_zero _
      (by exact_mod_cast hP)))
    (ENNReal.natCast_ne_top _), one_mul]

end Hit

end ThresholdLeanXmssSecurity
