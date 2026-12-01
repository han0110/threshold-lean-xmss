module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Cache
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Merge

/-!
# The full hidden places

`Full hidden` states that each place of a term with a cell at the position 0 of the stream index 2
has all 256 cells. Then each hidden salt is a full hidden salt (`hiddenSalts_subset_full`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- Each place of a term with a cell at the position 0 of the stream index 2 has all 256 cells. -/
def Full (hidden : HiddenCache C) : Prop :=
  ∀ (T : C.Term) (key : Seed) (ρ : ℕ), hidden ((.term T, key), ρ, 2, 0) ≠ none →
    ∀ position < 256, hidden ((.term T, key), ρ, 2, position) ≠ none

theorem full_empty : Full (∅ : HiddenCache C) := fun _ _ _ h => absurd rfl h

theorem hiddenSalts_subset_full (D : C.Coalition) {hidden : HiddenCache C} (h : Full hidden) :
    hiddenSalts D hidden ⊆ fullHiddenSalts D hidden := by
  rintro salt ⟨T, key, ρ, hT, hne, rfl⟩
  exact ⟨T, key, ρ, hT, h T key ρ hne, rfl⟩

variable (prims : Primitives hs C) (D : C.Coalition)

/-- A call of `loggedWorld` changes the hidden table only at the cell of a free call of `PRG` under
a
hidden name. -/
theorem loggedWorld_hiddenOnly (t : (WorldSpec (RoSpec hs C)).Domain) (w : LogState hs C) :
    ∀ z ∈ support ((loggedWorld prims D t).run w), ∀ d, z.2.1.2 d ≠ w.1.2 d →
      ∃ x, t = .inr (.inr (.inr x)) ∧ Hidden D x.1.1 ∧ d = x := by
  intro z hz d hd
  obtain ⟨x, rfl, hdx⟩ := loggedWorld_hidden prims D t w z hz d hd
  refine ⟨x, rfl, ?_, hdx⟩
  by_contra hx
  simp only [loggedWorld, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [streamWorld, ite_eq_right hx, onHash, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨r', -, rfl⟩ := hr
  exact hd rfl

/-- One read of `PRG`. -/
def readCell (x : PrgInput C) : OracleComp (RoSpec hs C) Bit := query (spec := RoSpec hs C) (.inr x)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A read of `PRG` on the free copy is a free call of `PRG`. -/
theorem free_liftComp_readCell_bind {α : Type} (x : PrgInput C) (k : Bit → OracleComp (RoSpec hs C)
    α) :
    free (liftComp (readCell x >>= k) (LocalSpec hs C)) =
      (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr (.inr x)))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) >>= fun u =>
        free (liftComp (k u) (LocalSpec hs C)) := by
  rw [liftComp_bind, free_bind]
  rfl

end ThresholdLeanXmssSecurity.DkgSecurityProof
