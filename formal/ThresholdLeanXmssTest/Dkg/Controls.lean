module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation
public import ThresholdLeanXmssDkg.Proofs.Completeness
public import EthLib.Cryptography.Proofs.RandomOracleWithCoins

/-!
# Controls of the three DKG claims

A bad rule or a bad protocol in the actual experiment, and an adversary and a forger that search
with no oracle call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## Completeness with no run -/

/-- With `runLimit = 0` no tree runs, so each honest operator lacks its top tree on each path. -/
theorem honestDkg_top_of_runLimit_zero [Field E] [Algebra Bit E] (hash : Hash C (OracleComp
    (unifSpec + hs)))
    (K : Constants C E) (circuits : Circuits) (settings : Settings) (b : Fin (2 ^ LAYER_HEIGHT))
    (r : SetupOutputs C) (hr : r ∈ support (honestDkg (E := E) hash circuits settings 0 K b))
        (i : C.Party) :
    (r i).2.1 = none := by
  simp only [honestDkg, honestDkgWith, treeRuns, support_bind, Set.mem_iUnion, exists_prop] at hr
  obtain ⟨x, -, y, -, z, hz, rfl⟩ := hr
  simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp [seedState]

/-- Bad rule for completeness: drop the premise `0 < runLimit`.
Then some operator lacks its top tree with probability 1, in the model from the table of `Th`. -/
theorem honestOutputs_missing_of_runLimit_zero [Field E] [Fintype E] [DecidableEq E] [Algebra Bit
    E] (aes : Aes)
    (Th : HashInput → HashOutput) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Pr{let r ← honestOutputs (E := E) K circuits settings 0 (romHash C aes) (thCache Th) b}[∃ i,
      (r i).1 = none ∨ (r i).2.1 = none ∨ (r i).2.2 = none] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun r hr => ?_
  simp only [honestOutputs, runIn, lazyFrom, pure_bind, StateT.run'_eq, support_map,
      Set.mem_image] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  refine ⟨firstParty C, Or.inr (Or.inl ?_)⟩
  exact honestDkg_top_of_runLimit_zero _ K circuits settings b z.1
    (EthLib.Cryptography.fst_mem_support_of_mem_support_run_romImpl hz) _

/-! ## A search with no oracle call -/

/-- An adversary of the real game that sends nothing and computes its forgery from the public
outputs with no oracle call.
The function can be a search over all signatures. -/
def searchAdversary (search : Tsig.PublicOutput → Tsig.Forgery) : Adversary hs C E where
  net := ⟨Unit, pure (), fun _ _ => pure ((), fun _ _ => none)⟩
  forge out := pure (search out)

/-- The adversary that searches has the hash budget 0 and the request budget 0 in the premises of
the claims.
So the budgets bound no computation. -/
theorem searchAdversary_budgets (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
    (search : Tsig.PublicOutput → Tsig.Forgery) :
    HashBounded circuits settings runLimit (searchAdversary (hs := hs) (C := C) (E := E) search) 0 ∧
      RequestBounded (searchAdversary (hs := hs) (C := C) (E := E) search) 0 :=
  ⟨⟨0, 0, 0, by simp, trivial, fun _ _ => trivial, fun _ => trivial⟩, fun _ => trivial⟩

/-- A forger of the signing game that searches with no oracle call. -/
def searchForger (search : Tsig.PublicOutput → Tsig.Forgery) : Tsig.Adversary HashSpec C where
  main out := pure (search out)

/-- The forger that searches meets both cost clauses of `DkgSecurityPreservationStatement` for each
adversary.
So the cost clauses do not fix the forger, and the claim names `dkgReduction` as code. -/
theorem searchForger_cost_clauses (search : Tsig.PublicOutput → Tsig.Forgery) (q r overhead : ℕ)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((searchForger (C := C) search).main out) (Tsig.IsAdversaryHash HashSpec C)
        (q + overhead) ∧
      IsQueryBoundP ((searchForger (C := C) search).main out) (Tsig.IsAdversaryRequest HashSpec C)
          (r + (C.t - 1)) :=
  ⟨trivial, trivial⟩

end ThresholdLeanXmss.Dkg
