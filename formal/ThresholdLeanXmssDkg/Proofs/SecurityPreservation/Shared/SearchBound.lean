module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search
public import ThresholdLeanXmssDkg.Proofs.DealerSearch

/-!
# The bound of the search of the dealer in the typed world

A local computation keeps the potential `pot` in the mean, so the leaves of the top tree change no
event of the search (`pot_dealerSearch_eq`).
The search on `prims.hash` from the empty cache is the search on `prims.real` in the lazy model
from `prims.fixed`, and `dealerSearchBound_typed` takes the bound of `DealerSearch.lean`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash topTree_map_monad bottomTree_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- A local computation keeps the potential in the mean. -/
theorem wp_pot_run {α β : Type} (X : OracleComp (LocalSpec hs C) α)
    (S : OracleComp (LocalSpec hs C) β) (p : β → Prop) (c : hs.QueryCache) :
    wp ((simulateQ prims.localAnswer X).run c) (fun z => pot prims S p z.2) = pot prims S p c := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, wp_bind]
    simp only [ih]
    exact wp_pot_local prims S p t c

/-- The potential of a bind is the mean of the potentials of the continuations. -/
theorem pot_bind {α β : Type} (X : OracleComp (LocalSpec hs C) α)
    (f : α → OracleComp (LocalSpec hs C) β) (p : β → Prop) (c : hs.QueryCache) :
    pot prims (X >>= f) p c =
      wp ((simulateQ prims.localAnswer X).run c) (fun z => pot prims (f z.1) p z.2) := by
  unfold pot
  rw [simulateQ_bind, StateT.run_bind, prEvent_bind_wp]

/-- A computation whose result is dropped changes no potential. -/
theorem pot_bind_drop {α β : Type} (X : OracleComp (LocalSpec hs C) α)
    (S : OracleComp (LocalSpec hs C) β) (p : β → Prop) (c : hs.QueryCache) :
    pot prims (X >>= fun _ => S) p c = pot prims S p c := by
  rw [pot_bind]
  exact wp_pot_run prims X S p c

/-- The leaves of the top tree change no event of the search. -/
theorem pot_dealerSearch_eq (publicParam : PublicParam) (seeds : C.Term → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) (c : hs.QueryCache) :
    pot prims (dealerSearch prims publicParam seeds b) (· = none) c =
      pot prims (topWithLeaves prims.hash.toHash publicParam seeds >>= fun w =>
        Tsig.bottomTree prims.hash.toHash publicParam seeds w.1 b) (· = none) c := by
  unfold dealerSearch topWithLeaves
  simp only [bind_assoc, pure_bind]
  rw [pot_bind, pot_bind]
  congr 1
  funext z
  exact (pot_bind_drop prims _ _ _ _).symm

/-- The local oracles of the world on a lifted computation are the local oracles of the lazy
model on it. -/
theorem simulateQ_localAnswer_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ prims.localAnswer (liftStreams (C := C) oa) =
      simulateQ (Dkg.localAnswer prims.fixed) oa := by
  unfold liftStreams
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  rcases t with n | x <;> simp [Primitives.localAnswer, Dkg.localAnswer]

/-- The potential of a lifted computation from the empty cache is its probability in the lazy
model from the table. -/
theorem pot_liftStreams {β : Type} (oa : OracleComp (unifSpec + hs) β) (p : β → Prop) :
    pot prims (liftStreams (C := C) oa) p ∅ = Pr{let z ← runIn (lazyFrom prims.fixed) oa}[p z] := by
  unfold pot
  rw [simulateQ_localAnswer_liftStreams, ← run'_simulateQ_localAnswer, StateT.run'_eq,
    prEvent_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The search with the leaves on `prims.hash` is the lift of the same on `prims.real`. -/
theorem liftStreams_searchWithLeaves (publicParam : PublicParam) (seeds : C.Term → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    liftStreams (C := C) (topWithLeaves prims.real.toHash publicParam seeds >>= fun w =>
        Tsig.bottomTree prims.real.toHash publicParam seeds w.1 b) =
      topWithLeaves prims.hash.toHash publicParam seeds >>= fun w =>
        Tsig.bottomTree prims.hash.toHash publicParam seeds w.1 b := by
  have hp : ∀ {β : Type} (x : β),
      liftStreams (C := C) (pure x : OracleComp (unifSpec + hs) β) = pure x :=
    fun x => by simp [liftStreams]
  have hb : ∀ {β γ : Type} (x : OracleComp (unifSpec + hs) β) (f : β → OracleComp (unifSpec + hs) γ),
      liftStreams (C := C) (x >>= f) = liftStreams (C := C) x >>= fun y => liftStreams (C := C) (f y) :=
    fun x f => by simp [liftStreams]
  have hmap : mapHash (fun {β : Type} (oa : OracleComp (unifSpec + hs) β) =>
      liftStreams (C := C) oa) prims.real.toHash = prims.hash.toHash := rfl
  simp only [topWithLeaves, bind_assoc, pure_bind, hb,
    topTree_map_monad (fun {β} oa => liftStreams (C := C) (α := β) oa) hp hb,
    topLeaves_map_monad (fun {β} oa => liftStreams (C := C) (α := β) oa) hp hb,
    bottomTree_map_monad (fun {β} oa => liftStreams (C := C) (α := β) oa) hp hb, hmap]

/-- The search of the dealer from the empty cache is the search on `prims.real` with the leaves of
the top tree in the lazy model from the table. -/
theorem pot_dealerSearch_empty (publicParam : PublicParam) (seeds : C.Term → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    pot prims (dealerSearch prims publicParam seeds b) (· = none) ∅ =
      Pr{let z ← runIn (lazyFrom prims.fixed) (topWithLeaves prims.real.toHash publicParam seeds >>=
        fun w => Tsig.bottomTree prims.real.toHash publicParam seeds w.1 b)}[z = none] := by
  rw [pot_dealerSearch_eq, ← liftStreams_searchWithLeaves, pot_liftStreams]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The search of the dealer fails rarely in the typed world. -/
theorem dealerSearchBound_typed (Th : HashInput → HashOutput) (aes : Aes) :
    DealerSearchBound (Primitives.typed (C := C) Th aes) := by
  intro publicParam seeds b
  rw [pot_dealerSearch_empty]
  refine (prEvent_bottomTree_none_typedCache (C := C) Th publicParam seeds b).trans_eq ?_
  rw [← toReal_searchFailure, ENNReal.ofReal_toReal]
  exact ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (pow_ne_zero _ two_ne_zero))

end ThresholdLeanXmssSecurity.DkgSecurityProof
