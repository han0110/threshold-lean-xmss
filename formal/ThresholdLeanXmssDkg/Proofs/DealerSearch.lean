module

public import ThresholdLeanXmssDkg.Proofs.Dealer
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LayoutProof

/-!
# Proofs: the bottom search fails rarely, from the table of `Th`

The table of `Th` holds no trial input of a randomizer search.
So the bound `searchFailure` holds from it, on the byte oracle and in the world with the typed
oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-! ## No trial input in the table of `Th` -/

/-- An input that the MPC evaluates is no trial input of a randomizer search. -/
theorem not_isTrialQuery_of_mpcInput (layer : Layer) (e : UInt32) (k : ℕ) {input : HashInput}
    (h : MpcInput input) : ¬ IsTrialQuery (Address.msg layer e) k (.inr input) := by
  rintro ⟨P', payload, -, rfl⟩
  rcases h with ⟨P, layer', e', i, mu, value, h⟩ | ⟨P, e', ρ, h⟩
  · have := (thInput_inj (Hash.Keccak.lanesBytes_injective h)).2.1
    cases this
  · have h := congrArg (fun a : Array UInt64 => a[2]?) (Hash.Keccak.lanesBytes_injective h)
    simp only [thInput] at h
    rw [Array.getElem?_append_left (by simp)] at h
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    have h := congrArg UInt64.toNat h
    have hmsg : (Address.msg layer e).encode.lo.toNat =
        e.toNat + 2 ^ 32 * (2 ^ 23 * layer.toNat) + 2 ^ 56 * 12 := by
      rw [Address.toNat_encode_lo]
      simp [Address.lo, Address.hi, Address.tau, Address.mu, layerHi]
    have htw := Tprf.toNat_tweak_lo 7 1 (layerHi .bottom 0) e' (by norm_num)
    rw [hmsg, htw, show (layerHi Layer.bottom 0).val = 0 from rfl] at h
    have := e.toNat_lt_size
    have := e'.toNat_lt_size
    simp only [UInt32.size] at *
    cases layer <;> simp only [Layer.toNat] at h <;> omega

/-- The table of `Th` holds no trial input of a randomizer search. -/
theorem cacheAvoids_thCache (Th : HashInput → HashOutput) (layer : Layer) (e : UInt32) (k : ℕ) :
    CacheAvoids (IsTrialQuery (Address.msg layer e) k) (thCache Th) := fun input hinput => by
  open Classical in
  simp only [thCache, QueryCache.ofFn_apply, ite_eq_right_iff, reduceCtorEq, imp_false]
  exact fun h => not_isTrialQuery_of_mpcInput layer e k h hinput

/-! ## The byte cells of a typed table -/

/-- The byte cells of a typed table. -/
def byteCells (cache : (DkgSpec C).QueryCache) : HashSpec.QueryCache :=
  QueryCache.ofFn fun input => cache (.inl input)

theorem byteCells_typedCache (Th : HashInput → HashOutput) :
    byteCells (typedCache (C := C) Th) = thCache Th := by
  ext x : 1
  simp [byteCells, typedCache, thCache]

/-- The handler of `liftTyped`. -/
def liftImpl : QueryImpl (unifSpec + HashSpec) (OracleComp (unifSpec + DkgSpec C)) := fun t =>
  match t with
  | .inl n => query (spec := unifSpec + DkgSpec C) (.inl n)
  | .inr x => query (spec := unifSpec + DkgSpec C) (.inr (.inl x))

theorem liftTyped_eq {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) :
    liftTyped (C := C) oa = simulateQ liftImpl oa := rfl

theorem byteCells_cacheQuery_inl (cache : (DkgSpec C).QueryCache) (input : HashInput)
    (u : HashOutput) :
    byteCells (cache.cacheQuery (.inl input) u) = (byteCells cache).cacheQuery input u := by
  ext x : 1
  by_cases hx : x = input
  · subst hx
    simp [byteCells]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    simp only [byteCells, QueryCache.ofFn_apply]
    exact QueryCache.cacheQuery_of_ne _ _ (by simpa using hx)

/-- One lifted query in the lazy typed world is one query in the lazy byte world. -/
theorem byteCells_liftImpl (t : (unifSpec + HashSpec).Domain) (cache : (DkgSpec C).QueryCache) :
    Prod.map id byteCells <$> (simulateQ (DkgSpec C).romImpl (liftImpl t)).run cache =
      (HashSpec.romImpl t).run (byteCells cache) := by
  rcases t with n | input
  · simp only [liftImpl, simulateQ_HasQuery_query]
    change Prod.map id byteCells <$> (unifFwdImpl (DkgSpec C) n).run cache =
      (unifFwdImpl HashSpec n).run (byteCells cache)
    simp [unifFwdImpl]
  · simp only [liftImpl, simulateQ_HasQuery_query]
    rw [OracleSpec.romImpl_apply_inr, OracleSpec.romImpl_apply_inr]
    have hb : byteCells cache input = cache (.inl input) := by
      simp only [byteCells, QueryCache.ofFn_apply]
    cases hc : cache (.inl input) with
    | some u =>
        rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ (hb.trans hc)]
        simp
    | none =>
        rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ (hb.trans hc)]
        simp [byteCells_cacheQuery_inl cache]

/-- The lazy typed world of a lifted computation is the lazy byte world from its byte cells. -/
theorem runIn_liftTyped {α : Type} (cache : (DkgSpec C).QueryCache)
    (oa : OracleComp (unifSpec + HashSpec) α) :
    runIn (lazyFrom cache) (liftTyped (C := C) oa) = runIn (lazyFrom (byteCells cache)) oa := by
  change pure cache >>= (fun s =>
      (simulateQ (DkgSpec C).romImpl (simulateQ liftImpl oa)).run' s) =
    pure (byteCells cache) >>= fun s => (simulateQ HashSpec.romImpl oa).run' s
  simp only [pure_bind]
  rw [← QueryImpl.simulateQ_compose,
    run'_simulateQ_eq_of_query_map_eq ((DkgSpec C).romImpl ∘ₛ liftImpl) _ byteCells
      (fun t s => byteCells_liftImpl t s) oa]

/-! ## The bound of the search -/

section Search

open Reduction.MapMonad

theorem mapHash_liftImpl : mapHash (fun {β : Type} (oa : OracleComp (unifSpec + HashSpec) β) =>
    simulateQ (liftImpl (C := C)) oa) (Tsig.romHash C) = signingHash C := rfl

/-- The same for bottom tree `b` of the dealer. -/
theorem liftTyped_bottomTree (publicParam : PublicParam) (seeds : C.Term → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    liftTyped (C := C) (topWithLeaves (Tsig.romHash C) publicParam seeds >>= fun w =>
        Tsig.bottomTree (Tsig.romHash C) publicParam seeds w.1 b) =
      topWithLeaves (signingHash C) publicParam seeds >>= fun w =>
        Tsig.bottomTree (signingHash C) publicParam seeds w.1 b := by
  rw [liftTyped_eq]
  simp only [topWithLeaves, simulateQ_bind, bind_assoc, pure_bind,
    topTree_map_monad (fun {β} oa => simulateQ (liftImpl (C := C)) (α := β) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    topLeaves_map_monad (fun {β} oa => simulateQ (liftImpl (C := C)) (α := β) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    bottomTree_map_monad (fun {β} oa => simulateQ (liftImpl (C := C)) (α := β) oa)
      (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f), mapHash_liftImpl]

/-- **Bottom tree `b` of the dealer fails rarely in the world with the typed oracle.** -/
theorem prEvent_bottomTree_none_typed (cache : (DkgSpec C).QueryCache)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT))
    (hcache : CacheAvoids (IsTrialQuery (Address.msg .top (UInt32.ofNat b.val)) 4)
      (byteCells cache)) :
    Pr{let z ← runIn (lazyFrom cache) (topWithLeaves (signingHash C) publicParam seeds >>= fun w =>
        Tsig.bottomTree (signingHash C) publicParam seeds w.1 b)}[z = none] ≤
      Tsig.searchFailure := by
  rw [← liftTyped_bottomTree, runIn_liftTyped]
  exact prEvent_bottomTree_none _ publicParam seeds b hcache

/-- **Bottom tree `b` of the dealer fails rarely from the typed table of `Th`.** -/
theorem prEvent_bottomTree_none_typedCache (Th : HashInput → HashOutput)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Pr{let z ← runIn (lazyFrom (typedCache (C := C) Th))
        (topWithLeaves (signingHash C) publicParam seeds >>= fun w =>
          Tsig.bottomTree (signingHash C) publicParam seeds w.1 b)}[z = none] ≤
      Tsig.searchFailure :=
  prEvent_bottomTree_none_typed _ publicParam seeds b
    (byteCells_typedCache (C := C) Th ▸ cacheAvoids_thCache Th _ _ _)

end Search

end ThresholdLeanXmss.Dkg
