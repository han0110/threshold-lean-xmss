module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.StagedReplay

/-!
# The replay interface of the staged run of `R A`

The facts that relate a successful `tree` and a successful `find` to a later `sign` on the same
oracle. They are named `Prop`s on a world. The cache of the random oracle fixes each computation of
the staged signer that ran (`Resolves`), so a later run gives the same value, also after the staged
signer dropped a kept tree.

- `KeyCacheReplay`: each tree that the staged signer keeps is the tree that the cache fixes.
- `TreeReplay`: each successful `tree` of `R` has a tree that the cache fixes, with a top signature.
- `FindReplay`: each successful `find` of `R` is the search of the bound message that the cache fixes.
- `SignAfterFind`: from such a world, `sign` at the leaf index gives the randomizer of `find`.
- `FindSignInv`: the kept `sign` after a successful `find` is a signature with that randomizer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.StagedRun

open OracleComp OracleSpec ENNReal DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey Found)
open ThresholdLeanXmss.Tprf

variable {C : Committee}

/-- Bottom tree `b` of the staged signer, built from the ideal key. It reads the secret key only at
`P` and the top tree. -/
def treeComputation (key : IdealKey) (sk : SecretKey) (b : ℕ) : OracleComp HashSpec CachedTree :=
  Internal.cacheTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b (hashTrials Unforgeability.H)

/-- Each tree that the staged signer keeps is the tree that the cache fixes. -/
def KeyCacheReplay (key : IdealKey) (w : World C) : Prop :=
  ∀ t ∈ w.signer.secretKey.cache, Resolves w.cache (treeComputation key w.signer.secretKey t.index) t

/-- Each successful `tree` of `R` has a tree that the cache fixes, with a top signature. -/
def TreeReplay (key : IdealKey) (w : World C) : Prop :=
  ∀ b x, w.r.trees b = some (some x) → ∃ t : CachedTree, (∃ top, t.top = .ok top) ∧
    Resolves w.cache (treeComputation key w.signer.secretKey b.val) t

/-- Each successful `find` of `R` is the search of the bound message, fixed by the cache. -/
def FindReplay (w : World C) : Prop :=
  ∀ e found, w.r.finds e = some (some found) → ∃ m, w.r.bound e = some m ∧ w.signer.bound e = some m ∧
    Resolves w.cache (LeanXmssStaged.search Unforgeability.H w.signer e m) (some found)

/-- **`sign` after `find` and `tree`.** On a world with the three replays, a run of `sign` at a leaf
index with a successful `find` and a successful tree gives a signature with the randomizer of `find`,
and the staged signer after it keeps `KeyCacheReplay`. -/
def SignAfterFind : Prop :=
  ∀ (key : IdealKey) (w : World C) (e : LeafIndex) (m : Message) (found : Found),
    w.signer.key = key → w.signer.secretKey.publicParam = key.publicParam →
    KeyCacheReplay key w → TreeReplay key w → FindReplay w →
    w.r.finds e = some (some found) → (∃ x, w.r.trees (Tsig.treeOf e) = some (some x)) →
    w.r.bound e = some m →
      ∀ result ∈ support ((simulateQ HashSpec.randomOracle (Internal.signWithTrials Unforgeability.H
          (key.prf Unforgeability.H) w.signer.secretKey e m (hashTrials Unforgeability.H))).run w.cache),
        (∃ signature, result.1.1 = .ok signature ∧ signature.bottom.randomizer = found.1) ∧
          ∀ t ∈ result.1.2.cache, Resolves result.2 (treeComputation key result.1.2 t.index) t

/-- The kept `sign` after a successful `find` is a signature with the randomizer of `find`. It is
the form of `FindThenSign` on a world. -/
def FindSignInv (w : World C) : Prop :=
  ∀ e found kept, w.r.finds e = some (some found) → w.r.signs e = some kept →
    ∃ signature, kept = some signature ∧ signature.bottom.randomizer = found.1

/-- `FindThenSign` follows from `FindSignInv` at the end of each reachable run. -/
theorem findThenSign_of_reachable (A : Tsig.Adversary HashSpec C)
    (h : ∀ trace, Reachable A trace → ∃ w, FindSignInv (C := C) w ∧ trace.state = w.r) :
    ∀ trace, Reachable A trace → ∀ e found kept, trace.state.finds e = some (some found) →
      trace.state.signs e = some kept → ∃ signature, kept = some signature ∧
        signature.bottom.randomizer = found.1 := by
  intro trace htrace e found kept hfind hsign
  obtain ⟨w, hw, hstate⟩ := h trace htrace
  rw [hstate] at hfind hsign
  exact hw e found kept hfind hsign

end ThresholdLeanXmss.Reduction.StagedRun
