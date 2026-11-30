module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplaySteps
public import ThresholdLeanXmss.Proofs.Bytes.TreeRefinement

/-!
# The canonical signature and the replay facts for the staged hop

- `canonicalInvariant : CanonicalInvariant C`. The kept signature is the fixed result of `cold`, and
  the signature of the staged signer after the game is the same fixed result.
- `signAfterFind : SignAfterFind`, the statement of `StagedReplayInterface.lean`.
- `signAfterFind_chains`: `sign` after a successful `find` and tree gives the randomizer of `find`
  and the fixed chain values at its codeword.
- `honestSignature_eq_cold`: with a fixed hash that agrees with the random oracle, the honest result
  of the threshold dealer is the result of `cold`, also when it fails.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFacts

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (IdealKey StateA signFrom signWithTrials_eq_signFrom)
open LeanXmssStaged.CappedChain (KeptResolve)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun

variable {C : Committee}

-- A hypothesis `z ∈ support prog` used as a term makes Lean unfold the whole program otherwise.
attribute [local irreducible] MonadAttach.support

/-! ## The canonical signature -/

/-- **`CanonicalInvariant`.** -/
theorem canonicalInvariant : CanonicalInvariant C := by
  intro A trace h σ hbound hsign
  obtain ⟨w, ⟨-, hw⟩, hstate, -, cache, hv, result, hres, hcanon⟩ := replayInv_reachable A trace h
  rw [hstate] at hbound hsign
  obtain ⟨m, hb, hsaved⟩ := hw.saved _ σ hsign
  rw [hbound, Option.some.injEq] at hb
  subst hb
  have hle₁ := (LeanXmssStaged.run_liftM_hash (LeanXmssStaged.verifyA Unforgeability.H trace.publicKey trace.output.message
    trace.output.signature) w.cache (trace.verified, cache) hv).1
  obtain ⟨hle₂, hrun, -⟩ := LeanXmssStaged.run_liftM_hash (Internal.signWithTrials Unforgeability.H
    (w.signer.key.prf Unforgeability.H) w.signer.secretKey trace.forgery.signature.leafIndex trace.forgery.message
    (hashTrials Unforgeability.H)) cache result hres
  have hcold := cold_of_resolves (keptResolve_mono hw.keyCache (hle₁.trans hle₂)) hrun
  rw [hcanon, hcold.unique (hsaved.mono (hle₁.trans hle₂))]
  rfl

/-! ## `sign` after `find` -/

/-- A fixed `sign` keeps the replay of the kept trees. -/
theorem keptResolve_sign {c : HashSpec.QueryCache} {st : StateA} {e : LeafIndex} {m : Message}
    {out : Except XmssError Signature × SecretKey} (hkept : KeptResolve c st.key st.secretKey)
    (hout : Resolves c (Internal.signWithTrials Unforgeability.H (st.key.prf Unforgeability.H) st.secretKey e m
      (hashTrials Unforgeability.H)) out) :
    KeptResolve c st.key out.2 := by
  rw [signWithTrials_eq_signFrom] at hout
  obtain ⟨found, -, hout⟩ := hout.of_bind
  exact (hkept.afterSearch e found out hout).2.2

/-- **`SignAfterFind` holds.** -/
theorem signAfterFind : SignAfterFind (C := C) := by
  intro key w e m found hkey hparam hkept htree hfind hfindw ⟨x, hx⟩ hbound result hresult
  subst hkey
  obtain ⟨m', hb, -, hsearch⟩ := hfind e found hfindw
  rw [hbound, Option.some.injEq] at hb
  subst hb
  obtain ⟨t, ⟨top, htop⟩, ht⟩ := htree _ x hx
  have hle := cache_le_of_run _ _ _ hresult
  have hres := resolves_of_run _ _ _ hresult
  have hkept' := keptResolve_mono hkept hle
  obtain ⟨σ, hok, hrand, -⟩ := sign_of_find hparam hkept' (hsearch.mono hle) (ht.mono hle) htop hres
  exact ⟨⟨σ, hok, hrand⟩, keptResolve_sign hkept' hres⟩

/-- **The chains of `sign` after `find`.** On a world with the replay facts, a run of `sign` at a leaf
index with a successful `find` `(r, d)` and a kept tree gives a signature with the randomizer `r` and
with the fixed chain values at `d`. -/
theorem signAfterFind_chains {w : StagedRun.World C} (hw : Replay w) {e : LeafIndex} {m : Message}
    {r : Randomizer} {d : Vector (Fin CHAIN_LENGTH) V} {x : Tsig.BottomTree × Digest}
    (hfind : w.r.finds e = some (some (r, d))) (htree : w.r.trees (Tsig.treeOf e) = some (some x))
    (hbound : w.r.bound e = some m)
    (z : (Except XmssError Signature × SecretKey) × HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ HashSpec.randomOracle (Internal.signWithTrials Unforgeability.H
      (w.signer.key.prf Unforgeability.H) w.signer.secretKey e m (hashTrials Unforgeability.H))).run w.cache)) :
    ∃ σ, z.1.1 = .ok σ ∧ σ.bottom.randomizer = r ∧
      Resolves z.2 (chainVector w.signer.key e d) σ.bottom.chainValues := by
  obtain ⟨m', hb, -, hsearch⟩ := hw.finds e (r, d) hfind
  rw [hbound, Option.some.injEq] at hb
  subst hb
  obtain ⟨t, hbuild, hreply⟩ := hw.trees _ _ htree
  obtain ⟨top, htop⟩ := (treeReply_answer hreply).2 ⟨_, rfl⟩
  have hle := cache_le_of_run _ _ _ hz
  exact sign_of_find hw.param (keptResolve_mono hw.keyCache hle) (hsearch.mono hle) (hbuild.mono hle) htop
    (resolves_of_run _ _ _ hz)

/-! ## The honest result of the threshold dealer -/

/-- **The honest result is `cold`.** With a fixed hash that agrees with a total answer function on
each lane input, a dealer whose derivations are the ideal key, and a key related to the dealer, the
honest result of the dealer is the result of `cold` under that answer function. -/
theorem honestSignature_eq_cold {oracle : QueryImpl HashSpec Id} {h : Tsig.Hash C Id} {dealer : Tsig.Dealer C}
    {k : IdealKey} {sk : SecretKey}
    (hlanes : ∀ x, h.lanes x = evalWithAnswerFn oracle (Unforgeability.H x))
    (hprf : Tsig.dealerPrf h dealer = k.prf h.lanes)
    (hrel : Tsig.RelatedKey h dealer { sk with schemeSeed := ⟨0, 0, 0, 0⟩, cache := [] })
    (e : LeafIndex) (m : Message) :
    (Tsig.honestSignature h dealer e m).run = (evalWithAnswerFn oracle (cold k sk.publicParam sk.top e m)).toOption := by
  rw [Tsig.honestSignature_eq_signWithTrials (hash := h) (dealer := dealer) hrel e m, hprf]
  unfold cold
  rw [evalWithAnswerFn_map, Xmss.signWithTrials_map_monad (m' := Id)
    (fun {β} (x : OracleComp HashSpec β) => (evalWithAnswerFn oracle x : Id β))
    (fun _ => rfl) (fun x f => evalWithAnswerFn_bind oracle x f)]
  have hH : (fun x => evalWithAnswerFn oracle (Unforgeability.H x)) = h.lanes := funext fun x => (hlanes x).symm
  have hP : (fun P a s => evalWithAnswerFn oracle (k.prf Unforgeability.H P a s)) = k.prf h.lanes := by
    funext P a s
    cases a <;> simp only [IdealKey.prf, evalWithAnswerFn_pure, hlanes] <;> rfl
  simp only [hH, hP]
  rfl

end ThresholdLeanXmss.Reduction.ReplayFacts
