module

public import ThresholdLeanXmssDkg.Proofs.Base.DkgClaims
public import ThresholdLeanXmssDkg.Proofs.Base.Reductions

/-!
# The streams of the keys that the coalition knows

The streams of one call under the keys that the coalition knows.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The streams of one call under the keys that the coalition knows and an honest receiver holds, at
the `count` positions. The terms have a corrupt holder and a holder that is an honest receiver.
Pair stream `(j, i)` is the stream of a corrupt operator `j` and an honest receiver `i`. -/
def knownStreams {R : Type} [Zero R] (D : C.Coalition) (receivers : Finset C.Party)
    (codec : Codec (RoSpec hs C) C E R) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (ρ idx count : ℕ) :
    OracleComp (LocalSpec hs C) (Shares C R × (C.Party → C.Party → ℕ → R)) := do
  let r ← C.terms.mapM fun T =>
    if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T then
      codec.draw (.term T) (term T) ρ idx count
    else pure fun _ => 0
  let Z ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
      let p := C.pairOf i j (fun e => h.2.1 (e ▸ h.1))
      codec.draw (.pair p) (pair p) ρ idx count
    else pure fun _ => 0
  pure (fun T g => if g < count then (r.getD (C.terms.idxOf T) fun _ => 0) g else 0,
    fun j i g => if g < count then ((Z.getD j.val []).getD i.val fun _ => 0) g else 0)

end ThresholdLeanXmss.Dkg
