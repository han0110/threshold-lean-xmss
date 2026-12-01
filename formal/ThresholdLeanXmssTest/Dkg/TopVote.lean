module

public import ThresholdLeanXmssDkg.Proofs.Ceremony

/-!
# Test: two top outputs with one vote and two sets of chain ends

The two outputs have the same leaves and root and different chain ends.
Their votes are the same hash call, and the test before the vote flags them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-- The chain ends with all values zero. -/
def zeroEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT) := Vector.replicate _
    (Vector.replicate V ⟨0, 0⟩)

/-- The chain ends with the value one at chain 0 of top key 0. -/
def otherEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT) := zeroEnds.set 0
    (Vector.replicate V ⟨1, 0⟩)

theorem zeroEnds_ne_otherEnds : zeroEnds ≠ otherEnds := by
  intro h
  have := congrArg (fun ends : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT) =>
      (ends[0]'(by decide))[0]'(by decide)) h
  simp [zeroEnds, otherEnds] at this

/-- The two outputs have one vote, the same hash call on the leaves and the root. -/
theorem treeVote_zeroEnds_otherEnds (hash : Hash C (OracleComp (unifSpec + hs))) (root : Digest)
    (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) :
    treeVote hash .top (.top ⟨zeroEnds, root⟩ leaves) = treeVote hash .top
        (.top ⟨otherEnds, root⟩ leaves) := rfl

/-- The test before the vote flags the two outputs, on each path of the hash calls, when two honest
operators hold them. -/
theorem wrongOutput_zeroEnds_otherEnds (hash : Hash C (OracleComp (unifSpec + hs)))
    (D : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) (outputs : C.Party → Option TreeOutput) (i j : C.Party)
    (hi : i ∉ D.1) (hj : j ∉ D.1) (root : Digest) (leaves : Vector Digest (2 ^ LAYER_HEIGHT))
    (houti : outputs i = some (.top ⟨zeroEnds, root⟩ leaves))
    (houtj : outputs j = some (.top ⟨otherEnds, root⟩ leaves))
    (b : Bool) (hb : b ∈ support (wrongOutput hash.toHash D keys .top outputs)) : b = true :=
  wrongOutput_of_two_outputs hash.toHash D keys .top outputs i j hi hj (by simp [houti])
      (by simp [houtj])
    (by
      rw [houti, houtj]
      intro h
      simp only [Option.some.injEq, TreeOutput.top.injEq, Tsig.TopTree.mk.injEq] at h
      exact zeroEnds_ne_otherEnds h.1.1) b hb

end ThresholdLeanXmss.Dkg
