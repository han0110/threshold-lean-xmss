import ThresholdLeanXmssDkg.Proofs.Encoding

/-!
# Test: the byte layouts of the setup hashes

The padding alias, a malformed commit input, the quorum alias above 32 operators, and a vector
of the top vote.
-/

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput)

variable {C : Committee}


/-- The padding alias.
Two lists of bits of two lengths are one list of words, so they are one byte input of a hash of
words. -/
example : packBits [0] = packBits [0, 0] := by decide

/-- The words keep a list of bits of a fixed length that is a multiple of 64. -/
example : packBits [1] ≠ packBits [0, 1] := by decide

-- The words of 130 bits are the words of their blocks of 64 bits, as `List.toChunks 64` cuts them.
#guard
  let bits : List Bit := (List.range 130).map fun k => ((k % 3 : ℕ) : Bit)
  packBits bits == (bits.toChunks 64).map wordOfBits

/-- Eight bytes alias the indices `0` and `2^64`, and the expansion inputs of the two differ. -/
example : u64Bytes 0 = u64Bytes (2 ^ 64) := by decide

example (key : Seed) : expandInput key 0 ≠ expandInput key (2 ^ 64) := fun h => by
  simpa using (expandInput_inj h).2

/-- The coin inputs of the tags `0` and `2^64` differ. -/
example (values : List Bit) : coinKeyInput 0 0 values ≠ coinKeyInput
    (2 ^ 64) 0 values := fun h => by
  simpa using (coinKeyInput_inj h).1

/-- A commit input with one byte more than a reveal has is malformed, so it has no reveal. -/
example (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    decodeCommit phase i j (commitBytes phase i j reveal ++ [0]) = none := by
  refine decodeCommit_eq_none phase i j _ fun reveal' h => ?_
  have := congrArg List.length h
  simp only [List.length_append, length_commitBytes, List.length_cons, List.length_nil] at this
  omega

/-- The committee of 35 operators, above the limit. -/
def committee35 : Committee := ⟨18, by decide⟩

/-- The mask alias above the limit.
Two quorums of 18 of 35 operators have one quorum encoding. -/
example : ∃ J J' : committee35.Quorum, J ≠ J' ∧ Tsig.quorumBytes J = Tsig.quorumBytes J' := by
  refine ⟨⟨Finset.univ.filter fun j => j.val < 17 ∨ j.val = 32, by decide⟩,
    ⟨Finset.univ.filter fun j => j.val < 17 ∨ j.val = 33, by decide⟩, by decide, by decide +kernel⟩

/-- A top vote vector of the specification.
The leaf of key `k` has the lanes `(k, 2k + 1)`, and the root has the lanes `(7, 9)`.
The length, the first 35 bytes, the last 18 bytes and a sum of all bytes with their positions
agree with a Python program that writes `tag ‖ 1 ‖ leaves ‖ root`. -/
def topVoteVector : HashInput :=
  voteTopBytes (Vector.ofFn fun k => ⟨UInt64.ofNat k.val, UInt64.ofNat (2 * k.val + 1)⟩) ⟨7, 9⟩

#guard topVoteVector.length == 1048625
#guard topVoteVector.take 35 == [116, 104, 108, 120, 109, 115, 115, 45, 118, 111, 116, 101, 95, 95,
    95, 95, 95, 95,
  95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1, 0, 0]
#guard topVoteVector.drop (1048625 - 18) == [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]
#guard topVoteVector.zipIdx.foldl (fun sum entry => (sum + (entry.2 + 1) * entry.1.toNat) %
    (2 ^ 61 - 1)) 0 ==
  19775034149251

end ThresholdLeanXmss.Dkg
