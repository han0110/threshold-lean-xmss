module

public import ThresholdLeanXmssDkg.Proofs.Game
public import EthLib.Cryptography.Proofs.Xmss.QueryBound
public import ThresholdLeanXmssDkg.Proofs.Encoding

/-!
# Proofs: the outputs of the ceremonies

The index of each job of a top and a bottom ceremony, which `ceremonyOutput` reads.
A top output carries the opened chain ends and the leaves that the operator computes from them.
The vote covers the leaves and the root, and the test before the vote compares the whole output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec

/-! ## Lists of blocks of one length -/

/-- Entry `m i + j` of a flat map of blocks of length `m` is entry `j` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ x, (f x).length = m)
    (L : List α) (i j : ℕ) (hj : j < m) : (L.flatMap f)[m * i + j]? = L[i]?.bind fun x =>
        (f x)[j]? := by
  induction L generalizing i with
  | nil => simp
  | cons x L ih =>
      rw [List.flatMap_cons]
      cases i with
      | zero =>
          rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (show j <
              (f x).length by rw [hf]; exact hj)]
          simp
      | succ i =>
          rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf, show m *
              (i + 1) + j - m = m * i + j by
            rw [Nat.mul_succ]; omega]
          simpa using ih i

theorem getElem?_finRange_fin {n : ℕ} (i : Fin n) : (List.finRange n)[i.val]? = some i := by
  simp

/-! ## The jobs of the ceremonies -/

/-- Job `V b + l` of the top ceremony gives chain `l` of top key `b`. -/
theorem getElem?_topJobs (b : Fin (2 ^ LAYER_HEIGHT)) (l : Fin V) :
    topJobs[V * b.val + l.val]? = some ⟨.chainEnd (topKey b) l, [.chain .top (topKey b) l
        (digit 0)]⟩ := by
  rw [topJobs, getElem?_flatMap_const _ V (by simp) _ _ _ l.isLt, getElem?_finRange_fin]
  simp

/-- The row jobs of a bottom ceremony. -/
theorem length_bottomRows (b : Fin (2 ^ LAYER_HEIGHT)) :
    ((List.finRange (2 ^ LAYER_HEIGHT)).flatMap fun k => (List.finRange V).map fun l =>
      let e := Tsig.bottomKey b k
      (⟨.chainRow e l, [.chain .bottom e l (digit 0), .chain .bottom e l
          (digit 1), .chain .bottom e l (digit 2)]⟩ :
        Job)).length = V * 2 ^ LAYER_HEIGHT := by
  rw [ThresholdLeanXmss.Dkg.length_flatMap_eq _ V (by simp), List.length_finRange]

/-- Job `V k + l` of bottom ceremony `b` gives the row of chain `l` of bottom key `k`. -/
theorem getElem?_bottomJobs_row (b k : Fin (2 ^ LAYER_HEIGHT)) (l : Fin V) :
    (bottomJobs b)[V * k.val + l.val]? = some ⟨.chainRow (Tsig.bottomKey b k) l,
      [.chain .bottom (Tsig.bottomKey b k) l (digit 0), .chain .bottom (Tsig.bottomKey b k) l
          (digit 1),
        .chain .bottom (Tsig.bottomKey b k) l (digit 2)]⟩ := by
  have hlt : V * k.val + l.val < V * 2 ^ LAYER_HEIGHT := by
    have := k.isLt; have := l.isLt; nlinarith
  rw [bottomJobs, List.append_assoc, List.getElem?_append_left
      (by rw [length_bottomRows]; exact hlt),
    getElem?_flatMap_const _ V (by simp) _ _ _ l.isLt, getElem?_finRange_fin]
  simp

/-- Job `V 2^16 + k` of bottom ceremony `b` gives the commitment of bottom key `k`. -/
theorem getElem?_bottomJobs_commitment (b k : Fin (2 ^ LAYER_HEIGHT)) :
    (bottomJobs b)[V * 2 ^ LAYER_HEIGHT + k.val]? =
      some ⟨.commitment (Tsig.bottomKey b k), [.randomizer .bottom (Tsig.bottomKey b k)]⟩ := by
  rw [bottomJobs, List.append_assoc, List.getElem?_append_right (by rw [length_bottomRows]; omega),
    length_bottomRows, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp)]
  simp

/-- Job `V 2^16 + 2^16` of bottom ceremony `b` gives the randomizer value of top key `b`. -/
theorem getElem?_bottomJobs_randomizer (b : Fin (2 ^ LAYER_HEIGHT)) :
    (bottomJobs b)[V * 2 ^ LAYER_HEIGHT + 2 ^ LAYER_HEIGHT]? = some ⟨.randomizer, [.randomizer .top
        (topKey b)]⟩ := by
  rw [bottomJobs, List.getElem?_append_right (by rw [List.length_append, length_bottomRows]; simp)]
  simp [Nat.mul_comm]

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The top output -/

attribute [local irreducible] LAYER_HEIGHT in
/-- A top output costs at most `2 * 2^16 - 1` hash calls, one for each of the `2^16` leaves and one
for each of the `2^16 - 1` nodes, when each call of `hash.lanes` makes at most one counted
query. -/
theorem isQueryBoundP_topOutputOf {κ : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]
    (hash : Tsig.Hash C (OracleComp spec)) (hlanes : ∀ x, IsQueryBoundP (hash.lanes x) p 1)
    (publicParam : PublicParam) (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    IsQueryBoundP (topOutputOf hash publicParam chainEnds) p (2 * 2 ^ LAYER_HEIGHT - 1) := by
  have hcharge := fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hlanes x)
  have hleaf : ∀ b : Fin (2 ^ LAYER_HEIGHT),
      IsQueryBoundP (otsLeafHash hash.lanes publicParam .top
          (UInt32.ofNat b.val) chainEnds[b]) p 1 := fun b =>
    (isQueryBoundP_iff_isChargeBound p _ _).2 (isChargeBound_otsLeafHash
        (w := fun _ => 1) hcharge _ _ _ _)
  have hnode : ∀ q a b, IsQueryBoundP (nodeHash hash.lanes publicParam .top q a b) p 1 := fun q a b
      =>
    (isQueryBoundP_iff_isChargeBound p _ _).2 (isChargeBound_nodeHash
        (w := fun _ => 1) hcharge _ _ _ _ _)
  have hroot : ∀ leaves : Vector Digest (2 ^ LAYER_HEIGHT),
      IsQueryBoundP (Merkle.node (nodeHash hash.lanes publicParam .top) (fun e => pure
          (leaves[e]?.getD ⟨0, 0⟩))
        ⟨LAYER_HEIGHT, 0⟩) p (2 ^ LAYER_HEIGHT * (0 + 1) - 1) := fun leaves =>
    Merkle.isQueryBoundP_node (fun _ => isQueryBoundP_pure p _ 0) hnode ⟨LAYER_HEIGHT, 0⟩
  have hleaves : IsQueryBoundP (topLeaves hash publicParam chainEnds) p (2 ^ LAYER_HEIGHT * 1) :=
    isQueryBoundP_ofFnInOrder _ _ hleaf
  unfold topOutputOf Merkle.root
  refine IsQueryBoundP.mono (isQueryBoundP_bind hleaves fun leaves _ =>
    isQueryBoundP_bind (hroot leaves) fun root _ => isQueryBoundP_pure p _ 0) ?_
  have : 1 ≤ 2 ^ LAYER_HEIGHT := Nat.one_le_two_pow
  omega

/-- Two honest operators with two different outputs make the test before the vote answer `true`, on
each path of the hash calls. -/
theorem wrongOutput_of_two_outputs (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (D : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) (outputs : C.Party → Option TreeOutput)
        (i j : C.Party)
    (hi : i ∉ D.1) (hj : j ∉ D.1) (hsi : (outputs i).isSome) (hsj : (outputs j).isSome)
        (hne : outputs i ≠ outputs j)
    (b : Bool) (hb : b ∈ support (wrongOutput hash D keys tree outputs)) : b = true := by
  have key : ∀ reference : Option TreeOutput,
      decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ reference) = true := fun reference =>
          by
    refine decide_eq_true ?_
    by_cases h : outputs i = reference
    · exact ⟨j, hj, hsj, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨i, hi, hsi, h⟩
  cases tree <;>
    · simp only [wrongOutput, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
        exists_prop] at hb
      obtain ⟨top, -, reference, -, rfl⟩ := hb
      exact key reference

end ThresholdLeanXmss.Dkg
