module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Scan.SignStep

/-!
# Proofs: the staged signer of the model, with the search at the binding of the message

In this model, the binding of a message draws a uniform base `R_0`, runs the search and keeps the
result. Each later request replays the kept result, and the binding has the selection bound of
`Ghost.sign_select_le`. The replies of this model differ from those of `answerA`, and
`Proofs/Unforgeability/Staged/Handlers.lean` has the matched handlers.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged

open XmssSecurity (ChainIndex Concrete.bottomRootNode Concrete.precomputedCappedSign
    Concrete.precomputedSignBoundedAttempts Concrete.signingRandomness
    Concrete.signingRandomness_eq Concrete.topPart Concrete.topSignedAt Digest Encoding
    Ghost.scanStatus_eq Ghost.scan_landing_eq HashSpec LayerSignature LeafIndex Message
    OracleWorld Partner.IsHit Partner.W Partner.isHit_iff Randomness Scan.scanStatus
    Scan.selection_uniform_eq SecretKey Signature TopIndex chainLength digestBits lifetime romImpl
    signingAttemptLimit topLifetime treeHeight)

/-- A request to the staged signer of the model. -/
inductive ModelRequest
  | tree (key : TopIndex)
  | opening (leafIndex : LeafIndex) (message : Message)
  | find (leafIndex : LeafIndex) (message : Message)
  | sign (leafIndex : LeafIndex) (message : Message)

/-- The public data of a bottom tree in the model.

These are the chain ends of its keys, its root and the top signature of the root. -/
structure ModelTreeData where
  chainEnds : Fin topLifetime → ChainIndex → Digest
  root : Digest
  topSignature : LayerSignature

/-- An answer of the staged signer of the model. -/
inductive ModelAnswer
  | tree (data : ModelTreeData)
  | opening (base : Randomness)
  | found (randomness : Randomness)
  | signature (signature : Signature)

/-- What the binding of a leaf index keeps: the message, the base and the result of the search. -/
structure Binding where
  message : Message
  base : Randomness
  result : Option Signature

/-- The state of the staged signer of the model. -/
structure ModelState where
  secretKey : SecretKey
  binding : LeafIndex → Option Binding

/-- The binding: a uniform base, then at most `A_max` trials, as the one-step signer does. -/
noncomputable def bindLeaf (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    OracleComp OracleWorld Binding := do
  let base ← liftM Concrete.signingRandomness
  let result ← Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base
    signingAttemptLimit 0
  return ⟨message, base, result⟩

/-- The signature of a binding, if the top signature of its tree exists. -/
def Binding.signature (secretKey : SecretKey) (leafIndex : LeafIndex) (binding : Binding) :
    Option Signature :=
  if Concrete.topSignedAt secretKey leafIndex then binding.result else none

/-- The state with a new binding. -/
def ModelState.bind (st : ModelState) (leafIndex : LeafIndex) (binding : Binding) : ModelState :=
  { st with binding := Function.update st.binding leafIndex (some binding) }

/-- The binding of a leaf index for a message: the kept one, or a new one. -/
noncomputable def ModelState.binding? (st : ModelState) (leafIndex : LeafIndex)
    (message : Message) :
    OracleComp OracleWorld (Option (Binding × ModelState)) :=
  match st.binding leafIndex with
  | some binding => pure (if binding.message = message then some (binding, st) else none)
  | none => (fun binding => some (binding, st.bind leafIndex binding)) <$>
      bindLeaf st.secretKey leafIndex message

/-- Key `k` of bottom tree `key`. -/
def leafOfTreeKey (key : TopIndex) (k : Fin topLifetime) : LeafIndex :=
  ⟨topLifetime * key.val + k.val, by
    have hkey := key.isLt
    have hk := k.isLt
    simp only [lifetime, topLifetime, treeHeight, Nat.reducePow, Nat.reduceMul] at hkey hk ⊢
    omega⟩

/-- The chain ends, the root and the top signature of bottom tree `key`, read from the tables. -/
def treeData (secretKey : SecretKey) (key : TopIndex) : ModelTreeData where
  chainEnds k chain := secretKey.chainValue (leafOfTreeKey key k) chain
    ⟨chainLength - 1, by decide⟩
  root := secretKey.treeValue ⟨treeHeight, by decide⟩ (Concrete.bottomRootNode key)
  topSignature := Concrete.topPart secretKey key

-- `opening` returns the base, so the adversary can compute every trial digest after it.
-- `find` and `sign` replay the kept result, with no oracle call and no change of state.
-- The charge of the queries between the binding and `sign` is not proved here.
/-- The staged signer of the model. -/
noncomputable def modelAnswer (st : ModelState) :
    ModelRequest → OracleComp OracleWorld (Option ModelAnswer × ModelState)
  | .tree key =>
      pure ((st.secretKey.topSigned key).map
        (fun _ => .tree (treeData st.secretKey key)), st)
  | .opening leafIndex message => do
      let some (binding, st) ← st.binding? leafIndex message | pure (none, st)
      pure (some (.opening binding.base), st)
  | .find leafIndex message =>
      match st.binding leafIndex with
      | some binding =>
          pure (if binding.message = message then binding.result.map
              (.found ·.randomness) else none,
            st)
      | none => pure (none, st)
  | .sign leafIndex message => do
      let some (binding, st) ← st.binding? leafIndex message | pure (none, st)
      pure ((binding.signature st.secretKey leafIndex).map .signature, st)

/-! ## The binding is the one-step signer -/

/-- The signature of a new binding has the law of the one-step signer of the model. -/
theorem signature_bindLeaf (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    Binding.signature secretKey leafIndex <$> bindLeaf secretKey leafIndex message =
      Concrete.precomputedCappedSign secretKey leafIndex message := by
  rw [Concrete.precomputedCappedSign, bindLeaf]
  simp only [map_bind, map_pure, Binding.signature]

/-- **The binding selects a cached hit `y` with probability at most `W y / 2^128`.**

It is the bound of the one-step signer, `Ghost.sign_select_le`, at the binding request. -/
theorem bindLeaf_select_le (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (cache : QueryCache HashSpec) (ρ : Randomness)
    (hy : Partner.IsHit cache secretKey.parameter leafIndex (message, ρ)) :
    Pr{let r ← (simulateQ romImpl (bindLeaf secretKey leafIndex message)).run cache}[
        ∃ s, r.1.result = some s ∧ s.randomness = ρ] ≤
      Partner.W cache secretKey.parameter leafIndex (message, ρ) *
        ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsample :
      (simulateQ romImpl (liftM Concrete.signingRandomness)).run cache =
        (fun base => (base, cache)) <$> Concrete.signingRandomness := by
    change (simulateQ (unifFwdImpl HashSpec +
        (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM Concrete.signingRandomness)).run cache = _
    exact roSim.run_liftM (hashSpec := HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      Concrete.signingRandomness cache
  have hstatus : Scan.scanStatus secretKey leafIndex message cache ρ = .hit := by
    rw [Ghost.scanStatus_eq]; exact (Partner.isHit_iff (message, ρ)).mp hy
  rw [bindLeaf, simulateQ_bind, StateT.run_bind, hsample, Concrete.signingRandomness_eq,
    bind_map_left]
  refine le_trans (le_of_eq ?_)
    ((Scan.selection_uniform_eq secretKey leafIndex message cache ρ hstatus).le.trans (le_of_eq ?_))
  · rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun base => congrArg (_ * ·) ?_
    rw [simulateQ_bind, StateT.run_bind]
    simp only [simulateQ_pure, StateT.run_pure]
    rw [bind_pure_comp, prEvent_map]
  · rw [Ghost.scanStatus_eq, Partner.W, ← Ghost.scan_landing_eq]
    congr 1

/-! ## A `tree` answers only with a top signature -/

/-- A failed top grind answers nothing and keeps the state. -/
theorem modelAnswer_tree_none (st : ModelState) (key : TopIndex)
    (h : st.secretKey.topSigned key = none) :
    modelAnswer st (.tree key) = pure (none, st) := by
  simp [modelAnswer, h]

/-- With a top signature, `tree` answers the data of the tree and keeps the state. -/
theorem modelAnswer_tree_some (st : ModelState) (key : TopIndex) (signed : Randomness × Encoding)
    (h : st.secretKey.topSigned key = some signed) :
    modelAnswer st (.tree key) = pure (some (.tree (treeData st.secretKey key)), st) := by
  simp [modelAnswer, h]

/-! ## Every later request replays the binding -/

/-- `find` before the binding has no answer and keeps the state. -/
theorem modelAnswer_find_unbound (st : ModelState) (leafIndex : LeafIndex) (message : Message)
    (h : st.binding leafIndex = none) :
    modelAnswer st (.find leafIndex message) = pure (none, st) := by
  simp [modelAnswer, h]

/-- `find` after the binding returns the kept randomizer, with no oracle call and no change. -/
theorem modelAnswer_find_bound (st : ModelState) (leafIndex : LeafIndex) (binding : Binding)
    (h : st.binding leafIndex = some binding) :
    modelAnswer st (.find leafIndex binding.message) =
      pure (binding.result.map (.found ·.randomness), st) := by
  simp [modelAnswer, h]

/-- `sign` after the binding returns the kept signature, with no oracle call and no change. -/
theorem modelAnswer_sign_bound (st : ModelState) (leafIndex : LeafIndex) (binding : Binding)
    (h : st.binding leafIndex = some binding) :
    modelAnswer st (.sign leafIndex binding.message) =
      pure ((binding.signature st.secretKey leafIndex).map .signature, st) := by
  simp [modelAnswer, ModelState.binding?, h]

/-- `opening` after the binding returns the kept base, with no oracle call and no change. -/
theorem modelAnswer_opening_bound (st : ModelState) (leafIndex : LeafIndex) (binding : Binding)
    (h : st.binding leafIndex = some binding) :
    modelAnswer st (.opening leafIndex binding.message) =
      pure (some (.opening binding.base), st) := by
  simp [modelAnswer, ModelState.binding?, h]

/-- A request for another message at a bound leaf index has no answer and keeps the state. -/
theorem modelAnswer_other_message (st : ModelState) (leafIndex : LeafIndex) (binding : Binding)
    (h : st.binding leafIndex = some binding) (message : Message)
        (hne : binding.message ≠ message) :
    modelAnswer st (.opening leafIndex message) = pure (none, st) ∧
      modelAnswer st (.find leafIndex message) = pure (none, st) ∧
      modelAnswer st (.sign leafIndex message) = pure (none, st) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [modelAnswer, ModelState.binding?, h, hne]

/-- A signature at a bound leaf index has the randomizer that `find` returns. -/
theorem randomness_of_signature (secretKey : SecretKey) (leafIndex : LeafIndex) (binding : Binding)
    (s : Signature) (h : binding.signature secretKey leafIndex = some s) :
    binding.result.map (·.randomness) = some s.randomness := by
  unfold Binding.signature at h
  split_ifs at h
  simp [h]

/-- The first `sign` at an unbound leaf index has the law of the one-step signer. -/
theorem modelAnswer_sign_unbound (st : ModelState) (leafIndex : LeafIndex) (message : Message)
    (h : st.binding leafIndex = none) :
    (fun r => r.1) <$> modelAnswer st (.sign leafIndex message) =
      (Option.map .signature) <$> Concrete.precomputedCappedSign st.secretKey leafIndex
          message := by
  rw [← signature_bindLeaf]
  simp [modelAnswer, ModelState.binding?, h, ModelState.bind, Binding.signature]

/-- No request changes a binding. -/
theorem binding_preserved (st : ModelState) (request : ModelRequest) (leafIndex : LeafIndex)
    (binding : Binding) (h : st.binding leafIndex = some binding)
    (x : Option ModelAnswer × ModelState) (hx : x ∈ support (modelAnswer st request)) :
    x.2.binding leafIndex = some binding := by
  cases request with
  | tree key =>
      simp only [modelAnswer, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact h
  | find e message =>
      simp only [modelAnswer] at hx
      split at hx <;> (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact h)
  | opening e message | sign e message =>
      simp only [modelAnswer, ModelState.binding?] at hx
      by_cases he : e = leafIndex
      · subst he
        simp only [h] at hx
        split_ifs at hx <;> simp_all
      · revert hx
        cases hb : st.binding e with
        | some b =>
            intro hx
            by_cases hm : b.message = message <;> simp_all
        | none =>
            simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
              support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff]
            rintro ⟨b, -, rfl⟩
            simp [ModelState.bind, Function.update_of_ne (Ne.symm he), h]

end LeanXmssStaged
