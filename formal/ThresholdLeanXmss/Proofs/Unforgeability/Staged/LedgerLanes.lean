module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointClassify
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTransport

/-!
# Proofs: the two lanes of a classified signature and a clean structural start

A classified signature is in one of the two lanes at its two decodes, for each ledger.
A structural collision of the classification is fresh after a start with no structural collision.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (Concrete.CacheView.encodingHash Concrete.CacheView.topEncodingHash HashSpec
    OracleWorld Rom.AdaptiveFreshDigestCollisionWith SigningCacheTrace TargetSum.decodeDigest
    keygenStructuralTargetInput topKeyOf xmssRom_cache_le)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The two lanes -/

/-- **A classified signature is in one of the two lanes at its two decodes**, for each ledger.

The ledger gives no bound here. A ledger that has no entry puts each encoding collision in the
first lane. -/
theorem twoLanes_of_classified (bindings : SigningCacheTrace) (r : Outcome) (v : View)
    (hv : v ∈ support trajectoryProgrammedGlobalChainKeygen) (s : Xmss.Signature)
    (h : ClassifiedSignature r v s) :
    let e := toLeafIndex s.leafIndex
    let f := toSignature s
    let p := v.secretKey.parameter
    ∃ bot enc, TargetSum.decodeDigest (Concrete.CacheView.encodingHash r.2 p e
      (toMessage r.1.2.1.1.message, f.randomness)) = some bot ∧
      TargetSum.decodeDigest (Concrete.CacheView.topEncodingHash r.2 p (topKeyOf e)
        (forgedBottomRoot r.2 p e bot f, f.top.randomness)) = some enc ∧
      TwoLanes bindings r v s bot enc := by
  intro e f p
  obtain ⟨-, -, ⟨mid, hmid, hverify⟩, bot, enc, hbot, henc, hhonest, htop⟩ := h
  obtain ⟨bot', enc', hbot', henc', hsplit, -⟩ := winPost_of_verify v hv mid r.2 hmid
    (releaseEntries r.1.2.1.2) e (toMessage r.1.2.1.1.message) f hverify
  cases Option.some.inj (hbot'.symm.trans hbot)
  cases Option.some.inj (henc'.symm.trans henc)
  refine ⟨bot, enc, hbot, henc, ?_⟩
  rcases hsplit with hh | ⟨ev, hev⟩
  · rcases hhonest hh with hhidden | hencoding | hcollision
    · exact Or.inl (Or.inl (Or.inl hhidden))
    · by_cases hcached : ∃ t ∈ bindings, t.CachedSelectionCollision v.secretKey r.2
      · exact Or.inr (Or.inl ⟨hencoding, hcached⟩)
      · exact Or.inl (Or.inr ⟨hencoding, fun h => hcached h.2⟩)
    · exact Or.inr (Or.inr hcollision)
  · rcases htop ev hev with hhidden | hcollision
    · exact Or.inl (Or.inl (Or.inr hhidden))
    · exact Or.inr (Or.inr hcollision)

/-! ## A clean structural start -/

/-- The prepared start adds no fresh collision against the structural targets of the view. -/
def CleanStructuralWarmStart (j : StartLaw) : Prop :=
  ∀ z ∈ support j,
    ¬ Rom.AdaptiveFreshDigestCollisionWith z.2.cache z.1.2
      (keygenStructuralTargetInput z.2.secretKey z.2.cache)

/-- **A structural collision is fresh after a clean structural start.**

The target stays the target of the model key generation. -/
theorem structuralCollision_of_cleanStart {j : StartLaw} (hclean : CleanStructuralWarmStart j)
    {z : Input × View} (hz : z ∈ support j) {final : QueryCache HashSpec}
    (hbase : z.2.cache ≤ z.1.2) (hwarm : z.1.2 ≤ final)
    (h : Rom.AdaptiveFreshDigestCollisionWith z.2.cache final
      (keygenStructuralTargetInput z.2.secretKey z.2.cache)) :
    Rom.AdaptiveFreshDigestCollisionWith z.1.2 final
      (keygenStructuralTargetInput z.2.secretKey z.2.cache) :=
  adaptiveFreshDigestCollisionWith_of_clean hbase hwarm (hclean z hz) h

/-- **A structural collision of a prepared run is fresh after its start.**

The start is a result of the start law with the view of the run, and its cache is below the final
cache. -/
theorem structuralCollision_preparedRun {j : StartLaw} (hj : Starts j)
    (hclean : CleanStructuralWarmStart j) {α β : Type}
    (main : PublicKeyA → OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × SLog → OracleComp OracleWorld β)
    (z : (((PublicKeyA × StateE) × (α × SLog) × β) × QueryCache HashSpec) × View)
    (hz : z ∈ support (preparedRun j main post))
    (h : Rom.AdaptiveFreshDigestCollisionWith z.2.cache z.1.2
      (keygenStructuralTargetInput z.2.secretKey z.2.cache)) :
    ∃ x : Input, (x, z.2) ∈ support j ∧ z.2.cache ≤ x.2 ∧ x.2 ≤ z.1.2 ∧
      Rom.AdaptiveFreshDigestCollisionWith x.2 z.1.2
        (keygenStructuralTargetInput z.2.secretKey z.2.cache) := by
  simp only [preparedRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨x, v⟩, hx, r, hr, rfl⟩ := hz
  have hbase : v.cache ≤ x.2 := (hj.2.2 _ hx).1.2.1
  have hwarm : x.2 ≤ r.2 := xmssRom_cache_le _ x.2 r hr
  exact ⟨x, hx, hbase, hwarm, structuralCollision_of_cleanStart hclean hx hbase hwarm h⟩

end LeanXmssStaged.CappedChain
