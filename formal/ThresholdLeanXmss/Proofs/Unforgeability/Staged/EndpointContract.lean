module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.ReleaseRecord
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Handlers
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Adversary
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedGlobalTopGuessOrigin

/-!
# Proofs: the local facts of the endpoint contract of the staged signer

The record reads the log of the actual game through `releaseEntries`.
A reveal-only step is bad exactly when its prefix is bad.
`TreeStepPost` is the postcondition of one `tree` against the monitored state.
A top forgery that verifies has an honest top part or a hidden top event.
`Proofs/Unforgeability/Staged/SourceContract.lean` and `Proofs/Unforgeability/Staged/EndpointSteps.lean` state the contract of the run.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AdaptiveRevealMonitor.State AdaptiveRevealMonitor.State.install ChainIndex
    ChainKey Concrete.CacheReplay.honestTopPath_climbs_to_root
    Concrete.CacheReplay.publicKeyFromCache Concrete.CacheReplay.topPartFromCache
    Concrete.CacheReplay.topTreeNode Concrete.CacheView.chainStep Concrete.CacheView.keyLeafInput
    Concrete.CacheView.leafHash Concrete.CacheView.nodeAt Concrete.CacheView.topChainStep
    Concrete.CacheView.topEncodingHash Concrete.CacheView.topLeafHash Concrete.bottomRoot
    Concrete.honestTopPath Concrete.materializePrecomputation Concrete.rootNode Concrete.topPart
    Concrete.verifyTopFromCache Concrete.verifyTopFromCache_eq_true_iff Digest Encoding HashSpec
    LayerSignature LeafIndex OracleWorld PublicParameter Randomness
    RevealProbeOracleSimulation.ActionTrace RevealProbeOracleSimulation.advanceObserved
    RevealProbeOracleSimulation.advanceObserved_append_of_some
    RevealProbeOracleSimulation.advanceObserved_eq_none_append
    RevealProbeOracleSimulation.tableHits RevealProbeOracleSimulation.tableHits_eq_false_iff
    SecretKey Signature TargetSum.decodeDigest TargetSum.decodeDigest_eq_some_iff TopIndex
    chainEndpointDigit keygenKeyLeafTargetInput recoveredEndpoints topLifetime
    top_badEvent_or_honest treeHeight)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The record of an actual run -/

/-- The entries of the record in the log of the actual game.

A `tree` with an answer and a `sign` with an answer stay, in the words of the model.
The seed of a `tree` is dropped, because the record holds only chain coordinates. -/
def releaseEntries
    (log : QueryLog (SufCma.SigningSpec RequestA AnswerA)) : StagedLog :=
  log.filterMap fun
    | ⟨.tree b, some (.tree d)⟩ =>
      some ⟨.tree b, some (.tree ⟨fun k i => toDigest d.chainEnds[k.val][i.val],
        toDigest d.root, toLayerSig d.topSignature⟩)⟩
    | ⟨.sign e m, some (.signature s)⟩ =>
      some ⟨.sign (toLeafIndex e) (toMessage m), some (.signature (toSignature s))⟩
    | _ => none

/-- The actual run of the eager staged game in the random oracle model.

It returns the keys, the output of the adversary with its log, the result of `post` and the final
cache. -/
noncomputable def stagedRun {α β : Type}
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × QueryLog (SufCma.SigningSpec RequestA AnswerA) →
      OracleComp (unifSpec + XmssSecurity.HashSpec) β) :
    ProbComp (((PublicKeyA × StateE) × (α × QueryLog (SufCma.SigningSpec RequestA AnswerA)) × β) ×
      QueryCache HashSpec) :=
  (simulateQ XmssSecurity.HashSpec.romImpl (do
    let keys ← keyGenE
    let y ← runWithSigner schemeEager (main keys.1) keys.2
    let z ← post keys.1 y
    pure (keys, y, z))).run ∅

/-- The actual run gives the law of `gameRun` of the eager scheme. -/
theorem stagedRun_map {α β : Type}
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × QueryLog (SufCma.SigningSpec RequestA AnswerA) →
      OracleComp (unifSpec + XmssSecurity.HashSpec) β) :
    (fun r => r.1.2.2) <$> stagedRun main post = gameRun schemeEager main post := by
  simp only [gameRun, SufCma.runIn, SufCma.randomOracleModel, pure_bind]
  change _ = Prod.fst <$> (simulateQ XmssSecurity.HashSpec.romImpl (keyGenE >>= fun keys =>
      runWithSigner schemeEager (main keys.1) keys.2 >>= post keys.1)).run ∅
  simp [stagedRun, map_bind, StateT.run_bind, simulateQ_bind]

/-- An answered `tree` adds its entry to the record, in the words of the model. -/
theorem releaseEntries_append_tree (log : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (b : TopIndex) (d : TreeData) :
    releaseEntries (log ++ [⟨.tree b, some (.tree d)⟩]) =
      releaseEntries log ++ [⟨.tree b, some (.tree ⟨fun k i => toDigest d.chainEnds[k.val][i.val],
        toDigest d.root, toLayerSig d.topSignature⟩)⟩] := by
  simp [releaseEntries]

/-- A `tree` with no answer adds nothing to the record. -/
theorem releaseEntries_append_tree_none (log : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (b : TopIndex) :
    releaseEntries (log ++ [⟨.tree b, none⟩]) = releaseEntries log := by
  simp [releaseEntries]

/-- An answered `tree` adds exactly its top suffix and its bottom ends to the record. -/
theorem released_releaseEntries_append_tree (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog (SufCma.SigningSpec RequestA AnswerA)) (b : TopIndex) (d : TreeData)
    (index : GlobalChainValueIndex) :
    Released cache secretKey (releaseEntries (log ++ [⟨.tree b, some (.tree d)⟩])) index ↔
      Released cache secretKey (releaseEntries log) index ∨
        TopSuffix secretKey b index ∨ TreeEnd b index := by
  rw [releaseEntries_append_tree]
  simp only [Released, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | ⟨key, data, hmem | hmem, h⟩ | ⟨leafIndex, message, signature, hmem | hmem, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl ⟨key, data, hmem, h⟩))
    · simp only [Sigma.mk.injEq, ModelRequest.tree.injEq] at hmem
      obtain ⟨rfl, -⟩ := hmem
      exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr ⟨leafIndex, message, signature, hmem, h⟩))
    · simp at hmem
  · rintro ((h | ⟨key, data, hmem, h⟩ | ⟨leafIndex, message, signature, hmem, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨key, data, Or.inl hmem, h⟩)
    · exact Or.inr (Or.inr ⟨leafIndex, message, signature, Or.inl hmem, h⟩)
    · exact Or.inr (Or.inl ⟨b, _, Or.inr rfl, h⟩)

/-! ## The public start and the first `tree` -/

/-- The published key and top ends are those of the coupled key generation. -/
def PublicStartMatches (pk : PublicKeyA) (v : ProgrammedGlobalChainKeygenView) : Prop :=
  pk.publicKey = ofPublicKey v.publicKey ∧
  ∀ (b : TopIndex) (i : ChainIndex),
    toDigest (pk.topChainEnds[b.val][i.val]) =
      v.table (i, .inr b, chainEndpointDigit)

/-- The reply to `tree b` is nothing on a failed top grind.

Otherwise it has the top seed, the bottom root, the top signature and the bottom ends of the coupled
key generation. -/
def TreeReplyMatches (sk : IdealKey) (v : ProgrammedGlobalChainKeygenView)
    (b : TopIndex) (reply : Option AnswerA) : Prop :=
  match v.secretKey.topSigned b with
  | none => reply = none
  | some _ => ∃ d : TreeData, reply = some (.tree d) ∧
      d.topSeed = sk.seed .top (ofTopIndex b) ∧
      toDigest d.root = Concrete.bottomRoot v.cache v.secretKey b ∧
      toLayerSig d.topSignature =
        Concrete.topPart (Concrete.materializePrecomputation v.cache v.secretKey) b ∧
      ∀ (k : Fin topLifetime) (i : ChainIndex),
        toDigest (d.chainEnds[k.val][i.val]) =
          v.table (i, .inl (leafOfTreeKey b k), chainEndpointDigit)

/-- **The first `tree` couples with the key generation of the model.**

The tree is chosen from the actual public key. -/
def FirstTreeSourceCoupling : Prop :=
  ∀ choose : PublicKeyA → TopIndex,
    RelTriple
      (SufCma.runIn (SufCma.randomOracleModel HashSpec) do
        let (pk, st) ← keyGenE
        let (a, _) ← schemeEager.sign st (.tree (choose pk))
        pure (pk, st.key, a))
      trajectoryProgrammedGlobalChainKeygen
      (fun x v => PublicStartMatches x.1 v ∧
        TreeReplyMatches x.2.1 v (choose x.1) x.2.2)

/-! ## A reveal-only step and a prior hit -/

/-- **A reveal-only suffix is bad exactly when its prefix is bad.**

The monitor checks the hits of the pending probes at the end of the prefix. -/
def RevealStepAccountsForPriorHit : Prop :=
  ∀ (t : GlobalChainValueIndex → Digest) (s : GlobalMonitoredCausalState)
    (ids : List GlobalChainValueIndex),
    let next : GlobalMonitoredCausalState :=
      ⟨globalIndicesRevealResult t ids s.causal,
        s.trace ++ globalIndicesRevealTrace t ids⟩
    next.bad t ↔ s.bad t

/-- The state at the end of a good trace has no hit. -/
theorem advanceObserved_noHit_of_some (t : GlobalChainValueIndex → Digest)
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    ∀ (state final : AdaptiveRevealMonitor.State GlobalChainValueIndex),
      RevealProbeOracleSimulation.advanceObserved t state trace = some final →
        ¬ ∃ index, t index ∈ final.pending index := by
  induction trace with
  | nil =>
      intro state final h
      by_cases hhit : RevealProbeOracleSimulation.tableHits state t
      · simp [RevealProbeOracleSimulation.advanceObserved, hhit] at h
      · simp only [RevealProbeOracleSimulation.advanceObserved, hhit, Bool.false_eq_true,
          ite_false, Option.some.injEq] at h
        subst h
        exact (RevealProbeOracleSimulation.tableHits_eq_false_iff _ _).mp (by simpa using hhit)
  | cons action rest ih =>
      intro state final h
      cases action with
      | probe index target =>
          simp only [RevealProbeOracleSimulation.advanceObserved] at h
          split at h
          · exact ih _ _ h
          · exact ih _ _ h
      | reveal index value =>
          simp only [RevealProbeOracleSimulation.advanceObserved] at h
          split at h
          · exact ih _ _ h
          · split_ifs at h
            exact ih _ _ h

/-- Reveals with the values of the table from a state with no hit give a good trace. -/
theorem advanceObserved_revealTrace_ne_none (t : GlobalChainValueIndex → Digest)
    (ids : List GlobalChainValueIndex) :
    ∀ (state : AdaptiveRevealMonitor.State GlobalChainValueIndex),
      (¬ ∃ index, t index ∈ state.pending index) →
        RevealProbeOracleSimulation.advanceObserved t state (globalIndicesRevealTrace t ids) ≠
          none := by
  induction ids with
  | nil =>
      intro state hnoHit
      simp [globalIndicesRevealTrace, RevealProbeOracleSimulation.advanceObserved,
        (RevealProbeOracleSimulation.tableHits_eq_false_iff _ _).mpr hnoHit]
  | cons head ids ih =>
      intro state hnoHit
      simp only [globalIndicesRevealTrace, RevealProbeOracleSimulation.advanceObserved]
      split
      · exact ih state hnoHit
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hnoHit ⟨head, h⟩)]
        refine ih _ ?_
        rintro ⟨index, hindex⟩
        by_cases h : index = head
        · subst h
          simp [AdaptiveRevealMonitor.State.install] at hindex
        · simp only [AdaptiveRevealMonitor.State.install, Function.update_of_ne h] at hindex
          exact hnoHit ⟨index, hindex⟩

/-- **A reveal-only suffix is bad exactly when its prefix is bad.** -/
theorem revealStepAccountsForPriorHit : RevealStepAccountsForPriorHit := by
  intro t s ids
  simp only [GlobalMonitoredCausalState.bad, GlobalMonitoredCausalState.observed]
  constructor
  · intro hnext
    by_contra hs
    obtain ⟨final, hfinal⟩ := Option.ne_none_iff_exists'.mp hs
    rw [RevealProbeOracleSimulation.advanceObserved_append_of_some t _ final _ _ hfinal] at hnext
    exact advanceObserved_revealTrace_ne_none t ids final
      (advanceObserved_noHit_of_some t s.trace _ final hfinal) hnext
  · exact RevealProbeOracleSimulation.advanceObserved_eq_none_append t _ _ _

/-! ## A successful `tree` on the actual adaptive transition -/

/-- The monitored state after `tree b`.

It reveals the coordinates of `treeReleaseIndices` that the state does not have yet. -/
noncomputable def treeStepNext (table : GlobalChainValueIndex → Digest) (secretKey : SecretKey)
    (b : TopIndex) (state : GlobalMonitoredCausalState) : GlobalMonitoredCausalState :=
  let indices := (treeReleaseIndices secretKey b).filter fun index =>
    (state.causal.revealed index).isNone
  ⟨globalIndicesRevealResult table indices state.causal,
    state.trace ++ globalIndicesRevealTrace table indices⟩

/-- `tree b` installs the values of the table exactly at its new coordinates. -/
theorem treeStepNext_revealed (table : GlobalChainValueIndex → Digest) (secretKey : SecretKey)
    (b : TopIndex) (state : GlobalMonitoredCausalState) (index : GlobalChainValueIndex) :
    (treeStepNext table secretKey b state).causal.revealed index =
      if index ∈ treeReleaseIndices secretKey b ∧ state.causal.revealed index = none then
        some (table index)
      else state.causal.revealed index := by
  simp only [treeStepNext]
  split_ifs with h
  · exact globalIndicesRevealResult_revealed_of_mem table _ _ index
      (List.mem_filter.mpr ⟨h.1, by simp [h.2]⟩)
  · refine globalIndicesRevealResult_revealed_of_not_mem table _ _ index fun hmem => h ?_
    obtain ⟨hmem, hnone⟩ := List.mem_filter.mp hmem
    exact ⟨hmem, by simpa using hnone⟩

/-- `tree b` makes the monitor bad only if it was bad before. -/
theorem treeStepNext_bad_iff (table : GlobalChainValueIndex → Digest) (secretKey : SecretKey)
    (b : TopIndex) (state : GlobalMonitoredCausalState) :
    (treeStepNext table secretKey b state).bad table ↔ state.bad table :=
  revealStepAccountsForPriorHit table state _

/-- **The postcondition of one `tree b` of the actual game against the monitored state.** -/
def TreeStepPost (v : ProgrammedGlobalChainKeygenView)
    (right : ProgrammedGlobalChainKeygenView × (GlobalChainValueIndex → Digest))
    (sk : IdealKey) (b : TopIndex) (log : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (state : GlobalMonitoredCausalState) (reply : Option AnswerA) (cache : QueryCache HashSpec)
    (next : GlobalMonitoredCausalState) : Prop :=
  -- The reply couples with the key generation of the model.
  TreeReplyMatches sk v b reply ∧
    -- The monitored relation holds with the new cache, or the monitor is bad.
    (next.bad right.2 ∨ GlobalMonitoredFilteredStateRelation v right cache next) ∧
    -- An answered `tree` installs the table at its top suffix and its bottom ends.
    (∀ index, reply.isSome ∧ (TopSuffix v.secretKey b index ∨ TreeEnd b index) →
      next.causal.revealed index = some (right.2 index)) ∧
    -- Every other coordinate stays as it was.
    (∀ index, ¬ (reply.isSome ∧ (TopSuffix v.secretKey b index ∨ TreeEnd b index)) →
      next.causal.revealed index = state.causal.revealed index) ∧
    -- The record of the log with this entry covers every reveal.
    GlobalMonitoredCausalStateCovered
      {index | Released cache v.secretKey (releaseEntries (log ++ [⟨.tree b, reply⟩])) index}
      next ∧
    -- A leaf hash of a key of the tree on its revealed ends goes to the value of key generation.
    (reply.isSome → ∀ k : Fin topLifetime,
      let leafIndex : ChainKey := .inl (leafOfTreeKey b k)
      let ends : ChainIndex → Digest := fun chain => right.2 (chain, leafIndex, chainEndpointDigit)
      let input := Concrete.CacheView.keyLeafInput right.1.secretKey.parameter leafIndex ends
      globalHiddenLeafProbe? next.causal leafIndex ends = none ∧
        GlobalLeafRevealsMatch next.causal leafIndex ends ∧
        (next.causal.cache input = none → ∃ output,
          next.causal.keygenCache
              (keygenKeyLeafTargetInput right.1.secretKey next.causal.keygenCache input) =
            some output ∧
          globalFilteredCausalAttackerHashPlan right.1.secretKey input next.causal =
            .redirect output))

/-! ## The top origin of a winning forgery -/

/-- **The top classification of `top_badEvent_or_honest`, with the hidden chain event.**

On a failed top grind, the chain event has a forged position below the end. -/
def TopHiddenBadEventOrHonest : Prop :=
  ∀ (cache : QueryCache HashSpec) (secretKey : SecretKey),
    (∀ key randomness encoding, secretKey.topSigned key = some (randomness, encoding) →
      TargetSum.decodeDigest
        (Concrete.CacheView.topEncodingHash cache secretKey.parameter key
          (Concrete.bottomRoot cache secretKey key, randomness)) = some encoding) →
    ∀ (key : TopIndex) (root : Digest) (part : LayerSignature),
      Concrete.verifyTopFromCache cache
        (Concrete.CacheReplay.publicKeyFromCache cache secretKey) key root part = true →
      (∃ encoding event,
        TargetSum.decodeDigest
          (Concrete.CacheView.topEncodingHash cache secretKey.parameter key
            (root, part.randomness)) = some encoding ∧
        TopHiddenBadEventOccurs cache secretKey key root part encoding event) ∨
      (root = Concrete.bottomRoot cache secretKey key ∧
        part = Concrete.CacheReplay.topPartFromCache cache secretKey key ∧
        (secretKey.topSigned key).isSome)

/-- **The top classification with the hidden chain event holds.** -/
theorem topHiddenBadEventOrHonest : TopHiddenBadEventOrHonest := by
  intro cache secretKey htopSigned key root part hverify
  cases hsigned : secretKey.topSigned key with
  | some signed =>
      rcases top_badEvent_or_honest cache secretKey htopSigned key root part hverify with
        ⟨encoding, event, hdecode, hevent⟩ | hhonest
      · refine Or.inl ⟨encoding, event, hdecode, ?_⟩
        unfold TopHiddenBadEventOccurs
        rw [hsigned]
        exact hevent
      · rw [hsigned] at hhonest
        exact Or.inr hhonest
  | none =>
      have hpk : Concrete.CacheReplay.publicKeyFromCache cache secretKey =
          ⟨Concrete.CacheReplay.topTreeNode cache secretKey.parameter secretKey.topChainStart
            treeHeight Concrete.rootNode, secretKey.parameter⟩ := by
        rw [Concrete.CacheReplay.publicKeyFromCache]
      obtain ⟨forgedEncoding, hforgedEncoding, hforgedRoot⟩ :=
        (Concrete.verifyTopFromCache_eq_true_iff _ _ _ _ _).mp hverify
      rw [hpk] at hforgedEncoding hforgedRoot
      dsimp only at hforgedEncoding hforgedRoot
      have hforgedValid := (TargetSum.decodeDigest_eq_some_iff.mp hforgedEncoding).2
      have hhonestRoot := Concrete.CacheReplay.honestTopPath_climbs_to_root cache secretKey key
      obtain ⟨event, hevent⟩ := classify_freshLeafIndex_forgery_hidden
        (fun chain => Concrete.CacheView.topChainStep cache secretKey.parameter key chain)
        (Concrete.CacheView.topLeafHash cache secretKey.parameter key)
        (Concrete.CacheView.nodeAt cache secretKey.parameter .top) key.val
        forgedEncoding hforgedValid part.chainValue (secretKey.topChainStart key)
        part.authPath (Concrete.honestTopPath cache secretKey key)
        (hforgedRoot.trans hhonestRoot.symm)
      refine Or.inl ⟨forgedEncoding, event, hforgedEncoding, ?_⟩
      unfold TopHiddenBadEventOccurs
      rw [hsigned]
      exact ⟨hforgedValid, hevent⟩

/-- The bottom root that a forged signature reaches from its actual decode. -/
noncomputable def forgedBottomRoot (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (encoding : Encoding) (signature : Signature) : Digest :=
  (Merkle.climb (Concrete.CacheView.nodeAt cache parameter .bottom) ⟨0, leafIndex.val⟩
    (Concrete.CacheView.leafHash cache parameter leafIndex
      (recoveredEndpoints (fun chain => Concrete.CacheView.chainStep cache parameter
          leafIndex chain)
        encoding signature.chainValue))
    (List.ofFn signature.authPath)).run

/-! ## Bad variants that the statements reject -/

/-- The model `tree` that always answers breaks the second conjunct of (d). -/
theorem alwaysTree_ne_none (st : ModelState) (key : TopIndex) :
    (pure (some (.tree (treeData st.secretKey key)), st) :
        OracleComp OracleWorld (Option ModelAnswer × ModelState)) ≠
      pure (none, st) := by
  intro h
  have hmem := congrArg (fun oa => (some (.tree (treeData st.secretKey key)), st) ∈
    support oa) h
  simp at hmem

/-- On a failed top grind, only the empty reply matches, so a `tree` that always answers fails. -/
theorem treeReplyMatches_of_topSigned_none (sk : IdealKey) (v : ProgrammedGlobalChainKeygenView)
    (b : TopIndex) (reply : Option AnswerA) (h : v.secretKey.topSigned b = none) :
    TreeReplyMatches sk v b reply ↔ reply = none := by
  simp only [TreeReplyMatches, h]

/-- A published top end that is not the end of the table breaks `PublicStartMatches`. -/
theorem not_publicStartMatches_of_end_ne (pk : PublicKeyA) (v : ProgrammedGlobalChainKeygenView)
    (b : TopIndex) (i : ChainIndex)
    (hne : toDigest (pk.topChainEnds[b.val][i.val]) ≠ v.table (i, .inr b, chainEndpointDigit)) :
    ¬ PublicStartMatches pk v :=
  fun h => hne (h.2 b i)

/-- An answered `tree` with a hidden bottom end cannot keep the state (`next = state`). -/
theorem not_treeStepPost_self (v : ProgrammedGlobalChainKeygenView)
    (right : ProgrammedGlobalChainKeygenView × (GlobalChainValueIndex → Digest))
    (sk : IdealKey) (b : TopIndex) (log : QueryLog (SufCma.SigningSpec RequestA AnswerA))
    (state : GlobalMonitoredCausalState) (reply : Option AnswerA) (cache : QueryCache HashSpec)
    (hreply : reply.isSome) (index : GlobalChainValueIndex) (hend : TreeEnd b index)
    (hhidden : state.causal.revealed index = none) :
    ¬ TreeStepPost v right sk b log state reply cache state := by
  rintro ⟨-, -, hinstall, -⟩
  have h := hinstall index ⟨hreply, Or.inr hend⟩
  rw [hhidden] at h
  cases h

/-- `treeStepNext` reveals each hidden bottom end of a tree with a top signature. -/
theorem treeStepNext_revealed_treeEnd (table : GlobalChainValueIndex → Digest)
    (secretKey : SecretKey) (b : TopIndex) (state : GlobalMonitoredCausalState)
    (signed : Randomness × Encoding) (htop : secretKey.topSigned b = some signed)
    (index : GlobalChainValueIndex) (hend : TreeEnd b index)
    (hhidden : state.causal.revealed index = none) :
    (treeStepNext table secretKey b state).causal.revealed index = some (table index) := by
  rw [treeStepNext_revealed]
  exact ite_eq_left_iff.mpr fun h => absurd
    ⟨(mem_treeReleaseIndices secretKey b signed.1 signed.2 htop index).mpr (Or.inr hend),
      hhidden⟩ h

end LeanXmssStaged.CappedChain
