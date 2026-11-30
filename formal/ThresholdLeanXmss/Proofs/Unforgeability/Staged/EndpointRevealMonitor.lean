module

public import
  EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedGlobalChainHighCoverage
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointRevealGlobal

/-!
# Proofs: the reveal monitor with the chain ends revealed at the start

The monitor of the hidden-value world rebuilds its reveals from the trace, from the empty state.

So the chain ends that the staged scheme publishes at the start are a prefix of the trace.

After that prefix, the monitor has every end revealed and no pending probe.

So the start relation of the causal game holds with the ends revealed.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AdaptiveRevealMonitor.State AdaptiveRevealMonitor.State.empty
    AdaptiveRevealMonitor.State.install Digest HashSpec
    RevealProbeOracleSimulation.tableHits_eq_false_iff chainEndpointDigit chainLength
    winternitzBits)
open XmssSecurity.CappedChain

open XmssSecurity.RevealProbeOracleSimulation (ActionTrace advanceObserved)

/-- Every chain end, once. -/
noncomputable def allEndIndices : List GlobalChainValueIndex :=
  (Finset.univ.filter fun index : GlobalChainValueIndex => index.2.2 = chainEndpointDigit).toList

/-- The reveals of every chain end, with the values of a table. -/
noncomputable def endRevealTrace (table : GlobalChainValueIndex → Digest) :
    ActionTrace GlobalChainValueIndex :=
  allEndIndices.map fun index => .reveal index (table index)

/-- The chain ends revealed, with the values of a table. -/
def endRevealed (table : GlobalChainValueIndex → Digest) :
    GlobalChainValueIndex → Option Digest := fun index =>
  if index.2.2 = chainEndpointDigit then some (table index) else none

/-- Reveals of fresh indices with no pending probe install their values and raise no hit. -/
theorem advanceObserved_reveals (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (hnodup : indices.Nodup)
    (revealed : GlobalChainValueIndex → Option Digest)
    (hfresh : ∀ index ∈ indices, revealed index = none)
    (rest : ActionTrace GlobalChainValueIndex) :
    advanceObserved table ⟨fun _ => ∅, revealed⟩
        (indices.map (fun index => .reveal index (table index)) ++ rest) =
      advanceObserved table
        ⟨fun _ => ∅, fun index => if index ∈ indices then some (table index) else revealed index⟩
        rest := by
  induction indices generalizing revealed with
  | nil => simp
  | cons head indices ih =>
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, List.cons_append, advanceObserved,
        hfresh head List.mem_cons_self, Finset.notMem_empty, ite_false]
      have hinstall : (⟨fun _ => ∅, revealed⟩ : AdaptiveRevealMonitor.State
          GlobalChainValueIndex).install
          head (table head) =
          ⟨fun _ => ∅, Function.update revealed head (some (table head))⟩ := by
        simp only [AdaptiveRevealMonitor.State.install]
        congr 1
        funext index
        by_cases h : index = head <;> simp [h]
      rw [hinstall, ih hnodup.2]
      · congr 2
        funext index
        by_cases h : index = head
        · subst h
          simp [hnodup.1]
        · simp [h]
      · intro index hindex
        have hne : index ≠ head := fun h => hnodup.1 (h ▸ hindex)
        rw [Function.update_of_ne hne]
        exact hfresh index (List.mem_cons_of_mem _ hindex)

/-- **After the reveals of the ends, the monitor has every end revealed and no pending probe.** -/
theorem advanceObserved_endRevealTrace (table : GlobalChainValueIndex → Digest) :
    advanceObserved table AdaptiveRevealMonitor.State.empty (endRevealTrace table) =
      some ⟨fun _ => ∅, endRevealed table⟩ := by
  have h := advanceObserved_reveals table allEndIndices (Finset.nodup_toList _) (fun _ => none)
    (fun _ _ => rfl) []
  rw [List.append_nil] at h
  change advanceObserved table ⟨fun _ => ∅, fun _ => none⟩ (endRevealTrace table) = _
  rw [endRevealTrace, h]
  have hnoHit : ¬ ∃ index, table index ∈
      (⟨fun _ => ∅, fun index => if index ∈ allEndIndices then some (table index) else none⟩ :
        AdaptiveRevealMonitor.State GlobalChainValueIndex).pending index := by
    simp
  simp only [advanceObserved,
    (RevealProbeOracleSimulation.tableHits_eq_false_iff _ _).mpr hnoHit, Bool.false_eq_true,
    ite_false, Option.some.injEq]
  congr 1
  funext index
  simp [allEndIndices, endRevealed]

/-- The start relation of the causal game, with every chain end revealed by a prefix of the trace.

It replaces `globalMonitoredFilteredStateRelation_initial`, which needs no reveal at the start. -/
theorem globalMonitoredFilteredStateRelation_initial_ends
    (left : ProgrammedGlobalChainKeygenView)
    (right : ProgrammedGlobalChainKeygenView × (GlobalChainValueIndex → Digest))
    (leftCache : QueryCache HashSpec) (rightState : GlobalCausalHashState)
    (hstate : GlobalFilteredCausalStateRelation left right leftCache rightState)
    (hretained : GlobalMerkleKeygenCacheRetained right.1.secretKey rightState)
    (hends : rightState.revealed = endRevealed right.2) :
    GlobalMonitoredFilteredStateRelation left right leftCache
      ⟨rightState, endRevealTrace right.2⟩ := by
  refine ⟨⟨fun _ => ∅, endRevealed right.2⟩, advanceObserved_endRevealTrace right.2, ?_,
    hends.symm, hstate, hretained⟩
  intro index value hvalue
  simp only [endRevealed] at hvalue
  split_ifs at hvalue
  exact Option.some.inj hvalue

/-- The ends are closed under later positions, since no position is after the end. -/
theorem endIndices_forwardClosed (covered : Set GlobalChainValueIndex)
    (hcovered : GlobalChainValueIndicesForwardClosed covered) :
    GlobalChainValueIndicesForwardClosed
      (covered ∪ {index | index.2.2 = chainEndpointDigit}) := by
  rintro chain key earlier later (hmem | hend) hle
  · exact Or.inl (hcovered chain key earlier later hmem hle)
  · right
    simp only [Set.mem_ofPred_eq] at hend ⊢
    apply Fin.ext
    have := later.isLt
    have hle' : earlier.val ≤ later.val := hle
    rw [hend] at hle'
    simp only [chainEndpointDigit, chainLength, winternitzBits] at hle' this ⊢
    omega

end LeanXmssStaged.CappedChain
