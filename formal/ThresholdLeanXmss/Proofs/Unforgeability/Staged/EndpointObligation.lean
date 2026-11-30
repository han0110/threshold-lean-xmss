module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointOwnHash
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointSign
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointStart

/-!
# Proofs: the end obligation of the endpoint part from its open parts

The steps of `tree`, `opening`, `find` and an own hash call are proved, with the start of the
monitor. The end obligation follows from three open parts.

- `SignAfterSearch`, the signer after its search at a source state.
- A start law with its two marginals, the source relation and a clean warm cache.
- The postcondition of each winning signature of its prepared run.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-- `OrdinaryStep` holds if `SignAfterSearch` holds. -/
theorem ordinaryStep_of (hafter : SignAfterSearch) : OrdinaryStep := fun q hq =>
  match q with
  | .tree b => absurd rfl (hq b)
  | .opening e m => ordinaryStepAt_opening e m
  | .find e m => ordinaryStepAt_find e m
  | .sign e m => ordinaryStepAt_sign_of hafter e m

/-- **The end obligation holds if its three open parts hold.** -/
theorem endpointObligation_of (hafter : SignAfterSearch) (j : StartLaw)
    (hleft : (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅))
    (hright : (Prod.snd <$> j) =ᵈ trajectoryProgrammedGlobalChainKeygen)
    (hsource : ∀ z ∈ support j, SourceAt z.2 z.1.1.1 z.1.1.2 z.1.1.2 z.1.2 [])
    (hclean : CleanWarmStart j) (hwins : WinsPrepared j) : EndpointObligation :=
  ⟨sourceStep, treeStep, ordinaryStep_of hafter, ownHashStep, j,
    starts_of_source j hleft hright hsource, hclean, hwins⟩

end LeanXmssStaged.CappedChain
