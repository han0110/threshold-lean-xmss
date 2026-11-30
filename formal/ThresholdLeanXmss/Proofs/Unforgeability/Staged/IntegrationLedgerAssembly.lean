module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerStart
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Assembly

/-!
# Proofs: the coarse target from the instrumented run and its two lane events

The law of the lanes is the instrumented run of a start law. The two lane events are fixed.
The alignment follows from the transport of the start, the trace of the adversary and the
classification with the ledger of the run. The bounds of the two lanes follow from the single hit
and from the two charges. So the coarse target follows from the named statements.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (chainLength digestBits numChains winternitzBits)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The two lane events -/

/-- **The event of the first lane.** A winning signature has a hidden value, or a returned-encoding
collision that no binding of the ledger selected from its cache. -/
def firstLane (x : Instrumented) : Prop := HiddenWin x.1 ∨ uncachedWin (x.1, x.2.1)

/-- **The event of the second lane.** A winning signature has a cached selection with no guess of
a seed, or a structural collision. -/
def secondLane (x : Instrumented) : Prop :=
  x.1.1.1.2.2 = true ∧ ((CachedSelection x ∧ NoSeedGuess x) ∨ StructuralCollision x)

/-- **A signature win with no guess of the instrumented run is in one of the two lanes.** -/
theorem lanes_of_win {j : StartLaw} (hj : Starts j) (a : AdvD) (x : Instrumented)
    (hx : x ∈ support (instrumentedRun j a)) (hwin : x.1.1.1.2.2 = true) (s : Xmss.Signature)
    (hsig : x.1.1.1.2.1.1.signature = .signature s) (hguess : NoSeedGuess x) :
    firstLane x ∨ secondLane x := by
  have hz : (x.1, x.2.1) ∈ support
      (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)) := by
    rw [← instrumentedRun_ledger, support_map]
    exact ⟨x, hx, rfl⟩
  obtain ⟨-, bot, enc, hbot, -, hlanes⟩ := twoLanes_ledgerPreparedRun hj a _ hz s hwin hsig
  rcases hlanes with ((⟨i, -, hvalue, hhidden⟩ | ⟨i, -, hvalue, hhidden⟩) | ⟨hencoding, hnot⟩) |
    (⟨-, t, ht, hcached⟩ | hstructural)
  · exact Or.inl (Or.inl ⟨hwin, s, bot, _, hsig, hbot, Or.inl ⟨i, rfl, hvalue⟩, hhidden⟩)
  · exact Or.inl (Or.inl ⟨hwin, s, bot, _, hsig, hbot, Or.inr ⟨i, enc i, rfl, hvalue⟩, hhidden⟩)
  · exact Or.inl (Or.inr ⟨hwin, ⟨s, hsig, hencoding⟩, fun h => hnot ⟨hencoding, h⟩⟩)
  · exact Or.inr ⟨hwin, Or.inl ⟨⟨t, ht, hcached⟩, hguess⟩⟩
  · exact Or.inr ⟨hwin, Or.inr hstructural⟩

/-! ## The alignment and the bounds of the lanes -/

/-- **The alignment of the traced game with the instrumented run.**

The trace of the adversary is one of its outputs. The start law has the law of the actual start.
The ledger does not change the run. -/
theorem signatureLanesAligned_instrumented (j : StartLaw) (hj : Starts j)
    (htransport : PublicTransport j) (hlane : LaneRunIsStagedRun) :
    SignatureLanesAligned (instrumentedRun j) firstLane secondLane := by
  intro a
  have h1 := (htransport (withTrace a.main) checkTraced).prEvent_eq
    (fun w => NoGuessSignatureWin (laneOf w))
  have h2 := (hlane a).prEvent_eq NoGuessSignatureWin
  rw [prEvent_map, prEvent_map] at h1
  rw [prEvent_map] at h2
  rw [h2, h1, ← instrumentedRun_traced, prEvent_map]
  apply prEvent_mono_of_support
  rintro x hx ⟨hwin, ⟨s, hsig⟩, hguess⟩
  exact lanes_of_win hj a x hx hwin s hsig hguess

/-- A count over `2^128` in the form of the assembly. -/
theorem div_digest_eq (n : ℕ) :
    (n : ℝ≥0∞) / ((2 ^ digestBits : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  rw [div_eq_mul_inv, ← ENNReal.inv_pow]
  norm_num [digestBits]

/-- **The bound of the first lane on the instrumented run**, from the single hit. -/
theorem firstLaneBound_instrumented (j : StartLaw) (hhit : ledgerHitLaw j) :
    FirstLaneBound (instrumentedRun j) firstLane := by
  intro q a hhash _
  have hcount : q + 172 + forgeryProbeCount = q + 172 + 290 := by
    simp only [forgeryProbeCount, numChains, chainLength, winternitzBits]
    omega
  rw [← div_digest_eq, ← hcount]
  refine le_trans (le_of_eq ?_) (firstLane_le_of_ledgerHitLaw j hhit q a hhash)
  rw [← instrumentedRun_ledger, prEvent_map]
  rfl

/-- **The bound of the second lane on the instrumented run**, from its target. -/
theorem secondLaneBound_instrumented (j : StartLaw)
    (htarget : SecondLaneTarget (instrumentedRun j)) :
    SecondLaneBound (instrumentedRun j) secondLane := by
  intro q a hhash _ hq
  rw [← div_digest_eq]
  exact htarget q a hhash hq

/-! ## The coarse target -/

/-- **The coarse target of the staged scheme, from the statements of the integration.**

The start law `j` has the source relation and the law of the actual start. The single hit bounds
the first lane, and the two charges bound the second lane. The seed lane is added once. -/
theorem targetCoarse_of_ledgerHitLaw (j : StartLaw) (hj : Starts j) (htransport : PublicTransport j)
    (hlane : LaneRunIsStagedRun) (hfree : EncodingFreeStart j)
    (hclean : CleanStructuralWarmStart j) (hhit : ledgerHitLaw j)
    (hselection : GuardedSelectionCount j) (hstructural : StructuralCount j)
    (hseed : SeedLaneBound) : TargetCoarse :=
  targetCoarse_of_lanes (instrumentedRun j)
    (signatureLanesAligned_instrumented j hj htransport hlane)
    (firstLaneBound_instrumented j hhit)
    (secondLaneBound_instrumented j
      (secondLaneTarget_of_counts j hj hfree hclean hselection hstructural))
    hseed

end LeanXmssStaged.CappedChain
