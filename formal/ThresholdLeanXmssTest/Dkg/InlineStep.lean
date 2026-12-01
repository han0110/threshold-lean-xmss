module

public import ThresholdLeanXmssDkg.Proofs.World.InlineGame

/-!
# One stream call in one honest step

A phase where each honest operator draws the bits of one stream by `prgBits`, the call site of
`hash.stream`.
With the stream oracle answered by `real`, the phase over `hiddenHash real D` is the phase over
`real`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.InlineStep

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The network adversary in the world with the stream oracle.
It never calls that oracle. -/
abbrev liftNet (A : NetAdversary hs C E) : NetAdversary (StreamWorld hs C) C E :=
  ⟨A.State, liftStreams A.start, fun state sent => liftStreams (A.round state sent)⟩

theorem simulateQ_executePhase_prgBits (real : Hash C (OracleComp (unifSpec + hs)))
    (D : C.Coalition) (A : NetAdversary hs C E) (fuel : ℕ) (state : A.State) (name : KeyName C)
    (key : Seed) (ρ idx count : ℕ) :
    simulateQ (inlineStreams real) (executePhase publicRoles D (liftNet A) fuel state fun _ =>
        (localStep (prgBits (hiddenHash real D) name key ρ idx count) :
          PartyM (StreamWorld hs C) C E RealSpec (ℕ → Bit))) =
      executePhase publicRoles D A fuel state fun _ =>
        (localStep (prgBits real name key ρ idx count) : PartyM hs C E RealSpec (ℕ → Bit)) := by
  obtain ⟨State, start, round⟩ := A
  rw [simulateQ_executePhase_mapImpl]
  simp only [mapParty_localStep, simulateQ_prgBits, map_hiddenHash, NetAdversary.mapImpl, liftNet]
  rw [simulateQ_inlineStreams_liftStreams]
  congr 2
  funext state sent
  exact simulateQ_inlineStreams_liftStreams real _

end ThresholdLeanXmss.Dkg.InlineStep
