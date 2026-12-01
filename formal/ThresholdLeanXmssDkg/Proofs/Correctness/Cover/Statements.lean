module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Statements
public import ThresholdLeanXmssDkg.Proofs.Correctness.MonitorReplay
public import ThresholdLeanXmssDkg.Proofs.Correctness.SharesAgree

/-!
# The lock step of one ceremony and the PRF cells at its end, the statements

`CeremonyStarted` states that each honest operator records the start of each check of a ceremony
that an honest operator ends.
`CeremonyCells` states that the hash cache at the end of such a ceremony holds the PRF cells of
its jobs.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The statements -/

section Statements

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The PRF cells of the jobs of one ceremony are in the cache at its end. This holds on each
outcome with a positive batch size, no MPC cell at the start, consistent honest keys, an honest
result and no global event, for the PRF cell of `gameSeeds T` at each point of each job. -/
def CeremonyCells : Prop :=
  0 < settings.batchSize →
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (rounds : ℕ)
    (c : CeremonyStart C net.State) (world : StreamState hs C), NoMpc prims world.1 →
    seedsDiffer D c.keys = false → (∀ i, i ∉ D.1 → (c.keys i).isSome) →
    ∀ r ∈ support ((ceremonyPhase prims K circuits settings D net rounds c).run world),
      ¬ GlobalEvent prims r.2 → (∃ i, i ∉ D.1 ∧ (r.1.2 i).isSome) →
      ∀ job ∈ c.jobs, ∀ T, PrfCached prims r.2.1 (gameSeeds D c.keys T) job.points

/-- The lock step of the honest operators in one ceremony. On each outcome of the ghost run with
a positive batch size, no MPC cell at the start, consistent honest keys, an honest output and no
global event, each honest operator recorded the start of each check. -/
def CeremonyStarted : Prop :=
  0 < settings.batchSize →
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (rounds : ℕ)
    (c : CeremonyStart C net.State) (world : StreamState hs C), NoMpc prims world.1 →
    seedsDiffer D c.keys = false → (∀ i, i ∉ D.1 → (c.keys i).isSome) →
    ∀ ω ∈ support ((ghostCeremony prims K circuits settings D net rounds c).run world),
      ¬ GlobalEvent prims ω.2 → (∃ i, i ∉ D.1 ∧ (ω.1.2 i).output.isSome) →
      ∀ k < (chunks settings.batchSize c.jobs).length, StartedAt D k ω.1.2

end Statements

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
