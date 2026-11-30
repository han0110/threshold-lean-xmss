module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.CouplingRunners
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.MarkedRun

/-!
# The relation of the coupling and its three hops

`Runner.Agrees` is the relation of two runners up to the first alternative opening, in the form of
`World.AgreesBeforeStop` of `Proofs/Unforgeability/Tprf/Stopped.lean`. No clause compares the result of the check after
a stop, the keys or the caches of the two sides.

| Hop | Step | From | To |
| --- | --- | --- | --- |
| `MonitorErasure` | Monitor erasure | `idealExperiment` with `DWith A event` | `monitorRunner C lazySource` |
| `KeyHop` | Key hop | `monitorRunner C lazySource` | `monitorRunner C rowSource` |
| `StagedHop` | Staged hop | `monitorRunner C rowSource` | `stagedRunner C` |

`idealLeShadow_of_hops` proves that the hops give `IdealLeShadow C`, which stays the interface.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open EthLib.Cryptography.SufCma (randomOracleModel runIn)
open ThresholdLeanXmss.Tprf
open Tsig (PublicOutput OperatorSpec)

variable {C : Committee}

/-! ## The relation -/

/-- **Two runners agree up to the first alternative opening.**

- `observe` is for each program, so for each cut of the run of an adversary. The event reads the
  public outputs, the result, the log of the operators and the stop.
- `complete` is for each adversary with the check at the end, on the runs with no stop. -/
structure Runner.Agrees (left right : Runner C) : Prop where
  observe : ∀ {α : Type} (program : Program C α) (p : Observation C α → Prop),
    Pr{let z ← left.observe program}[p z] = Pr{let z ← right.observe program}[p z]
  complete : ∀ (A : Tsig.Adversary HashSpec C) (p : View C → Bool → Prop),
    Pr{let z ← left.complete A}[p z.view z.result ∧ z.stop = none] =
      Pr{let z ← right.complete A}[p z.view z.result ∧ z.stop = none]

/-- The agreement is transitive, so the hops compose. -/
theorem Runner.Agrees.trans {first second third : Runner C} (h : first.Agrees second) (h' : second.Agrees third) :
    first.Agrees third :=
  ⟨fun program p => (h.observe program p).trans (h'.observe program p),
    fun A p => (h.complete A p).trans (h'.complete A p)⟩

/-- **The same observations on each completed good prefix**, in the form of
`World.AgreesBeforeStop`. -/
theorem Runner.Agrees.beforeStop {left right : Runner C} (h : left.Agrees right) {α : Type}
    (program : Program C α) (p : PublicOutput → α → QueryLog (OperatorSpec C) → Prop) :
    Pr{let z ← left.observe program}[p z.out z.result z.log ∧ z.stop = none] =
      Pr{let z ← right.observe program}[p z.out z.result z.log ∧ z.stop = none] :=
  h.observe program fun z => p z.out z.result z.log ∧ z.stop = none

/-- **Equal event probabilities at a stored leaf and seed.** The event reads the stop that
the run stores at the end of `program`. This stop can be older than the last request of the log. The
first hit needs a cut before and a cut after its request. -/
theorem Runner.Agrees.atStop {left right : Runner C} (h : left.Agrees right) {α : Type}
    (program : Program C α) (leafIndex : LeafIndex) (seed : Digest)
    (p : PublicOutput → QueryLog (OperatorSpec C) → Prop) :
    Pr{let z ← left.observe program}[p z.out z.log ∧ z.stop = some (leafIndex, seed)] =
      Pr{let z ← right.observe program}[p z.out z.log ∧ z.stop = some (leafIndex, seed)] :=
  h.observe program fun z => p z.out z.log ∧ z.stop = some (leafIndex, seed)

/-- Runners that agree give "a stop, or the event" with one chance. -/
theorem Runner.Agrees.stop_or {left right : Runner C} (h : left.Agrees right) (A : Tsig.Adversary HashSpec C)
    (p : View C → Bool → Prop) :
    Pr{let z ← left.complete A}[z.stop.isSome = true ∨ p z.view z.result] =
      Pr{let z ← right.complete A}[z.stop.isSome = true ∨ p z.view z.result] := by
  have key : ∀ runner : Runner C, Pr{let z ← runner.complete A}[z.stop.isSome = true ∨ p z.view z.result] =
      1 - Pr{let z ← runner.complete A}[¬p z.view z.result ∧ z.stop = none] := fun runner => by
    rw [← prEvent_not_eq_one_sub]
    refine le_antisymm (prEvent_mono _ _ _ fun z hz hnot => ?_) (prEvent_mono _ _ _ fun z hz => ?_)
    · rcases hz with hstop | hp
      · rw [hnot.2] at hstop
        cases hstop
      · exact hnot.1 hp
    · by_cases hstop : z.stop = none
      · exact Or.inr (by_contra fun hp => hz ⟨hp, hstop⟩)
      · exact Or.inl (Option.ne_none_iff_isSome.mp hstop)
  rw [key, key, h.complete A fun view result => ¬p view result]

/-! ## The three hops -/

/-- **The erasure of the monitor.** The ideal experiment with `D` gives an event at most as
often as the code of `D` with the monitor gives the event or a stop. The two runs are equal up to
the stop. -/
def MonitorErasure (C : Committee) : Prop :=
  ∀ (A : Tsig.Adversary HashSpec C) (event : View C → Bool → Bool),
    idealProb (DWith A event) ≤
      Pr{let z ← (monitorRunner C lazySource).complete A}[z.stop.isSome = true ∨ event z.view z.result = true]

/-- **The key hop.** The code of `D` with the monitor has one law on the table of the threshold-PRF
experiment and on the key and the rows of the staged side. -/
def KeyHop (C : Committee) : Prop :=
  (monitorRunner C lazySource).Agrees (monitorRunner C rowSource)

/-- **The staged hop.** On one key, one table of rows and one random oracle, the code of `D`
with the monitor and the run of `R` in the staged game agree up to the first alternative opening. -/
def StagedHop (C : Committee) : Prop :=
  (monitorRunner C rowSource).Agrees (stagedRunner C)

/-- **The relation of the two runners.** The code of `D` with the monitor in the ideal experiment
and the run of `R` with its flag in the staged game agree up to the first alternative opening. -/
def StoppedCoupling (C : Committee) : Prop :=
  (monitorRunner C lazySource).Agrees (stagedRunner C)

/-- The key hop and the staged hop give the relation. -/
theorem stoppedCoupling_of_hops (hkey : KeyHop C) (hstaged : StagedHop C) : StoppedCoupling C :=
  hkey.trans hstaged

/-- **The relation gives the interface.** The erasure of the monitor and the relation of the two
runners give `IdealLeShadow C`. -/
theorem idealLeShadow_of_coupling (hmonitor : MonitorErasure C) (hcoupling : StoppedCoupling C) :
    IdealLeShadow C := by
  intro A event
  refine (hmonitor A event).trans (le_of_eq ?_)
  rw [hcoupling.stop_or A fun view result => event view result = true]
  simp only [stagedRunner]
  rw [prEvent_map]

/-- **The three hops give `IdealLeShadow C`.** The staged hop takes `ReadFDefined C` of the pending-query induction as a
premise, because its step relation needs a value of the staged signer at each read of `f`. -/
theorem idealLeShadow_of_hops (hmonitor : MonitorErasure C) (hkey : KeyHop C) (hread : ReadFDefined C)
    (hstaged : ReadFDefined C → StagedHop C) : IdealLeShadow C :=
  idealLeShadow_of_coupling hmonitor (stoppedCoupling_of_hops hkey (hstaged hread))

end ThresholdLeanXmss.Reduction
