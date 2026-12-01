module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Couple
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.PassTree

/-!
# The wrong output of one run

`PassWrongCheck` and `SharedRefDealer` follow from `PassWrongBottom`, its case of a bottom tree.
The case of the top tree is `passWrongTop` on `streamWorld`.
`passWrongBottom_of_batch` proves `PassWrongBottom` from `PassBottomBatch`, the joint part of a
bottom tree, with the path of one operator `passBottom_fix`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (Th : HashInput → HashOutput)

/-- `PassWrongCheck` for a bottom tree. -/
def PassWrongBottom : Prop :=
  0 < settings.batchSize → CircuitsCompute C circuits Th → LanesAgree prims Th →
    ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT))
      (s : RealState C net.State) (w : LogState hs C), NoMpc prims w.1.1 →
      RefOutputs prims D s w.1.1 →
      ∀ r ∈ support ((simulateQ (loggedWorld prims D) (executePhaseR worldRoles D net
          ([] : Record C E) (treeFuel circuits settings) s.adversary fun i =>
            (passTree prims.hash K circuits settings plainShares none i (s.operators i)
              (.bottom b)).run.run)).run w),
        ¬ GlobalEvent prims r.2.1 →
        ∀ i, i ∉ D.1 → ∀ o, (r.1.2 i).output = some o → ∀ h, Good prims h → Agrees h r.2.1.1 →
          ¬ (∃ top, treeTop (s.operators i) (.bottom b) = some top ∧
            refOutput prims D (fun i => (s.operators i).keys) h top (.bottom b) = some o) →
          PassBad K D fun j => (r.1.2 j).record []

/-- `PassWrongCheck` from its case of a bottom tree, with `passWrongTop` for the top tree. -/
theorem passWrongCheck_of_bottom (bottom : PassWrongBottom prims K circuits settings Th) :
    PassWrongCheck prims K circuits settings Th := by
  intro batch compute lanes D net tree s w hmpc hout r hr hglobal i hi o ho h hg ha hnot
  cases tree with
  | top =>
    exact passWrongTop prims K circuits settings Th batch compute lanes D net s w.1 hout.1
        (r.1, r.2.1)
      (loggedWorld_support_stream prims D _ w r hr) hglobal i hi o ho h hg ha
      fun heq => hnot ⟨emptyHeld, rfl, heq.symm⟩
  | bottom b =>
    exact bottom batch compute lanes D net b s w hmpc hout r hr hglobal i hi o ho h hg ha hnot

/-- `SharedRefDealer` from the case of a bottom tree of `PassWrongCheck`. -/
theorem sharedRefDealer_of_bottom (bottom : PassWrongBottom prims K circuits settings Th) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_wrong prims K circuits settings runLimit Th
    (passWrongCheck_of_bottom prims K circuits settings Th bottom)

/-- `PassWrongBottom` from the joint part of a bottom tree, with the path of one operator
`passBottom_fix`. -/
theorem passWrongBottom_of_batch (batch : PassBottomBatch prims K circuits settings) :
    PassWrongBottom prims K circuits settings Th := by
  intro hsize hc lanes D net b s w hmpc hout r hr hglobal i hi o ho h hg ha hnot
  have hr' := loggedWorld_support_stream prims D _ w r hr
  have hstep : r.1.2 i = .done (some o) ((r.1.2 i).record []) := by
    rcases hs : r.1.2 i with ⟨out, record⟩ | ⟨outbox, resume⟩ | ⟨input, resume⟩ <;> rw [hs] at ho
    · cases ho
      rfl
    · cases ho
    · cases ho
  have hpath := CeremonyRecords.onPath_done (hstep ▸ CeremonyRecords.ghostOnPath prims D D net
    ([] : Record C E) (treeFuel circuits settings) s.adversary _ w.1 (r.1, r.2.1) hr' h hg ha i hi)
  rcases hk : (s.operators i).keys with _ | keys
  · simp [passTree, hk, OptionT.run_failure] at hpath
  rcases ht : (s.operators i).top with _ | top
  · simp [passTree, hk, ht, OptionT.run_failure] at hpath
  have hpar : keys.publicParam = gameParam D fun i => (s.operators i).keys :=
    parameter_eq_gameParameter D _ hout.1 i hi keys hk
  obtain ⟨k, b', out, hb', hout', hnr⟩ := passBottom_fix prims K circuits settings Th hsize hc
      lanes h hg
    (gameSeeds D fun i => (s.operators i).keys) i s b keys top hk ht o _ hpath
    (by rw [hpar]; exact fun heq => hnot ⟨top, by simp [treeTop, ht], heq.symm⟩)
  exact batch D net b s w.1 hout.1 (r.1, r.2.1) hr' hglobal i hi
      (by rw [ho]; rfl) h hg ha k b' out hb'
    hout' hnr

/-- `SharedRefDealer` from the joint part of a bottom tree. -/
theorem sharedRefDealer_of_bottomBatch (batch : PassBottomBatch prims K circuits settings) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_bottom prims K circuits settings runLimit Th
    (passWrongBottom_of_batch prims K circuits settings Th batch)

/-- `SharedRefDealer` from the rest of the joint part of a bottom tree. -/
theorem sharedRefDealer_of_bottomRest (rest : PassBottomRest prims K circuits settings) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_bottomBatch prims K circuits settings runLimit Th
    (passBottomBatch_of_rest prims K circuits settings rest)

end ThresholdLeanXmssSecurity.DkgSecurityProof
