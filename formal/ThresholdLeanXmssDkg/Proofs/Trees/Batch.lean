module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Main
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check

/-!
# The batches of a tree ceremony

One real batch of jobs (`realBatch`), its rounds and labels, and the abort bound of its check.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

/-- The bound of the aborts of a check of `cnt` tuples, when the cache holds expansions of `kc ≤ c`
keys. -/
def checkCost (E : Type) [Fintype E] (c cnt kc : ℕ) : ℝ≥0∞ :=
  if cnt = 0 then 0 else ((kc : ℝ≥0∞) / 2 ^ 256 + sliceBits / Fintype.card E) + chalErr E (c + 1)
      (halvings cnt + 1)

/-- The coin keys of a check of `cnt` tuples. -/
def checkKeys (cnt : ℕ) : ℕ := if cnt = 0 then 0 else halvings cnt + 2

/-- The rounds and the round labels of a check of `cnt` tuples. -/
def checkLabels (cnt : ℕ) : ℕ := if cnt = 0 then 0 else 2 * halvings cnt + 5

theorem CacheOK.mono_label {ι : Type} {hs : OracleSpec ι} {C : Committee}
    {prims : Primitives hs C} {Ks : Finset Seed} {L L' : ℕ} {s : hs.QueryCache}
    (h : CacheOK prims Ks L s) (hL : L ≤ L') : CacheOK prims Ks L' s := fun q hq =>
  ⟨(h q hq).1, fun tag ρ v hv => by have := (h q hq).2 tag ρ v hv; omega⟩

theorem tupleCount_eq (jobs : List Circuit) :
    tupleCount jobs = ((List.range (depth jobs)).map fun l => (gatesAt jobs l).length).sum +
        (outputsOf jobs).length := by
  unfold tupleCount
  congr 1
  · congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [gatesAt_eq, length_flatIdx, List.map_map]
    rfl
  · rw [outputsOf_eq, length_flatIdx, List.map_map]
    rfl

section Chunks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (unifSpec + RoSpec hs C))) (K : Constants C E) (circuits : Circuits)
  (mode : ReshareMode)

/-- One batch of a real ceremony at operator `ctx.self`. -/
def realBatch (ctx : Context C) (parameter : PublicParam) (jobs : List Job) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List (List Bit))) := do
  let (label, k) ← get
  let inputs ← StateT.lift (jobs.mapM (inputShares hash ctx))
  let (outputs, state) ← StateT.lift ((runJobs K (realRunBuildingBlocks hash K ctx mode) (jobs.map
      (circuits parameter ·.kind))
    inputs).run ⟨fun _ => [], label, k⟩)
  set (state.label, k + 1)
  pure (some outputs)

theorem realBatch_run (ctx : Context C) (parameter : PublicParam) (jobs : List Job) (st : ℕ × ℕ) :
    (realBatch hash K circuits mode ctx parameter jobs).run st =
      jobs.mapM (inputShares hash ctx) >>= fun inputs =>
        (runJobs K (realRunBuildingBlocks hash K ctx mode) (jobs.map
            (circuits parameter ·.kind)) inputs).run
          ⟨fun _ => [], st.1, st.2⟩ >>= fun r => pure (some r.1, (r.2.label, st.2 + 1)) := by
  simp only [realBatch, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
      StateT.run_set,
    StateT.run_pure]

/-- The tuple bits of a batch of jobs. -/
def batchCount (parameter : PublicParam) (jobs : List Job) : ℕ := tupleCount (jobs.map
    (circuits parameter ·.kind))

/-- The rounds of a batch of jobs. -/
def batchRounds (parameter : PublicParam) (jobs : List Job) : ℕ :=
  depth (jobs.map (circuits parameter ·.kind)) * mode.rounds + 1 + checkLabels
      (batchCount circuits parameter jobs) + 1

/-- The round labels of a batch of jobs. -/
def batchLabels (parameter : PublicParam) (jobs : List Job) : ℕ :=
  depth (jobs.map (circuits parameter ·.kind)) + 1 + checkLabels
      (batchCount circuits parameter jobs)

/-- The bound of the aborts of the batches `js` when `c` coin keys came before. -/
def chunksCost (E : Type) [Fintype E] (parameter : PublicParam) : ℕ → List (List Job) → ℝ≥0∞
  | _, [] => 0
  | c, jobs :: js => checkCost E c (batchCount circuits parameter jobs) c +
      chunksCost E parameter (c + checkKeys (batchCount circuits parameter jobs)) js

omit [Field E] [Algebra Bit E] in
theorem checkCost_mono [Fintype E] (c cnt kc : ℕ) (h : kc ≤ c) :
    checkCost E c cnt kc ≤ checkCost E c cnt c := by
  unfold checkCost
  split_ifs
  · exact le_rfl
  · gcongr

end Chunks

end ThresholdLeanXmssSecurity
