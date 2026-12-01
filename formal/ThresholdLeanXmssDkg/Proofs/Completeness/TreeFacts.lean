module

public import ThresholdLeanXmssDkg.Proofs.Trees.Ceremony
public import ThresholdLeanXmssDkg.Proofs.Completeness.BottomRuns
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Outputs

/-!
# The two facts of the tree runs

`jointTreeBound` and `realTreeAbortBound_typed` from the tree results `jointTreeRun_toReal_le` and
`realTree_bound`.
The output of the dealer under `h` is the clear ceremony (`ceremonyAt_eq_clearAt`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section TreeFacts

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- `JointTreeBound` holds. -/
theorem jointTreeBound : JointTreeBound prims K circuits settings :=
  fun held tree publicParam seeds pairKeys hsize s hn hcs =>
    jointTreeRun_toReal_le prims K circuits settings held tree publicParam seeds pairKeys hsize s
      hn hcs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing calls with `H` fixed to `h` are the fixed signing hash of `h`. -/
theorem tsigAt_eq (h : (t : ι) → hs.Range t) : tsigAt prims h = fixedSigningHash prims h := by
  simp only [tsigAt, mapHash, roTsig, roLanes, roPrf, roMask, D_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem F_fixedSigningHash_run (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed)
    (x : Tsig.Point) :
    (Tsig.F (fixedSigningHash prims h) seeds x).run =
      (C.terms.map fun T => prims.prfDecode (seeds T) x (h (prims.prfCell (seeds T) x))).foldl
        Tsig.xor ⟨0, 0⟩ := by
  unfold Tsig.F
  rw [Id.run_bind, ThresholdLeanXmssSecurity.DkgCorrectnessProof.id_mapM_run']
  rfl

omit [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When the circuits compute `Th`, the dealer output under a good `h` is the clear ceremony. -/
theorem ceremonyAt_eq_clearAt (Th : HashInput → HashOutput) (aes : Aes)
    (hc : CircuitsCompute C circuits Th)
    (h : (t : HashInput ⊕ SetupQuery C) → (DkgSpec C).Range t)
    (hg : Good (Primitives.typed (C := C) Th aes) h) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree) :
    ceremonyAt (Primitives.typed (C := C) Th aes) circuits publicParam seeds h held tree =
      clearAt (Primitives.typed (C := C) Th aes) h publicParam seeds held tree := by
  rw [clearAt_eq_eval circuits Th aes hc h hg, ceremonyAt, tsigAt_eq]
  congr 1
  funext jobs
  rw [evalRun_eq]
  congr 1
  refine List.map_congr_left fun job _ => ?_
  rw [D_evalJob]
  simp only [F_fixedSigningHash_run]

omit [DecidableEq E] in
/-- `RealTreeAbortBound` holds for the typed primitives when the circuits compute `Th`.
It is `realTree_bound` with the weight `0`. -/
theorem realTreeAbortBound_typed (Th : HashInput → HashOutput) (aes : Aes)
    (hc : CircuitsCompute C circuits Th) :
    RealTreeAbortBound (Primitives.typed (C := C) Th aes) K circuits settings := by
  intro hsize held tree publicParam seeds pairKeys o₀ s hn hcs ho
  let : Nonempty C.Party := ⟨⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩⟩
  have ho' : ∀ h s', Good (Primitives.typed (C := C) Th aes) h → s ≤ s' → Agrees h s' →
      o₀ = ceremonyAt (Primitives.typed (C := C) Th aes) circuits publicParam seeds h held tree :=
    fun h s' hg hle ha => (ho h s' hg hle ha).trans
      (ceremonyAt_eq_clearAt circuits Th aes hc h hg publicParam seeds held tree).symm
  simpa using realTree_bound (Primitives.typed (C := C) Th aes) K circuits settings publicParam
    seeds pairKeys held tree o₀ s hn hcs ho' (fun z => z ≠ (fun _ => o₀) ∧ z ≠ fun _ => none)
    (by simp) 0 (by simp) hsize

end TreeFacts

end ThresholdLeanXmssSecurity.DkgCompletenessProof
