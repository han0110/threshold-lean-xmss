module

public import ThresholdLeanXmssDkg.Setup
public import ThresholdLeanXmssDkg.Run

/-!
# The DKG: the ceremonies of the trees

A ceremony runs one PRSS setup and then the batches of its jobs by MPC.
The public outputs of a tree follow from the opened values by the algorithms of the signing
side.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

/-- The digest of the `k`-th 128 bits of an output. -/
def digestAt (bits : List Bit) (k : ℕ) : Digest := digestOfBits (bits.drop (128 * k))

/-- The jobs of a ceremony as batches of `size` jobs.
`run` evaluates one batch. -/
def batched {m : Type → Type} [Monad m] (size : ℕ) (run : List Job → m (Option (List (List Bit))))
    (jobs : List Job) : m (Option (List (List Bit))) := do
  let outputs ← (chunks size jobs).mapM run
  pure (outputs.foldlM (fun acc batch => batch.map (acc ++ ·)) [])

/-- The empty kept top tree, which the top tree takes. -/
def emptyHeld : HeldTop := ⟨Vector.replicate (2 ^ LAYER_HEIGHT) ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The path of top key `b` over the kept leaves. -/
def heldPath {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) : m (Vector Digest LAYER_HEIGHT) :=
  Merkle.path (nodeHash hash.lanes publicParam .top) (fun e => pure
      (held.leaves[e]?.getD ⟨0, 0⟩)) LAYER_HEIGHT b.val

/-- The opened chain ends of the top ceremony.
Job `V b + l` gives chain `l` of top key `b`. -/
def topEnds (outputs : List (List Bit)) : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT) :=
  Vector.ofFn fun b => Vector.ofFn fun l => digestAt (outputs.getD (V * b.val + l.val) []) 0

/-- The top output from the opened chain ends, namely the top tree with its root and its leaves.
It hashes each leaf once and computes the root from those leaves. -/
def topOutputOf {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) : m TreeOutput := do
  let leaves ← topLeaves hash publicParam chainEnds
  let root ← Merkle.root (nodeHash hash.lanes publicParam .top) (fun e => pure
      (leaves[e]?.getD ⟨0, 0⟩)) LAYER_HEIGHT
  pure (.top ⟨chainEnds, root⟩ leaves)

/-- The rows of `cpk`, the commitments and the randomizer value of top key `b` from the opened
values of a bottom ceremony, in the order of `bottomJobs`. -/
def bottomOpened (outputs : List (List Bit)) :
    Vector (Vector (Digest × Digest × Digest) V) (2 ^ LAYER_HEIGHT) × Vector Digest
        (2 ^ LAYER_HEIGHT) × Digest :=
  (Vector.ofFn fun k => Vector.ofFn fun l =>
      let bits := outputs.getD (V * k.val + l.val) []
      (digestAt bits 0, digestAt bits 1, digestAt bits 2),
    Vector.ofFn fun k => digestAt (outputs.getD (V * 2 ^ LAYER_HEIGHT + k.val) []) 0,
    digestAt (outputs.getD (V * 2 ^ LAYER_HEIGHT + 2 ^ LAYER_HEIGHT) []) 0)

/-- The public outputs of a tree, where `run` evaluates one ceremony by MPC or in the clear.
A bottom tree has two ceremonies with the randomizer search of its root between them.
The path of the top signature is over the kept leaves `held`. -/
def ceremonyOutput {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) : Tree → m (Option TreeOutput)
  | .top => do
      let some outputs ← run topJobs | pure none
      some <$> topOutputOf hash publicParam (topEnds outputs)
  | .bottom b => do
      let some outputs ← run (bottomJobs b) | pure none
      let (cpk, commitments, ρ) := bottomOpened outputs
      let unsigned : Tsig.BottomTree :=
        ⟨cpk, commitments, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩, Vector.replicate
            LAYER_HEIGHT ⟨0, 0⟩⟩⟩
      let root ← Tsig.treeRoot hash publicParam .bottom unsigned.ends b.val
      let base := halfOf 0 (← hash.lanes (thInput publicParam (.rnd .top (topKey b))
          (ρ.toArray ++ root.toArray)))
      let some (randomizer, x) ← Internal.findCodeword hash.lanes publicParam .top
          (topKey b) root.toArray base 0
          MAX_RANDOMIZER_TRIALS | pure none
      let some values ← run (signJobs b x) | pure none
      let path ← heldPath hash publicParam held b
      let signature : LayerSignature := ⟨randomizer, Vector.ofFn fun l => digestAt
          (values.getD l.val []) 0, path⟩
      let topRoot ← layerRoot hash.lanes publicParam .top b.val root.toArray signature
      if topRoot ≠ some held.root then pure none else
      pure (some (.bottom ⟨cpk, commitments, root, signature⟩))

variable (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings)

/-- The hash calls of the signing side as local steps of a ceremony. -/
def ceremonyHash : Tsig.Hash C (StateT (ℕ × ℕ) (PartyM hs C E G)) :=
  ⟨fun input => StateT.lift (localStep (hash.lanes input)), fun seed x => StateT.lift (localStep
      (hash.prf seed x)),
    fun key x message J => StateT.lift (localStep (hash.mask key x message J))⟩

/-- One ceremony at operator `i`.
It runs one PRSS setup and then each batch `k` of `jobs` with `buildingBlocks ctx k`, on the
counters of the next round label and the next batch tag. -/
def ceremonyRun (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs C E G)
    (i : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) : StateT (ℕ × ℕ) (PartyM hs C E G) (Option (List
        (List Bit))) := do
  let prss ← StateT.lift (prssSetup hash i)
  let ctx : Context C := ⟨i, keys, prss⟩
  batched settings.batchSize (fun jobs => do
    let (label, k) ← get
    let inputs ← StateT.lift (jobs.mapM (inputShares hash ctx))
    let (outputs, state) ← StateT.lift ((runJobs K (buildingBlocks ctx k jobs)
      (jobs.map (circuits keys.publicParam ·.kind)) inputs).run ⟨fun _ => [], label, k⟩)
    set (state.label, k + 1)
    pure (some outputs)) jobs

/-- The ceremonies of a tree at operator `i` with the building blocks `buildingBlocks`, each with
its own PRSS setup, with the local steps of `ceremonyOutput` between them. -/
def newTreeWith (buildingBlocks : Context C → ℕ → List Job → RunBuildingBlocks hs C E G)
    (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) : PartyM hs C E G TreeOutput := do
  let some output ← (ceremonyOutput (ceremonyHash hash) keys.publicParam
      (ceremonyRun hash K circuits settings buildingBlocks i keys) held tree).run' (0, 0) | failure
  pure output

/-- The ceremonies of a tree at operator `i` with the real building blocks. -/
def newTree (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop)
    (tree : Tree) : PartyM hs C E G TreeOutput :=
  newTreeWith hash K circuits settings (fun ctx _ _ => realRunBuildingBlocks hash K ctx
      settings.mode) i keys held tree

/-- The program of operator `i` in a run of `tree`, namely `newTree` on its own keys and kept top
tree.
An operator without them aborts. -/
def treeProgram (i : C.Party) (operator : OperatorState C) : Tree → PartyM hs C E RealSpec
    TreeOutput
  | .top => match operator.keys with
    | some keys => newTree hash K circuits settings i keys emptyHeld .top
    | none => failure
  | .bottom b => match operator.keys, operator.top with
    | some keys, some held => newTree hash K circuits settings i keys held (.bottom b)
    | _, _ => failure

end ThresholdLeanXmss.Dkg
