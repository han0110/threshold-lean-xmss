module

public import ThresholdLeanXmssDkg.Proofs.Ceremony
public import ThresholdLeanXmssDkg.Proofs.Bounds
public import ThresholdLeanXmssDkg.Proofs.Encoding
public import ThresholdLeanXmss.Proofs.Correctness
public import EthLib.Cryptography.Proofs.Merkle.Completeness

/-!
# Proofs: the clear ceremonies give the trees of the dealer

A ceremony with each job in the clear gives the tree of `Tsig.dealerKeyGen`.
With a fixed hash the two are equal, and the randomizer search of a bottom tree fails in both.
In the random-oracle model they agree on each path, so they fail together.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

/- A concrete height or trial count would let Lean unfold a whole tree or search. -/
attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee}

/-- The ceremonies of a tree with each job in the clear by `referenceJob`, with the PRF values
`F`. -/
def referenceTree {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (F : Tsig.Point → m Digest)
    (publicParam : PublicParam) (held : HeldTop) (tree : Tree) : m (Option TreeOutput) :=
  ceremonyOutput hash publicParam
    (fun jobs => some <$> jobs.mapM (referenceJob hash F publicParam)) held tree

/-! ## Bits of digests -/

/-- `digestOfBits` reads only the first 128 bits. -/
theorem digestOfBits_append {bits : List Bit} (h : bits.length = 128) (rest : List Bit) :
    digestOfBits (bits ++ rest) = digestOfBits bits := by
  have hget : ∀ k < 128, (bits ++ rest).getD k 0 = bits.getD k 0 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < bits.length by
      omega)]
  have hlo : ∑ k ∈ Finset.range 64, ((bits ++ rest).getD k 0).val * 2 ^ k =
      ∑ k ∈ Finset.range 64, (bits.getD k 0).val * 2 ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [hget k (by simp at hk; omega)]
  have hhi : ∑ k ∈ Finset.range 64, ((bits ++ rest).getD (64 + k) 0).val * 2 ^ k =
      ∑ k ∈ Finset.range 64, (bits.getD (64 + k) 0).val * 2 ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [hget (64 + k) (by simp at hk; omega)]
  simp only [digestOfBits, hlo, hhi]

theorem length_bitsOfDigest (d : Digest) : (bitsOfDigest d).length = 128 := by
  simp only [bitsOfDigest, List.length_ofFn]

theorem digestAt_bitsOfDigest (d : Digest) : digestAt (bitsOfDigest d) 0 = d := by
  simp [digestAt, digestOfBits_bitsOfDigest]

/-- The three digests of an opened row. -/
theorem digestAt_row (a b c : Digest) :
    digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 0 = a ∧
      digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 1 = b ∧
      digestAt (bitsOfDigest a ++ bitsOfDigest b ++ bitsOfDigest c) 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [digestAt, Nat.mul_zero, List.drop_zero, List.append_assoc]
    rw [digestOfBits_append (length_bitsOfDigest a), digestOfBits_bitsOfDigest]
  · simp only [digestAt, Nat.mul_one, List.append_assoc]
    rw [List.drop_left' (length_bitsOfDigest a), digestOfBits_append (length_bitsOfDigest b),
      digestOfBits_bitsOfDigest]
  · simp only [digestAt, List.append_assoc]
    rw [show 128 * 2 = 128 + 128 from rfl, ← List.drop_drop,
      List.drop_left' (length_bitsOfDigest a), List.drop_left' (length_bitsOfDigest b),
      digestOfBits_bitsOfDigest]

/-! ## Trees over leaves that agree in range -/

section Merkle

variable {m : Type → Type} [Monad m] {α : Type} (hash : Merkle.Position → α → α → m α)

/-- A node reads only the leaves below it. -/
theorem node_congr_leaves (leaves leaves' : ℕ → m α) :
    ∀ (level j : ℕ), (∀ k, j * 2 ^ level ≤ k → k < (j + 1) * 2 ^ level → leaves k = leaves' k) →
      Merkle.node hash leaves ⟨level, j⟩ = Merkle.node hash leaves' ⟨level, j⟩
  | 0, j, h => by
      rw [Merkle.node_zero, Merkle.node_zero, h j (by simp) (by simp)]
  | level + 1, j, h => by
      rw [Merkle.node_succ, Merkle.node_succ,
        node_congr_leaves leaves leaves' level (2 * j) fun k h1 h2 =>
          h k (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith),
        node_congr_leaves leaves leaves' level (2 * j + 1) fun k h1 h2 =>
          h k (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith)]

/-- The siblings of a node inside the first `2^(level + n)` leaves read only those leaves. -/
theorem siblings_congr_leaves (leaves leaves' : ℕ → m α) :
    ∀ (n : ℕ) (p : Merkle.Position), p.index < 2 ^ n →
      (∀ k < 2 ^ (p.level + n), leaves k = leaves' k) →
      Merkle.siblings hash leaves p n = Merkle.siblings hash leaves' p n
  | 0, _, _, _ => rfl
  | n + 1, p, hp, h => by
      simp only [Merkle.siblings]
      rw [show p.sibling = ⟨p.level, p.index ^^^ 1⟩ from rfl]
      have hsib : p.index ^^^ 1 < 2 ^ (n + 1) :=
        Nat.xor_lt_two_pow hp (Nat.one_lt_two_pow_iff.2 (by omega))
      rw [node_congr_leaves hash leaves leaves' p.level (p.index ^^^ 1) fun k _ h2 => h k (by
          calc k < ((p.index ^^^ 1) + 1) * 2 ^ p.level := h2
            _ ≤ 2 ^ (n + 1) * 2 ^ p.level := Nat.mul_le_mul_right _ hsib
            _ = 2 ^ (p.level + (n + 1)) := by rw [← pow_add, Nat.add_comm]),
        siblings_congr_leaves leaves leaves' n p.parent
          (by simp only [Merkle.Position.parent]; rw [pow_succ] at hp; omega)
          (fun k hk => h k (by simp only [Merkle.Position.parent] at hk; rw [show p.level +
            (n + 1) = p.level + 1 + n by omega]; exact hk))]

/-- The path of a leaf in range reads only the leaves in range. -/
theorem path_congr_leaves (leaves leaves' : ℕ → m α) (height j : ℕ) (hj : j < 2 ^ height)
    (h : ∀ k < 2 ^ height, leaves k = leaves' k) :
    Merkle.path hash leaves height j = Merkle.path hash leaves' height j :=
  siblings_congr_leaves hash leaves leaves' height ⟨0, j⟩ hj (by simpa using h)

end Merkle

/-! ## Batches and the jobs of each run -/

theorem mapM_map_out {n : Type → Type} [Monad n] [LawfulMonad n] {α β γ : Type} (g : β → γ)
    (f : α → n β) : ∀ l : List α, l.mapM (fun a => g <$> f a) = List.map g <$> l.mapM f
  | [] => by simp
  | a :: l => by simp [List.mapM_cons, mapM_map_out g f l]

theorem mapM_flatten {n : Type → Type} [Monad n] [LawfulMonad n] {α β : Type} (f : α → n β) :
    ∀ L : List (List α), L.flatten.mapM f = List.flatten <$> L.mapM (fun c => c.mapM f)
  | [] => by simp
  | c :: L => by
    rw [List.flatten_cons, List.mapM_append, mapM_flatten f L, List.mapM_cons]
    simp [map_bind]

theorem chunks_flatten_aux {β : Type} (size : ℕ) (l : List β) :
    ∀ m, ((List.range m).map fun k => (l.drop (size * k)).take size).flatten = l.take (size * m)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, chunks_flatten_aux size l m]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [show size * (m + 1) = size * m + size by ring, List.take_add]

/-- The chunks of a positive size give back the list. -/
theorem chunks_flatten {β : Type} (size : ℕ) (hsize : 0 < size) (l : List β) :
    (chunks size l).flatten = l := by
  unfold chunks
  rw [chunks_flatten_aux]
  refine List.take_of_length_le ?_
  have := Nat.div_add_mod (l.length + size - 1) size
  have := Nat.mod_lt (l.length + size - 1) hsize
  nlinarith [Nat.sub_add_cancel (show 1 ≤ l.length + size by omega)]

theorem foldlM_some_append {β : Type} : ∀ (L : List (List β)) (acc : List β),
    (L.map some).foldlM (fun acc batch => batch.map (acc ++ ·)) acc = some (acc ++ L.flatten)
  | [], acc => by simp
  | b :: L, acc => by
    simp only [List.map_cons, List.foldlM_cons, Option.map_some, Option.bind_eq_bind]
    show List.foldlM _ (acc ++ b) (List.map some L) = _
    rw [foldlM_some_append L (acc ++ b), List.flatten_cons, List.append_assoc]

/-- A run in batches of a positive size is the run of all jobs. -/
theorem batched_some {n : Type → Type} [Monad n] [LawfulMonad n] (size : ℕ) (hsize : 0 < size)
    (f : Job → n (List Bit)) (jobs : List Job) :
    batched size (fun js => some <$> js.mapM f) jobs = some <$> jobs.mapM f := by
  unfold batched
  rw [mapM_map_out, ← chunks_flatten size hsize jobs, mapM_flatten, chunks_flatten size hsize jobs]
  simp only [bind_map_left, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  have := foldlM_some_append a []
  rw [List.nil_append] at this
  exact congrArg pure this

/-- Every job of a list has the number of points that its kind takes. -/
def AllArity (jobs : List Job) : Prop := ∀ job ∈ jobs, job.points.length = job.kind.arity

theorem allArity_topJobs : AllArity topJobs := by
  intro job hjob
  simp only [topJobs, List.mem_flatMap, List.mem_map] at hjob
  obtain ⟨b, -, l, -, rfl⟩ := hjob
  rfl

theorem allArity_bottomJobs (b : Fin (2 ^ LAYER_HEIGHT)) : AllArity (bottomJobs b) := by
  intro job hjob
  simp only [bottomJobs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton]
    at hjob
  rcases hjob with (⟨k, -, l, -, rfl⟩ | ⟨k, -, rfl⟩) | rfl <;> rfl

theorem allArity_signJobs (b : Fin (2 ^ LAYER_HEIGHT)) (x : Vector (Fin CHAIN_LENGTH) V) :
    AllArity (signJobs b x) := by
  intro job hjob
  simp only [signJobs, List.mem_map] at hjob
  obtain ⟨l, -, rfl⟩ := hjob
  rfl

/-- `ceremonyOutput` runs only the jobs of its ceremonies. -/
theorem ceremonyOutput_congr {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)
    (publicParam : PublicParam) (run₁ run₂ : List Job → m (Option (List (List Bit))))
    (h : ∀ jobs, AllArity jobs → run₁ jobs = run₂ jobs) (held : HeldTop) (tree : Tree) :
    ceremonyOutput hash publicParam run₁ held tree =
      ceremonyOutput hash publicParam run₂ held tree := by
  cases tree with
  | top =>
    dsimp only [ceremonyOutput]
    rw [h _ allArity_topJobs]
  | bottom b =>
    have hs : ∀ x, run₁ (signJobs b x) = run₂ (signJobs b x) := fun x => h _ (allArity_signJobs b x)
    dsimp only [ceremonyOutput]
    rw [h _ (allArity_bottomJobs b)]
    simp only [hs]

/-! ## A fixed hash -/

section Fixed

variable (hash : Tsig.Hash C Id)

/-- With a fixed hash, chain `i` starts at `F` of position 0 of chain `i`. -/
theorem chainStarts_thresholdPrf (seeds : C.Term → Seed) (publicParam : PublicParam)
    (layer : Layer) (e : UInt32) :
    (chainStarts publicParam (Tsig.thresholdPrf hash seeds) layer e).run =
      Vector.ofFn fun i => (Tsig.F hash seeds (.chain layer e i ⟨0, by decide⟩)).run := by
  apply Vector.ext
  intro i hi
  simp only [chainStarts, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure,
    getElem_cast_flatMap_halves _ _ i hi, Vector.getElem_ofFn]
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · have hi' : (⟨2 * (i / 2), by simp only [V] at *; omega⟩ : Fin V) = ⟨i, hi⟩ :=
      Fin.ext (by simp only; omega)
    simp only [Tsig.thresholdPrf, Id.run_bind, Id.run_pure, halfOf, h2, hi']
    rfl
  · have hi' : (⟨2 * (i / 2) + 1, by simp only [V] at *; omega⟩ : Fin V) = ⟨i, hi⟩ :=
      Fin.ext (by simp only; omega)
    simp only [Tsig.thresholdPrf, Id.run_bind, Id.run_pure, halfOf, h2, hi']
    rfl

/-- In the identity monad, a monadic map is a map. -/
theorem mapM_run {α β : Type} (f : α → Id β) (l : List α) :
    (l.mapM f).run = l.map fun a => (f a).run := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

/-- With a fixed hash, the chain ends of a key walk each chain from `F` of its position 0. -/
theorem chainEnds_run (seeds : C.Term → Seed) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    (Tsig.chainEnds hash publicParam seeds layer e).run = Vector.ofFn fun i =>
      (chain hash.lanes publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide)
        (Tsig.F hash seeds (.chain layer e i ⟨0, by decide⟩)).run).run := by
  simp only [Tsig.chainEnds, Id.run_bind, chainStarts_thresholdPrf, HashSig.ofFnInOrder_run,
    Fin.getElem_fin, Vector.getElem_ofFn]

/-- With a fixed hash, the top tree has the chain ends of `chainEnds` and the root over them. -/
theorem topTree_run (seeds : C.Term → Seed) (publicParam : PublicParam) :
    (Tsig.topTree hash publicParam seeds).run =
      ⟨Vector.ofFn fun b => (Tsig.chainEnds hash publicParam seeds .top (topKey b)).run,
        (Tsig.treeRoot hash publicParam .top (fun e => (Vector.ofFn fun b =>
          (Tsig.chainEnds hash publicParam seeds .top (topKey b)).run)[e]?.getD
            (Vector.replicate V ⟨0, 0⟩)) 0).run⟩ := by
  simp only [Tsig.topTree, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_pure, topKey]

/-- With a fixed hash, the root of the top tree is the root over its chain ends. -/
theorem topTree_root (seeds : C.Term → Seed) (publicParam : PublicParam) :
    (Tsig.topTree hash publicParam seeds).run.root =
      (Tsig.treeRoot hash publicParam .top (fun e =>
        (Tsig.topTree hash publicParam seeds).run.chainEnds[e]?.getD
          (Vector.replicate V ⟨0, 0⟩)) 0).run := by
  rw [topTree_run]

/-- With a fixed hash, each leaf in range of `topLeaves` is the leaf hash of its chain ends. -/
theorem topLeaves_agree (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) (k : ℕ) (hk : k < 2 ^ LAYER_HEIGHT) :
    (pure ((topLeaves hash publicParam chainEnds).run[k]?.getD ⟨0, 0⟩) : Id Digest) =
      otsLeafHash hash.lanes publicParam .top (UInt32.ofNat k)
        (chainEnds[k]?.getD (Vector.replicate V ⟨0, 0⟩)) := by
  rw [Vector.getElem?_eq_getElem hk, Vector.getElem?_eq_getElem hk, Option.getD_some,
    Option.getD_some]
  simp only [topLeaves, HashSig.ofFnInOrder_run]
  rw [Vector.getElem_ofFn]
  exact Id.ext rfl

/-- With a fixed hash, a top output has the root of the dealer over its chain ends. -/
theorem topOutputOf_run (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    (topOutputOf hash publicParam chainEnds).run =
      .top ⟨chainEnds, (Tsig.treeRoot hash publicParam .top
          (fun e => chainEnds[e]?.getD (Vector.replicate V ⟨0, 0⟩)) 0).run⟩
        (topLeaves hash publicParam chainEnds).run := by
  simp only [topOutputOf, Id.run_bind, Id.run_pure, Tsig.treeRoot, Merkle.root]
  rw [node_congr_leaves _ _ _ LAYER_HEIGHT 0 fun k _ hk =>
    topLeaves_agree hash publicParam chainEnds k (by simpa using hk)]

/-- With a fixed hash, the clear job of a chain end walks the chain from `F` of its position 0. -/
theorem referenceJob_chainEnd (F : Tsig.Point → Id Digest) (publicParam : PublicParam) (e : UInt32)
    (l : Fin V) :
    (referenceJob hash F publicParam ⟨.chainEnd e l, [.chain .top e l (digit 0)]⟩).run =
      bitsOfDigest (chain hash.lanes publicParam .top e l 0 (CHAIN_LENGTH - 1) (by decide)
        (F (.chain .top e l (digit 0))).run).run := by
  simp only [referenceJob, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_map, Id.run_pure,
    List.getD_cons_zero]

/-- With a fixed hash, the opened chain ends of the clear top ceremony are those of the dealer. -/
theorem topEnds_referenceJob (seeds : C.Term → Seed) (publicParam : PublicParam) :
    topEnds (topJobs.mapM (referenceJob hash (Tsig.F hash seeds) publicParam)).run =
      (Tsig.topTree hash publicParam seeds).run.chainEnds := by
  rw [topTree_run]
  apply Vector.ext
  intro b hb
  apply Vector.ext
  intro l hl
  simp only [topEnds, Vector.getElem_ofFn, mapM_run, List.getD_eq_getElem?_getD,
    List.getElem?_map, getElem?_topJobs ⟨b, hb⟩ ⟨l, hl⟩, Option.map_some, Option.getD_some,
    chainEnds_run]
  rw [referenceJob_chainEnd, digestAt_bitsOfDigest]
  rfl

/-- **The clear top ceremony is the top tree of the dealer.**
With a fixed hash, it gives the chain ends and the root of `Tsig.topTree`, with their leaves. -/
theorem referenceTree_top (seeds : C.Term → Seed) (publicParam : PublicParam) (held : HeldTop) :
    (referenceTree hash (Tsig.F hash seeds) publicParam held .top).run =
      some (.top (Tsig.topTree hash publicParam seeds).run
        (topLeaves hash publicParam (Tsig.topTree hash publicParam seeds).run.chainEnds).run) := by
  dsimp only [referenceTree, ceremonyOutput]
  rw [bind_map_left, Id.run_bind, Id.run_map, topOutputOf_run, topEnds_referenceJob,
    ← topTree_root]

/-- With a fixed hash, the clear job of a row opens the row of `cpk` of the dealer. -/
theorem referenceJob_chainRow (seeds : C.Term → Seed) (publicParam : PublicParam) (e : UInt32)
    (l : Fin V) :
    let bits := (referenceJob hash (Tsig.F hash seeds) publicParam ⟨.chainRow e l,
      [.chain .bottom e l (digit 0), .chain .bottom e l (digit 1),
        .chain .bottom e l (digit 2)]⟩).run
    (digestAt bits 0, digestAt bits 1, digestAt bits 2) =
      (Tsig.chainRow hash publicParam seeds e l).run := by
  simp only [referenceJob, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_pure,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [(digestAt_row _ _ _).1, (digestAt_row _ _ _).2.1, (digestAt_row _ _ _).2.2]
  rfl

/-- With a fixed hash, the clear job of a commitment opens the commitment of the dealer. -/
theorem referenceJob_commitment (seeds : C.Term → Seed) (publicParam : PublicParam) (e : UInt32) :
    digestAt (referenceJob hash (Tsig.F hash seeds) publicParam
        ⟨.commitment e, [.randomizer .bottom e]⟩).run 0 =
      (Tsig.commitment hash publicParam e (Tsig.F hash seeds (.randomizer .bottom e)).run).run := by
  simp only [referenceJob, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_map, Id.run_pure,
    List.getD_cons_zero, digestAt_bitsOfDigest]

/-- With a fixed hash, the clear job of a randomizer value opens `F` of its point. -/
theorem referenceJob_randomizer (seeds : C.Term → Seed) (publicParam : PublicParam)
    (x : Tsig.Point) :
    digestAt (referenceJob hash (Tsig.F hash seeds) publicParam ⟨.randomizer, [x]⟩).run 0 =
      (Tsig.F hash seeds x).run := by
  simp only [referenceJob, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_pure,
    List.getD_cons_zero, digestAt_bitsOfDigest]

/-- With a fixed hash, the clear job of a chain value walks the chain from `F` of position 0. -/
theorem referenceJob_chainValue (seeds : C.Term → Seed) (publicParam : PublicParam) (e : UInt32)
    (l : Fin V) (p : Fin CHAIN_LENGTH) :
    digestAt (referenceJob hash (Tsig.F hash seeds) publicParam
        ⟨.chainValue e l p, [.chain .top e l (digit 0)]⟩).run 0 =
      (chain hash.lanes publicParam .top e l 0 p.val (by have := p.isLt; omega)
        (Tsig.F hash seeds (.chain .top e l (digit 0))).run).run := by
  simp only [referenceJob, List.mapM_cons, List.mapM_nil, Id.run_bind, Id.run_map, Id.run_pure,
    List.getD_cons_zero, digestAt_bitsOfDigest]

/-- With a fixed hash, the opened values of the clear bottom ceremony are the rows of `cpk`, the
commitments and the randomizer value of the dealer. -/
theorem bottomOpened_referenceJob (seeds : C.Term → Seed) (publicParam : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    bottomOpened ((bottomJobs b).mapM (referenceJob hash (Tsig.F hash seeds) publicParam)).run =
      ((ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => ofFnInOrder V fun i =>
          Tsig.chainRow hash publicParam seeds (Tsig.bottomKey b k) i).run,
        (ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
          Tsig.commitment hash publicParam (Tsig.bottomKey b k)
            (← Tsig.F hash seeds (.randomizer .bottom (Tsig.bottomKey b k)))).run,
        (Tsig.F hash seeds (.randomizer .top (topKey b))).run) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Vector.ext
    intro k hk
    apply Vector.ext
    intro l hl
    simp only [bottomOpened, Vector.getElem_ofFn, HashSig.ofFnInOrder_run, mapM_run,
      List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_bottomJobs_row b ⟨k, hk⟩ ⟨l, hl⟩, Option.map_some, Option.getD_some]
    exact referenceJob_chainRow hash seeds publicParam _ _
  · apply Vector.ext
    intro k hk
    simp only [bottomOpened, Vector.getElem_ofFn, HashSig.ofFnInOrder_run, mapM_run,
      List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_bottomJobs_commitment b ⟨k, hk⟩, Option.map_some, Option.getD_some,
      referenceJob_commitment, Id.run_bind]
  · simp only [bottomOpened, mapM_run, List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_bottomJobs_randomizer b, Option.map_some, Option.getD_some,
      referenceJob_randomizer]

/-- With a fixed hash, the chain values of the clear signature ceremony are those of `otsSign`. -/
theorem signValues_referenceJob (seeds : C.Term → Seed) (publicParam : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) (x : Vector (Fin CHAIN_LENGTH) V) :
    (Vector.ofFn fun l : Fin V => digestAt
        (((signJobs b x).mapM (referenceJob hash (Tsig.F hash seeds) publicParam)).run.getD
          l.val []) 0) =
      (ofFnInOrder V fun i => chain hash.lanes publicParam .top (UInt32.ofNat b.val) i 0 x[i]
        (by simp) (chainStarts publicParam (Tsig.thresholdPrf hash seeds) .top
          (UInt32.ofNat b.val)).run[i]).run := by
  apply Vector.ext
  intro l hl
  simp only [Vector.getElem_ofFn, HashSig.ofFnInOrder_run, mapM_run, signJobs,
    List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_finRange_fin ⟨l, hl⟩,
    Option.map_some, Option.getD_some, referenceJob_chainValue, chainStarts_thresholdPrf,
    Fin.getElem_fin]
  rfl

/-- In the identity monad, a bind applies the continuation to the value. -/
theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x.run :=
  rfl

/-- **The clear bottom ceremony is bottom tree `b` of the dealer.**
With a fixed hash and the kept leaves and root of the top tree, both fail together, namely when
the randomizer search fails or the top root differs, and otherwise they give the same tree. -/
theorem referenceTree_bottom (seeds : C.Term → Seed) (publicParam : PublicParam)
    (top : Tsig.TopTree) (held : HeldTop)
    (hleaves : held.leaves = (topLeaves hash publicParam top.chainEnds).run)
    (hroot : held.root = top.root) (b : Fin (2 ^ LAYER_HEIGHT)) :
    (referenceTree hash (Tsig.F hash seeds) publicParam held (.bottom b)).run =
      (Tsig.bottomTree hash publicParam seeds top b).run.map TreeOutput.bottom := by
  have hpath : (heldPath hash publicParam held b).run =
      (Tsig.treePath hash publicParam .top top.ends b.val).run := by
    unfold heldPath Tsig.treePath Tsig.TopTree.ends
    rw [hleaves]
    exact congrArg Id.run (path_congr_leaves _ _ _ LAYER_HEIGHT b.val b.isLt fun k hk =>
      topLeaves_agree hash publicParam _ k hk)
  dsimp only [referenceTree, ceremonyOutput]
  rw [bind_map_left, Id.run_bind]
  dsimp only
  rw [bottomOpened_referenceJob]
  dsimp only [Tsig.bottomTree, otsSign, Internal.otsSignTrials, randomizerBase, Tsig.thresholdPrf,
    topKey]
  generalize (ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => ofFnInOrder V fun i =>
    Tsig.chainRow hash publicParam seeds (Tsig.bottomKey b k) i) = cpkM
  generalize (ofFnInOrder (2 ^ LAYER_HEIGHT) fun k => do
    let ρ ← Tsig.F hash seeds (Tsig.Point.randomizer Layer.bottom (Tsig.bottomKey b k))
    Tsig.commitment hash publicParam (Tsig.bottomKey b k) ρ) = commitmentsM
  generalize Tsig.F hash seeds (Tsig.Point.randomizer Layer.top (UInt32.ofNat ↑b)) = ρM
  rw [Id.run_bind, Id.run_bind, id_bind_eq cpkM, id_bind_eq commitmentsM,
    id_bind_eq (Tsig.treeRoot _ _ _ _ _)]
  generalize (Tsig.treeRoot hash publicParam Layer.bottom _ ↑b).run = root
  rw [id_bind_eq ρM, id_bind_eq (hash.lanes _), id_bind_eq (pure _), Id.run_pure,
    id_bind_eq (Internal.findCodeword _ _ _ _ _ _ _ _),
    id_bind_eq (Internal.findCodeword _ _ _ _ _ _ _ _)]
  generalize (Internal.findCodeword hash.lanes publicParam Layer.top _ _ _ 0 _).run = found
  rcases found with _ | ⟨rho, x⟩
  · rfl
  dsimp only
  rw [bind_map_left, id_bind_eq (List.mapM _ _)]
  dsimp only
  rw [signValues_referenceJob, id_bind_eq (heldPath _ _ _ _), hpath,
    id_bind_eq (chainStarts _ _ _ _), id_bind_eq (ofFnInOrder V _), id_bind_eq (pure _),
    Id.run_pure]
  dsimp only
  rw [id_bind_eq (Tsig.treePath _ _ _ _ _), id_bind_eq (layerRoot _ _ _ _ _ _),
    id_bind_eq (layerRoot _ _ _ _ _ _), hroot]
  split_ifs <;> rfl

/-- With a fixed hash, the signature from the bottom tree of the dealer is the honest signature of
the dealer. -/
theorem heldSignature_eq_honestSignature (dealer : Tsig.Dealer C) (tree : Tsig.BottomTree)
    (leafIndex : LeafIndex) (message : Message)
    (htree : (Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top
      (Tsig.treeOf leafIndex)).run = some tree) :
    (heldSignature hash dealer.publicParam dealer.seeds tree leafIndex message).run =
      (Tsig.honestSignature hash dealer leafIndex message).run := by
  obtain ⟨hcpk, hcom⟩ := Tsig.bottomTree_some hash htree
  have hc : tree.commitments[Tsig.keyOf leafIndex] = (Tsig.commitment hash dealer.publicParam
      leafIndex (Tsig.F hash dealer.seeds (.randomizer .bottom leafIndex)).run).run := by
    simp only [hcom, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Tsig.bottomKey_treeOf_keyOf]
  have hsc : (Tsig.signCodeword hash dealer.publicParam tree.commitments[Tsig.keyOf leafIndex]
      leafIndex message (Tsig.F hash dealer.seeds (.randomizer .bottom leafIndex)).run).run =
      (Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
        (randomizerBase dealer.publicParam (Tsig.thresholdPrf hash dealer.seeds) .bottom leafIndex
          message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run := by
    rw [hc, Tsig.signCodeword, Id.run_bind]
    simp only [ne_eq, not_true_eq_false, ite_false, Id.run_bind]
    rfl
  have hots : (otsSign hash.lanes dealer.publicParam (Tsig.thresholdPrf hash dealer.seeds) .bottom
      leafIndex message.toArray).run =
      ((Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
        (randomizerBase dealer.publicParam (Tsig.thresholdPrf hash dealer.seeds) .bottom leafIndex
          message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run).map fun found =>
        (found.1, Vector.ofFn fun i => (chain hash.lanes dealer.publicParam .bottom leafIndex i 0
          (found.2[i]).val (by have := (found.2[i]).isLt; omega)
          (chainStarts dealer.publicParam (Tsig.thresholdPrf hash dealer.seeds) .bottom
            leafIndex).run[i]).run) :=
    otsSign_run
  unfold heldSignature Tsig.honestSignature
  rw [Id.run_bind, Id.run_bind, Id.run_bind, hsc, htree]
  dsimp only
  rw [Id.run_bind, hots]
  cases hr : (Internal.findCodeword hash.lanes dealer.publicParam .bottom leafIndex message.toArray
      (randomizerBase dealer.publicParam (Tsig.thresholdPrf hash dealer.seeds) .bottom leafIndex
        message.toArray).run 0 MAX_RANDOMIZER_TRIALS).run with
  | none => rfl
  | some found =>
    obtain ⟨rho, x⟩ := found
    simp only [Option.map_some]
    rw [Id.run_bind, HashSig.ofFnInOrder_run]
    refine congrArg Id.run (bind_congr fun path => ?_)
    refine congrArg (fun v => (pure (some ⟨leafIndex, ⟨rho, v, path⟩, tree.topSignature⟩) :
      Id (Option Signature))) (congrArg Vector.ofFn (funext fun l => ?_))
    have hrow : tree.cpk[Tsig.keyOf leafIndex][l] =
        (Tsig.chainRow hash dealer.publicParam dealer.seeds leafIndex l).run := by
      simp only [hcpk, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Tsig.bottomKey_treeOf_keyOf]
    rw [hrow, Tsig.chainStarts_thresholdPrf, ← Tsig.unmask_chainRow]
    by_cases hx : (x[l]).val < CHAIN_LENGTH - 1
    · simp only [hx, ite_true]
      rfl
    · simp only [hx, ite_false]
      generalize x[l] = y at hx ⊢
      obtain ⟨v, hv⟩ := y
      have h3 : v = 3 := by simp only [CHAIN_LENGTH] at hv hx; omega
      subst h3
      rfl

end Fixed

/-! ## The top agreement in any monad -/

/-- The top tree and its leaves, which both bottom computations start with. -/
def topWithLeaves {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (seeds : C.Term → Seed) : m (Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) := do
  let top ← Tsig.topTree hash publicParam seeds
  let leaves ← topLeaves hash publicParam top.chainEnds
  pure (top, leaves)

theorem topWithLeaves_run (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) :
    (topWithLeaves hash publicParam seeds).run = ((Tsig.topTree hash publicParam seeds).run,
      (topLeaves hash publicParam (Tsig.topTree hash publicParam seeds).run.chainEnds).run) := by
  dsimp only [topWithLeaves]
  rw [Id.run_bind, Id.run_bind, Id.run_pure]

/-- The top tree with its leaves, then bottom tree `b` of the dealer and the randomizer search of
its top signature. -/
def searchPair {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)) :
    m (((Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT)) × Option Tsig.BottomTree) ×
      Option (Randomizer × Vector Digest V)) := do
  let w ← topWithLeaves hash publicParam seeds
  let dealer ← Tsig.bottomTree hash publicParam seeds w.1 b
  let search ← Tsig.topSearch hash ⟨publicParam, seeds, fun _ => ⟨0, 0, 0, 0⟩, w.1⟩ b
  pure ((w, dealer), search)

open EthLib.Cryptography.Xmss.Internal (cacheTreeWith signRootWith) in
/-- With a fixed hash and the honest top tree, bottom tree `b` fails only if its search fails.
The proof is that of `Tsig.searches_of_honestSignature`. -/
theorem topSearch_of_bottomTree (hash : Tsig.Hash C Id) (dealer : Tsig.Dealer C)
    (htop : dealer.top = (Tsig.topTree hash dealer.publicParam dealer.seeds).run)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (h : (Tsig.bottomTree hash dealer.publicParam dealer.seeds dealer.top b).run = none) :
    (Tsig.topSearch hash dealer b).run = none := by
  by_contra hs
  obtain ⟨found, hfound⟩ := Option.ne_none_iff_exists'.mp hs
  have hrel := Tsig.relatedKey_keyGenFrom hash dealer htop ⟨0, 0, 0, 0⟩
  have hB := Tsig.bottomTree_run hrel b
  have hcache : ((cacheTreeWith hash.lanes (Tsig.dealerPrf hash dealer)
      (Internal.keyGenFrom hash.lanes (Tsig.dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2
        b.val).run.top).isOk = true := by
    rw [Tsig.topSearch, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind,
      Tsig.treeRoot_bottom hash dealer b _ (by simp [HashSig.ofFnInOrder_run])] at hfound
    simp only [cacheTreeWith, signRootWith, Id.run_bind, hrel.publicParam_eq,
      Tsig.otsSign_dealerPrf]
    rw [← hrel.publicParam_eq] at hfound
    erw [hfound]
    rfl
  rw [h] at hB
  revert hB hcache
  cases (cacheTreeWith hash.lanes (Tsig.dealerPrf hash dealer)
      (Internal.keyGenFrom hash.lanes (Tsig.dealerPrf hash dealer) ⟨0, 0, 0, 0⟩).run.2
        b.val).run.top with
  | error _ => exact fun _ h => absurd h (by simp [Except.isOk, Except.toBool])
  | ok _ => exact fun hB _ => by simp [Except.toOption] at hB

theorem searchPair_run (hash : Tsig.Hash C Id) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT))
    (h : (searchPair hash publicParam seeds b).run.1.2 = none) :
    (searchPair hash publicParam seeds b).run.2 = none := by
  dsimp only [searchPair] at h ⊢
  rw [id_bind_eq, id_bind_eq, id_bind_eq, topWithLeaves_run] at h ⊢
  exact topSearch_of_bottomTree hash ⟨publicParam, seeds, _, _⟩ rfl b h

section Map

open Reduction.MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (hash : Tsig.Hash C m)

include map_pure map_bind

theorem topLeaves_map_monad (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    φ (topLeaves hash publicParam chainEnds) =
      topLeaves (mapHash φ hash) publicParam chainEnds := by
  simp only [topLeaves, HashSig.ofFnInOrder_map_monad φ map_pure map_bind, otsLeafHash,
    th_map_monad φ map_pure map_bind]
  rfl

theorem topOutputOf_map_monad (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    φ (topOutputOf hash publicParam chainEnds) =
      topOutputOf (mapHash φ hash) publicParam chainEnds := by
  simp only [topOutputOf, map_bind, map_pure, topLeaves_map_monad φ map_pure map_bind,
    Merkle.root, Merkle.node_map _ φ map_bind, nodeHash, th_map_monad φ map_pure map_bind]
  rfl

theorem heldPath_map_monad (publicParam : PublicParam) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (heldPath hash publicParam held b) = heldPath (mapHash φ hash) publicParam held b := by
  simp only [heldPath, Merkle.path_map _ φ map_pure map_bind, nodeHash,
    th_map_monad φ map_pure map_bind, map_pure]
  rfl

theorem referenceJob_map_monad [LawfulMonad m] [LawfulMonad m'] (F : Tsig.Point → m Digest)
    (publicParam : PublicParam) (job : Job) :
    φ (referenceJob hash F publicParam job) =
      referenceJob (mapHash φ hash) (fun x => φ (F x)) publicParam job := by
  rcases job with ⟨kind, points⟩
  cases kind <;>
    simp only [referenceJob, map_bind, map_pure, mapM_map_monad φ map_pure map_bind,
      HashSig.map_monad_map φ map_pure map_bind, chain_map_monad φ map_pure map_bind,
      commitment_map_monad φ map_pure map_bind, chainStep, th_map_monad φ map_pure map_bind] <;>
    rfl

theorem referenceTree_map_monad [LawfulMonad m] [LawfulMonad m'] (seeds : C.Term → Seed)
    (publicParam : PublicParam) (held : HeldTop) (tree : Tree) :
    φ (referenceTree hash (Tsig.F hash seeds) publicParam held tree) =
      referenceTree (mapHash φ hash) (Tsig.F (mapHash φ hash) seeds) publicParam held tree := by
  have hF : (fun x => φ (Tsig.F hash seeds x)) = Tsig.F (mapHash φ hash) seeds :=
    funext fun x => F_map_monad φ map_pure map_bind hash seeds x
  have hrun : ∀ jobs : List Job,
      φ (some <$> jobs.mapM (referenceJob hash (Tsig.F hash seeds) publicParam)) =
        some <$> jobs.mapM (referenceJob (mapHash φ hash) (Tsig.F (mapHash φ hash) seeds)
          publicParam) := fun jobs => by
    rw [HashSig.map_monad_map φ map_pure map_bind, mapM_map_monad φ map_pure map_bind]
    simp only [referenceJob_map_monad φ map_pure map_bind, hF]
  cases tree with
  | top =>
      simp only [referenceTree, ceremonyOutput, map_bind, hrun]
      refine bind_congr fun outputs => ?_
      rcases outputs with _ | outputs
      · exact map_pure _
      · simp only [HashSig.map_monad_map φ map_pure map_bind,
          topOutputOf_map_monad φ map_pure map_bind]
  | bottom b =>
      simp only [referenceTree, ceremonyOutput, map_bind, hrun]
      refine bind_congr fun outputs => ?_
      rcases outputs with _ | outputs
      · exact map_pure _
      · simp only [map_bind, treeRoot_map_monad φ map_pure map_bind,
          findCodeword_map_monad φ map_pure map_bind]
        refine bind_congr fun root => bind_congr fun lift => bind_congr fun found => ?_
        rcases found with _ | ⟨randomizer, x⟩
        · exact map_pure _
        · simp only [map_bind, hrun]
          refine bind_congr fun values => ?_
          rcases values with _ | values
          · exact map_pure _
          · simp only [map_bind, heldPath_map_monad φ map_pure map_bind,
              layerRoot_map_monad φ map_pure map_bind]
            refine bind_congr fun path => bind_congr fun topRoot => ?_
            split <;> exact map_pure _

theorem searchPair_map_monad [LawfulMonad m] [LawfulMonad m'] (publicParam : PublicParam)
    (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT)) :
    φ (searchPair hash publicParam seeds b) = searchPair (mapHash φ hash) publicParam seeds b := by
  simp only [searchPair, topWithLeaves, map_bind, map_pure, topTree_map_monad φ map_pure map_bind,
    topLeaves_map_monad φ map_pure map_bind, bottomTree_map_monad φ map_pure map_bind,
    Tsig.topSearch_map_monad φ map_pure map_bind]

end Map

/-! ## The random-oracle model -/

section Table

open Reduction.MapMonad (mapHash)
open Tsig (idProb idProb_pure idProb_bind tableSim_pure tableSim_bind)
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec)

variable {ι : Type} {hs : OracleSpec ι}

/-- With the queries answered by a table `f`, the hash calls of `hash` are those of `fixed f`. -/
def IsTableHash (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (fixed : QueryImpl hs Id → Tsig.Hash C Id) : Prop :=
  ∀ f, mapHash (simulateQ (unifFwdAnswerImpl f)) hash = mapHash idProb (fixed f)

theorem isTableHash_romHash : IsTableHash (Tsig.romHash C) (Tsig.tableHash C) :=
  Tsig.mapHash_romHash

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- A result of a lazy run from a cache is a result with the answers of a table. -/
theorem exists_table_of_mem_support_runIn {α : Type} (cache : hs.QueryCache)
    (oa : OracleComp (unifSpec + hs) α) {x : α} (hx : x ∈ support (runIn (lazyFrom cache) oa)) :
    ∃ f : QueryImpl hs Id, cache.AgreesWithFn f ∧
      x ∈ support (simulateQ (unifFwdAnswerImpl f) oa) := by
  have hrun : runIn (lazyFrom cache) oa = (simulateQ hs.romImpl oa).run' cache := pure_bind _ _
  rw [hrun, StateT.run'_eq, support_map] at hx
  obtain ⟨⟨x, cache'⟩, hx, rfl⟩ := hx
  exact (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff oa cache x).2 ⟨cache', hx⟩

/-! ## The same failure probability -/

/-- A computation that runs after an event and is not read keeps the probability of the event.
The proof is that of `Tsig.prEvent_append`, on each oracle. -/
theorem prEvent_append_lazy {α β γ δ : Type} (V : OracleComp (unifSpec + hs) α)
    (K : α → OracleComp (unifSpec + hs) γ) (proj : α → β) (g : α → γ → δ) (cache : hs.QueryCache)
    (E : β → Prop) (P : δ → Prop) (hP : ∀ a c, P (g a c) ↔ E (proj a)) :
    Pr{let x ← (simulateQ hs.romImpl (V >>= fun a => K a >>= fun c => pure (g a c))).run'
        cache}[P x] =
      Pr{let y ← (simulateQ hs.romImpl (proj <$> V)).run' cache}[E y] := by
  have hR : Pr{let y ← (simulateQ hs.romImpl (proj <$> V)).run' cache}[E y] =
      Pr{let z ← (simulateQ hs.romImpl V).run cache}[E (proj z.1)] := by
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map]
  rw [hR, run'_simulateQ_romImpl_bind]
  have key := prEvent_bind_congr_of_forall ((simulateQ hs.romImpl V).run cache)
    (fun z => (simulateQ hs.romImpl (K z.1 >>= fun c => pure (g z.1 c))).run' z.2)
    (fun z => (pure z : ProbComp _)) (fun _ x => P x) (fun _ w => E (proj w.1)) fun z => ?_
  · simpa only [prEvent_norm, bind_assoc, pure_bind] using key
  have hsupp : ∀ x ∈ support ((simulateQ hs.romImpl (K z.1 >>= fun c => pure (g z.1 c))).run'
      z.2), P x ↔ E (proj z.1) := fun x hx => by
    obtain ⟨c, -, hc⟩ := (mem_support_bind_iff _ _ _).1 (support_simulateQ_run'_subset _ _ _ hx)
    rw [support_pure, Set.mem_singleton_iff] at hc
    rw [hc]
    exact hP z.1 c
  by_cases hz : E (proj z.1)
  · rw [(prEvent_eq_one_iff _ _).2 fun x hx => (hsupp x hx).2 hz,
      (prEvent_eq_one_iff _ _).2 fun w hw => by
        rw [support_pure, Set.mem_singleton_iff] at hw; rwa [hw]]
  · rw [(prEvent_eq_zero_iff _ _).2 fun x hx => fun h => hz ((hsupp x hx).1 h),
      (prEvent_eq_zero_iff _ _).2 fun w hw => by
        rw [support_pure, Set.mem_singleton_iff] at hw; rwa [hw]]

/-- Two computations after a common prefix commute in the lazy model.
The proof is that of `Tsig.prEvent_comm`, on each oracle. -/
theorem prEvent_comm_lazy {α β γ δ : Type} (A : OracleComp (unifSpec + hs) α)
    (X : α → OracleComp (unifSpec + hs) β) (Y : α → OracleComp (unifSpec + hs) γ)
    (W : α → β → γ → OracleComp (unifSpec + hs) δ) (cache : hs.QueryCache) (P : δ → Prop) :
    Pr{let y ← (simulateQ hs.romImpl
          (A >>= fun a => X a >>= fun b => Y a >>= fun r => W a b r)).run' cache}[P y] =
      Pr{let y ← (simulateQ hs.romImpl
          (A >>= fun a => Y a >>= fun r => X a >>= fun b => W a b r)).run' cache}[P y] := by
  rw [run'_simulateQ_romImpl_bind, run'_simulateQ_romImpl_bind]
  refine EvalDistEq.prEvent_eq (EvalDistEq.bind_right _ fun z => ?_) P
  rw [StateT.run'_eq, StateT.run'_eq]
  exact (run_bind_bind_comm (X z.1) (Y z.1) (W z.1) z.2).map Prod.fst

end Table

/-! ## The bound of the search on the byte oracle -/

section Search

open Reduction.MapMonad (mapHash)
open Tsig (idProb idProb_pure idProb_bind)
open EthLib.Cryptography.SufCma (runIn)
open EthLib.Cryptography.HashSig (HashSpec)

/-- **Bottom tree `b` of the dealer fails with probability at most `searchFailure`.**
After the top tree and its leaves, from a cache with no trial input of top key `b`.
The proof is that of `Tsig.prEvent_topSearch_none`. -/
theorem prEvent_bottomTree_none (cache : HashSpec.QueryCache) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (b : Fin (2 ^ LAYER_HEIGHT))
    (hcache : CacheAvoids (IsTrialQuery (Address.msg .top (UInt32.ofNat b.val)) 4) cache) :
    Pr{let z ← runIn (lazyFrom cache) (topWithLeaves (Tsig.romHash C) publicParam seeds >>= fun w =>
        Tsig.bottomTree (Tsig.romHash C) publicParam seeds w.1 b)}[z = none] ≤
      Tsig.searchFailure := by
  have hrun : ∀ {α : Type} (oa : OracleComp (unifSpec + HashSpec) α),
      runIn (lazyFrom cache) oa = (simulateQ HashSpec.romImpl oa).run' cache :=
    fun _ => pure_bind _ _
  let K := topWithLeaves (Tsig.romHash C) publicParam seeds
  let Y := fun w : Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT) =>
    Tsig.bottomTree (Tsig.romHash C) publicParam seeds w.1 b
  let S := fun w : Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT) =>
    Tsig.topSearch (Tsig.romHash C) ⟨publicParam, seeds, fun _ => ⟨0, 0, 0, 0⟩, w.1⟩ b
  have hY := prEvent_append_lazy (K >>= fun w => Y w >>= fun y => pure (w, y)) (fun p => S p.1)
    Prod.snd (fun p s => (p, s)) cache (· = none) (fun t => t.1.2 = none) fun _ _ => Iff.rfl
  have hS := prEvent_append_lazy (K >>= fun w => S w >>= fun s => pure (w, s)) (fun p => Y p.1)
    Prod.snd (fun p y => ((p.1, y), p.2)) cache (· = none) (fun t => t.2 = none) fun _ _ => Iff.rfl
  have hcomm := prEvent_comm_lazy K Y S (fun w y s => pure ((w, y), s)) cache fun t => t.2 = none
  simp only [bind_assoc, pure_bind, map_bind, map_pure] at hY hS hcomm
  rw [hrun]
  change Pr{let z ← (simulateQ HashSpec.romImpl (K >>= Y)).run' cache}[z = none] ≤ _
  rw [show (K >>= Y) = K >>= fun w => Y w >>= fun y => pure y by simp only [bind_pure], ← hY]
  refine (prEvent_mono_of_support _ _ (fun t => t.2 = none) fun t ht h' => ?_).trans ?_
  · rw [← hrun] at ht
    obtain ⟨f, -, hf⟩ := exists_table_of_mem_support_runIn cache _ ht
    change t ∈ support (simulateQ (unifFwdAnswerImpl f)
      (searchPair (Tsig.romHash C) publicParam seeds b)) at hf
    rw [searchPair_map_monad _ (simulateQ_pure _) (simulateQ_bind _), isTableHash_romHash f,
      ← searchPair_map_monad idProb idProb_pure idProb_bind] at hf
    simp only [idProb, support_pure, Set.mem_singleton_iff] at hf
    rw [hf] at h' ⊢
    exact searchPair_run _ publicParam seeds b h'
  rw [hcomm, hS, show (K >>= fun w => S w >>= fun s => pure s) = K >>= S by simp only [bind_pure]]
  have hK : IsQueryBoundP K (IsTrialQuery (Address.msg .top (UInt32.ofNat b.val)) 4) 0 :=
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _
      fun _ => Tsig.chainEnds_avoids _ _ _ _ _ _ _) fun _ =>
        isQueryBoundP_bind_zero _ _ (Tsig.treeRoot_avoids _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        Tsig.th_avoids _ _ _ _ _ (by intro h; cases h) _) fun _ => isQueryBoundP_pure _ _ _
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTrialQuery (Address.msg .top
      (UInt32.ofNat b.val)) 4)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl hK hcache hz) fun w c hc => ?_
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTrialQuery (Address.msg .top
      (UInt32.ofNat b.val)) 4)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl
      (ofFnInOrder_isQueryBoundP_zero _ _ fun _ => ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        Tsig.chainRow_avoids _ _ _ _ _ _ _) hc hz) fun cpk c' hc' => ?_
  refine prEvent_run'_romImpl_bind_le (CacheAvoids (IsTrialQuery (Address.msg .top
      (UInt32.ofNat b.val)) 4)) _ _ _
    (fun _ hz => cache_eq_none_of_mem_support_run_romImpl (Tsig.treeRoot_avoids _ _ _ _ _ _ _) hc'
      hz) fun root c'' hc'' => ?_
  exact Tsig.prEvent_otsSign_none publicParam seeds .top _ root.toArray _ hc''

/-- The term of the search of the signing side is the term `searchFailure` of the DKG claims. -/
theorem toReal_searchFailure : Tsig.searchFailure.toReal = searchFailure := by
  simp only [Tsig.searchFailure, searchFailure, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]

end Search

end ThresholdLeanXmss.Dkg
