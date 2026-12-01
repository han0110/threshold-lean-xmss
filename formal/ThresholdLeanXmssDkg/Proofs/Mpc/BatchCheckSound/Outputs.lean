module

public import ThresholdLeanXmssDkg.Proofs.Trees.Ceremony
public import ThresholdLeanXmssDkg.Proofs.Completeness.DealerRun
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Event

/-!
# The outputs of a batch and of a tree

Right tuples and a good opening give a right output of one batch.
`openedSums_agree` states that two honest operators that pass the hash check of `OpenRep` of one
batch open the same sums, when their shares agree, the honest messages arrive as sent, and
`CopySound` holds at both receivers.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCompletenessProof (jobCore referenceJob_eq_jobCore eval_eq_jobCore
  jobCore_congr_mpc)

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The tree of the right outputs -/

section Reference

variable (prims : Primitives hs C) (circuits : Circuits)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `mapM` in `Id` is `map`. -/
theorem id_mapM_run' {β γ : Type} (f : β → Id γ) :
    ∀ l : List β, (l.mapM f : Id (List γ)) = pure (l.map fun b => (f b).run)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, id_mapM_run' f l]; rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The PRF value of a point with `H` fixed to `h`. -/
theorem F_tsigAt_run (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (x : Tsig.Point) :
    (Tsig.F (tsigAt prims h) seeds x).run =
      (C.terms.map fun T => prims.prfDecode (seeds T) x (h (prims.prfCell (seeds T) x))).foldl
        Tsig.xor ⟨0, 0⟩ := by
  unfold Tsig.F
  rw [Id.run_bind, id_mapM_run']
  simp only [tsigAt, mapHash, roTsig, roPrf, D_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, a circuit that computes `Th` gives `referenceJob` on each job of its
arity, when the lanes calls under `h` agree with `Th` on the inputs of the MPC. -/
theorem D_evalJob_eq_referenceJob {Th : HashInput → HashOutput}
    (hc : CircuitsCompute C circuits Th) {h : (t : ι) → hs.Range t}
    (hH : ∀ x, MpcInput (lanesBytes x) → (tsigAt prims h).lanes x = (fixedHash C Th).lanes x)
    (parameter : PublicParam) (seeds : C.Term → Seed) (job : Job)
    (harity : job.points.length = job.kind.arity) :
    D prims h (roEvalJob prims circuits parameter seeds job) =
      (referenceJob (tsigAt prims h) (Tsig.F (tsigAt prims h) seeds) parameter job).run := by
  rw [D_evalJob, referenceJob_eq_jobCore, Id.run_bind, id_mapM_run',
    eval_eq_jobCore hc _ _ _ (by rw [List.length_map]; exact harity),
    ← jobCore_congr_mpc (tsigAt prims h) (fixedHash C Th) hH]
  simp only [F_tsigAt_run]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, the tree of the right outputs is `referenceTree`, when the circuits
compute `Th` and the lanes calls under `h` agree with `Th` on the inputs of the MPC. -/
theorem ceremonyAt_eq_referenceTree {Th : HashInput → HashOutput}
    (hc : CircuitsCompute C circuits Th) {h : (t : ι) → hs.Range t}
    (hH : ∀ x, MpcInput (lanesBytes x) → (tsigAt prims h).lanes x = (fixedHash C Th).lanes x)
    (parameter : PublicParam) (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree) :
    ceremonyAt prims circuits parameter seeds h held tree =
      (referenceTree (tsigAt prims h) (Tsig.F (tsigAt prims h) seeds) parameter held tree).run := by
  unfold ceremonyAt referenceTree
  refine ceremonyOutput_congr _ _ _ _ (fun js hjs => ?_) held tree
  rw [evalRun_eq, id_mapM_run']
  refine congrArg (fun l => (pure (some l) : Id _)) (List.map_congr_left fun job hjob => ?_)
  exact D_evalJob_eq_referenceJob prims circuits hc hH parameter seeds job (hjs job hjob)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- For the typed primitives, a good `h` agrees with `Th` on the lanes inputs of the MPC. -/
theorem tsigAt_lanes_typed (Th : HashInput → HashOutput) (aes : Aes)
    (h : (t : HashInput ⊕ SetupQuery C) → (DkgSpec C).Range t)
    (hg : Good (Primitives.typed (C := C) Th aes) h) :
    ∀ x, MpcInput (lanesBytes x) →
      (tsigAt (Primitives.typed (C := C) Th aes) h).lanes x = (fixedHash C Th).lanes x := by
  intro x hx
  have hfix : (Primitives.typed (C := C) Th aes).fixed (.inl (lanesBytes x)) =
      some (Th (lanesBytes x)) := by
    show typedCache Th (.inl (lanesBytes x)) = _
    simp [typedCache, QueryCache.ofFn_apply, hx]
  simp only [tsigAt, mapHash, roTsig, roLanes, D_map]
  show (pure (ofOutputLanes (h (.inl (lanesBytes x)))) : Id _) =
    pure (ofOutputLanes (Th (lanesBytes x)))
  rw [hg _ _ hfix]

end Reference

/-! ## The program of one operator with `H` fixed -/

section Program

variable {E : Type} {κ : Type} {G : OracleSpec κ}

/-- The oracles of an operator with `H` fixed to `h`.
Private sampling, `PRG`, the rounds and the calls stay free queries. -/
def fixHash (h : (t : ι) → hs.Range t) : QueryImpl (PartySpec (RoSpec hs C) C E G) (OracleComp
    (PartySpec (RoSpec hs C) C E G)) :=
  fun t => match t with
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl q))) => pure (h q)
  | t => OracleComp.lift (OracleSpec.query t)

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A local step of one decoded `H` call has the value with `H` fixed to `h`. -/
theorem fixHash_oracleStep_map_query (h : (t : ι) → hs.Range t) {β : Type} (t : ι)
    (g : hs.Range t → β) :
    simulateQ (fixHash (E := E) (G := G) h) (oracleStep (g <$> (query (spec := RoSpec hs C)
        (.inl t) :
        OracleComp (RoSpec hs C) _)) : PartyM (RoSpec hs C) C E G β).run =
      pure (some (D prims h (g <$> (query (spec := RoSpec hs C) (.inl t) :
        OracleComp (RoSpec hs C) _)))) := by
  rw [D_map, D_hashQuery]
  simp [oracleStep, localStep, OptionT.run_lift]
  rfl

variable (h : (t : ι) → hs.Range t) (right : List Job → Option (List (List Bit)) → Prop)

end Program

/-! ## The program of a tree with the log of its batches -/

section Logged

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The outputs of one batch are right.
They are the circuit values of its jobs on the PRF values of `seeds`, with `H` fixed to `h`. -/
def RightBatch (h : (t : ι) → hs.Range t) (parameter : PublicParam) (seeds : C.Term → Seed)
    (jobs : List Job) (outputs : Option (List (List Bit))) : Prop :=
  outputs = some (jobs.map fun job => D prims h (roEvalJob prims circuits parameter seeds job))

end Logged

/-! ## The runs of a tree on the network -/

section Network

variable {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- Right tuples of one batch.
On the honest views of the tuples `x`, each position of each tuple has `z = x * y`.
It is the negation of `WrongTuple`. -/
def RightTuples (D : C.Coalition) (x : C.Party → List (Tuple C)) : Prop :=
  ¬ WrongTuple D x

end Network

/-! ## The values that the honest operators fix -/

section Fixed

/-- With no `seedsDiffer`, each honest holder of a term with keys holds the seed of the game. -/
theorem seed_eq_gameSeeds (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (hsame : seedsDiffer D keys = false) (i : C.Party) (hi : i ∉ D.1) (ki : Tsig.Keys C)
        (hk : keys i = some ki)
    (T : C.Term) (hT : i ∈ C.holders T) : ki.seed T = gameSeeds D keys T := by
  unfold gameSeeds
  split
  · rename_i j hj
    have hj' := List.find?_some hj
    simp only [decide_eq_true_eq] at hj'
    obtain ⟨hjT, hjD, hjk⟩ := hj'
    obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hjk
    rw [hkj]
    by_contra hne
    have : seedsDiffer D keys = true := by
      unfold seedsDiffer
      exact decide_eq_true ⟨i, j, ki, kj, hi, hjD, hk, hkj, Or.inr (Or.inl ⟨T, hT, hjT, hne⟩)⟩
    simp [hsame] at this
  · rename_i hnone
    have := List.find?_eq_none.1 hnone i (List.mem_finRange i)
    simp [hT, hi, hk] at this

/-- With no `seedsDiffer`, each honest operator with keys holds the parameter of the game. -/
theorem parameter_eq_gameParameter (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C))
    (hsame : seedsDiffer D keys = false) (i : C.Party) (hi : i ∉ D.1) (ki : Tsig.Keys C)
        (hk : keys i = some ki) :
    ki.publicParam = gameParam D keys := by
  unfold gameParam
  split
  · rename_i j hj
    have hj' := List.find?_some hj
    simp only [decide_eq_true_eq] at hj'
    obtain ⟨hjD, hjk⟩ := hj'
    obtain ⟨kj, hkj⟩ := Option.isSome_iff_exists.1 hjk
    rw [hkj]
    by_contra hne
    have : seedsDiffer D keys = true := by
      unfold seedsDiffer
      exact decide_eq_true ⟨i, j, ki, kj, hi, hjD, hk, hkj, Or.inl hne⟩
    simp [hsame] at this
  · rename_i hnone
    have := List.find?_eq_none.1 hnone i (List.mem_finRange i)
    simp [hi, hk] at this

end Fixed

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The holder that `reconstruct` reads -/

section Glue

/-- The first honest holder of term `T` in the order of `C.parties`.
`reconstruct` on the honest views reads term `T` from it. -/
def refHolder (D : C.Coalition) (T : C.Term) : C.Party :=
  (C.parties.find? fun j => j ∈ C.holders T ∧ j ∉ D.1).get (by
    obtain ⟨j, hj, hjD⟩ := exists_honest_holder D T
    exact List.find?_isSome.2 ⟨j, List.mem_finRange j, by simp [hj, hjD]⟩)

theorem refHolder_spec (D : C.Coalition) (T : C.Term) : refHolder D T ∈ C.holders T ∧ refHolder D T
    ∉ D.1 := by
  unfold refHolder
  generalize_proofs hp
  have h := List.find?_some (Option.some_get hp).symm
  simpa using h

theorem reconstruct_honest {α : Type} [Inhabited α] (D : C.Coalition) (views : C.Party → Option
    (C.Term → α))
    (f : C.Party → C.Term → α) (hv : ∀ j, views j = if j ∈ D.1 then none else some (f j))
        (T : C.Term) :
    reconstruct views T = f (refHolder D T) T := by
  have key : ∀ l : List C.Party,
      ((l.filterMap fun i => if i ∈ C.holders T then views i else none).head?.map (· T)) =
        (l.find? fun j => j ∈ C.holders T ∧ j ∉ D.1).map fun j => f j T := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ∈ C.holders T ∧ a ∉ D.1
      · simp [hv a, ha.1, ha.2, List.find?_cons_of_pos]
      · rw [List.find?_cons_of_neg (by simpa using ha), ← ih, List.filterMap_cons]
        by_cases h1 : a ∈ C.holders T
        · have h2 : a ∈ D.1 := by tauto
          simp [h1, hv a, h2]
        · simp [h1]
  unfold reconstruct refHolder
  rw [key, Option.map_eq_some_iff.2 ⟨_, Option.some_get _ |>.symm, rfl⟩]
  rfl

end Glue

/-! ## The trace of one batch at one operator -/

section Trace

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)
    (jobs : List Circuit)

/-- One AND layer of `runJobs` with the products `zs l` of layer `l`. -/
def layerStep (zs : ℕ → Shares C Bit) (p : List (C.Term → List Bit) × List (Tuple C)) (l : ℕ) :
    List (C.Term → List Bit) × List (Tuple C) :=
  (appendLayer jobs l p.1 (zs l),
    p.2 ++ [⟨layerX K jobs l p.1, layerY K jobs l p.1, zs l, (gatesAt jobs l).length, mode⟩])

/-- The wires and the tuples after the first `d` AND layers of `runJobs` on `inputs`, with the
products `zs`. -/
def layerPrefix (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit) (d : ℕ) :
    List (C.Term → List Bit) × List (Tuple C) :=
  (List.range d).foldl (layerStep K mode jobs zs) (inputs, [])

/-- The tuples that `runJobs` on `inputs` gives to the check, with the products `zs` of the layers
and the sharing `v'` after `Rerand`. -/
def batchTuples (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit) (v' : Shares C Bit) :
    List (Tuple C) :=
  (layerPrefix K mode jobs inputs zs (depth jobs)).2 ++
    [⟨outputShares K jobs (layerPrefix K mode jobs inputs zs (depth jobs)).1, one K, v',
        (outputsOf jobs).length, .peer⟩]

theorem layerPrefix_succ (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit) (d : ℕ) :
    layerPrefix K mode jobs inputs zs (d + 1) = layerStep K mode jobs zs
        (layerPrefix K mode jobs inputs zs d) d := by
  simp [layerPrefix, List.range_succ, List.foldl_append]

theorem layerPrefix_tuples (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit) (d : ℕ) :
    (layerPrefix K mode jobs inputs zs d).2 = (List.range d).map fun l =>
      ⟨layerX K jobs l (layerPrefix K mode jobs inputs zs l).1, layerY K jobs l
          (layerPrefix K mode jobs inputs zs l).1,
        zs l, (gatesAt jobs l).length, mode⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [layerPrefix_succ, layerStep, ih, List.range_succ, List.map_append, List.map_singleton]

theorem length_batchTuples (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit)
    (v' : Shares C Bit) :
    (batchTuples K mode jobs inputs zs v').length = depth jobs + 1 := by
  simp [batchTuples, layerPrefix_tuples]

theorem batchTuples_layer (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit)
    (v' : Shares C Bit) (l : ℕ)
    (hl : l < depth jobs) :
    (batchTuples K mode jobs inputs zs v')[l]? = some ⟨layerX K jobs l
        (layerPrefix K mode jobs inputs zs l).1,
      layerY K jobs l (layerPrefix K mode jobs inputs zs l).1, zs l,
          (gatesAt jobs l).length, mode⟩ := by
  rw [batchTuples, List.getElem?_append_left (by simpa [layerPrefix_tuples] using hl),
      layerPrefix_tuples]
  simp [List.getElem?_range hl]

theorem batchTuples_output (inputs : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit)
    (v' : Shares C Bit) :
    (batchTuples K mode jobs inputs zs v')[depth jobs]? = some ⟨outputShares K jobs
      (layerPrefix K mode jobs inputs zs (depth jobs)).1, one K, v',
          (outputsOf jobs).length, .peer⟩ := by
  rw [batchTuples, List.getElem?_append_right (by simp [layerPrefix_tuples])]
  simp [layerPrefix_tuples]

/-- Two traces agree on term `T`. -/
def AgreeAt (T : C.Term) (p q : List (C.Term → List Bit) × List (Tuple C)) : Prop :=
  p.1.length = q.1.length ∧ (∀ k, (p.1.getD k fun _ => []) T = (q.1.getD k fun _ => []) T) ∧
    p.2.length = q.2.length ∧ ∀ m : ℕ, (p.2[m]?).map (fun τ : Tuple C => (τ.x T, τ.y T, τ.z T)) =
      (q.2[m]?).map fun τ : Tuple C => (τ.x T, τ.y T, τ.z T)

theorem agreeAt_layerStep (T : C.Term) (zs zs' : ℕ → Shares C Bit) (p q : List
    (C.Term → List Bit) × List (Tuple C))
    (l : ℕ) (h : AgreeAt T p q) (hz : zs l T = zs' l T) :
    AgreeAt T (layerStep K mode jobs zs p l) (layerStep K mode jobs zs' q l) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [layerStep, length_appendLayer, h1], fun k => ?_, by simp [layerStep, h3], fun m
      => ?_⟩
  · simp only [layerStep, getD_appendLayer, h1]
    split_ifs
    · simp only [newWires, hz, h2 k]
    · rfl
  · simp only [layerStep, List.getElem?_append, h3]
    split_ifs
    · exact h4 m
    · simp only [List.getElem?_singleton]
      split_ifs
      · simp [layerX_congr K jobs l p.1 q.1 T h2, layerY_congr K jobs l p.1 q.1 T h2, hz]
      · rfl

theorem agreeAt_layerPrefix (T : C.Term) (I I' : List (C.Term → List Bit))
    (zs zs' : ℕ → Shares C Bit)
    (hI : I.length = I'.length) (hIT : ∀ k, (I.getD k fun _ => []) T = (I'.getD k fun _ => []) T)
    (hz : ∀ l, zs l T = zs' l T) (d : ℕ) :
    AgreeAt T (layerPrefix K mode jobs I zs d) (layerPrefix K mode jobs I' zs' d) := by
  induction d with
  | zero => exact ⟨hI, hIT, rfl, fun _ => rfl⟩
  | succ d ih =>
      rw [layerPrefix_succ, layerPrefix_succ]; exact agreeAt_layerStep K mode jobs T zs zs' _ _ d
          ih (hz d)

theorem batchTuples_agreeAt (T : C.Term) (I I' : List (C.Term → List Bit))
    (zs zs' : ℕ → Shares C Bit)
    (v v'' : Shares C Bit) (h : AgreeAt T (layerPrefix K mode jobs I zs (depth jobs))
        (layerPrefix K mode jobs I' zs' (depth jobs)))
    (hv : v T = v'' T) (m : ℕ) :
    ((batchTuples K mode jobs I zs v)[m]?).map (fun τ : Tuple C => (τ.x T, τ.y T, τ.z T)) =
      ((batchTuples K mode jobs I' zs' v'')[m]?).map fun τ : Tuple C => (τ.x T, τ.y T, τ.z T) := by
  obtain ⟨-, h2, h3, h4⟩ := h
  simp only [batchTuples, List.getElem?_append, h3]
  split_ifs
  · exact h4 m
  · simp only [List.getElem?_singleton]
    split_ifs
    · simp [outputShares_congr K jobs _ _ T h2, hv]
    · rfl

theorem batchTuples_shape (I : List (C.Term → List Bit)) (zs : ℕ → Shares C Bit)
    (v : Shares C Bit) :
    (batchTuples K mode jobs I zs v).map (fun τ : Tuple C => (τ.count, τ.mode)) =
      (List.range (depth jobs)).map (fun l => ((gatesAt jobs l).length, mode)) ++ [((outputsOf
          jobs).length, .peer)] := by
  simp [batchTuples, layerPrefix_tuples]

end Trace

/-! ## The tuples that `reconstruct` reads are one glued trace -/

section Glued

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)
    (jobs : List Circuit)

/-- The glued products, each term from its holder `refHolder D T`. -/
def gluedProducts (D : C.Coalition) (zs : C.Party → ℕ → Shares C Bit) : ℕ → Shares C Bit :=
  fun l T => zs (refHolder D T) l T

/-- The glued sharing after `Rerand`, each term from its holder `refHolder D T`. -/
def gluedShares (D : C.Coalition) (v' : C.Party → Shares C Bit) : Shares C Bit :=
  fun T => v' (refHolder D T) T

/-- `reconstruct` on the honest views of the tuples of the honest traces reads the glued trace.
The glued inputs `I` agree with the inputs of the holder of each term. -/
theorem tupleAt_glued (D : C.Coalition) (inputs : C.Party → List (C.Term → List Bit))
    (zs : C.Party → ℕ → Shares C Bit) (v' : C.Party → Shares C Bit) (x : C.Party → List (Tuple C))
    (hx : ∀ j, j ∉ D.1 → x j = batchTuples K mode jobs (inputs j) (zs j) (v' j)) (I : List
        (C.Term → List Bit))
    (hI : ∀ T, I.length = (inputs (refHolder D T)).length ∧
      ∀ k, (I.getD k fun _ => []) T = ((inputs (refHolder D T)).getD k fun _ => []) T)
    (m : ℕ) (τ : Tuple C) (hτ : (batchTuples K mode jobs I (gluedProducts D zs)
        (gluedShares D v'))[m]? = some τ) :
    (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).x = τ.x ∧
      (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).y = τ.y ∧
      (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).z = τ.z ∧
      (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).count = τ.count := by
  have hm : m < depth jobs + 1 := by
    rw [← length_batchTuples K mode jobs I (gluedProducts D zs) (gluedShares D v')]
    exact (List.getElem?_eq_some_iff.1 hτ).1
  have hsome : ∀ j, j ∉ D.1 → ∃ σ, (x j)[m]? = some σ := fun j hj =>
    ⟨(x j)[m]'(by rw [hx j hj, length_batchTuples]; exact hm), List.getElem?_eq_getElem _⟩
  have hagree : ∀ T, ((x (refHolder D T))[m]?).map (fun σ : Tuple C => (σ.x T, σ.y T, σ.z T)) =
      some (τ.x T, τ.y T, τ.z T) := by
    intro T
    have h := batchTuples_agreeAt K mode jobs T I (inputs (refHolder D T)) (gluedProducts D zs)
      (zs (refHolder D T)) (gluedShares D v') (v' (refHolder D T))
      (agreeAt_layerPrefix K mode jobs T _ _ (gluedProducts D zs) (zs (refHolder D T)) (hI T).1
          (hI T).2
        (fun l => rfl) _) rfl m
    rw [hx _ (refHolder_spec D T).2, ← h, hτ]
    rfl
  have hrec : ∀ (part : Tuple C → Shares C Bit) (hpart : ∀ T, ((x (refHolder D T))[m]?).map
      (fun σ => part σ T) =
      some (part τ T)),
      reconstruct (fun i => ((if i ∈ D.1 then none else some (x i)).bind
          (·[m]?)).map part) = part τ := by
    intro part hpart
    funext T
    rw [reconstruct_honest D _ (fun j => (((x j)[m]?).map part).getD fun _ _ => 0) (fun j => ?_) T]
    · have := hpart T
      rcases h : (x (refHolder D T))[m]? with _ | σ
      · rw [h] at this; cases this
      · rw [h] at this
        simpa using this
    · by_cases hj : j ∈ D.1
      · simp [hj]
      · obtain ⟨σ, hσ⟩ := hsome j hj
        simp [hj, hσ]
  have hpart : ∀ T, ∃ σ, (x (refHolder D T))[m]? = some σ ∧ σ.x T = τ.x T ∧ σ.y T = τ.y T ∧ σ.z T =
      τ.z T := by
    intro T
    have := hagree T
    rcases h : (x (refHolder D T))[m]? with _ | σ
    · simp [h] at this
    · simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨σ, rfl, this⟩
  refine ⟨hrec _ fun T => ?_, hrec _ fun T => ?_, hrec _ fun T => ?_, ?_⟩
  · obtain ⟨σ, hσ, h⟩ := hpart T; simp [hσ, h.1]
  · obtain ⟨σ, hσ, h⟩ := hpart T; simp [hσ, h.2.1]
  · obtain ⟨σ, hσ, h⟩ := hpart T; simp [hσ, h.2.2]
  · obtain ⟨j, hj, hfirst⟩ := firstInput_honest D x
    unfold tupleAt
    simp only [hfirst]
    have h1 := congrArg (·[m]?) (batchTuples_shape K mode jobs (inputs j) (zs j) (v' j))
    have h2 := congrArg (·[m]?) (batchTuples_shape K mode jobs I (gluedProducts D zs)
        (gluedShares D v'))
    simp only [List.getElem?_map, hτ, ← hx j hj] at h1 h2
    rw [← h2] at h1
    rcases hxj : (x j)[m]? with _ | σ
    · rw [hxj] at h1; cases h1
    · rw [hxj] at h1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      simp [h1.1]

/-- The agreement of the copies of `F_multVerify` gives the agreement of the honest copies of the
sharing after `Rerand`, which is `z` of the last tuple. -/
theorem shares_agree_of_multVerifyAgree (D : C.Coalition) (inputs : C.Party → List
    (C.Term → List Bit))
    (zs : C.Party → ℕ → Shares C Bit) (v' : C.Party → Shares C Bit) (x : C.Party → List (Tuple C))
    (hx : ∀ j, j ∉ D.1 → x j = batchTuples K mode jobs (inputs j) (zs j) (v' j))
    (hagree : MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i))) :
    ∀ T j j', j ∉ D.1 → j' ∉ D.1 → j ∈ C.holders T → j' ∈ C.holders T →
      ∀ g < (outputsOf jobs).length, v' j T g = v' j' T g := by
  intro T j j' hj hj' hjT hj'T g hg
  obtain ⟨j₀, hj₀, hfirst⟩ := firstInput_honest D x
  have hlast : ∀ k, k ∉ D.1 → (x k)[depth jobs]? = some ⟨outputShares K jobs
      (layerPrefix K mode jobs (inputs k) (zs k) (depth jobs)).1, one K, v' k,
          (outputsOf jobs).length, .peer⟩ :=
    fun k hk => by rw [hx k hk, batchTuples_output]
  have hcount : (((List.range (firstInput (fun i => if i ∈ D.1 then none else some
      (x i))).length).map
      (tupleAt (fun i => if i ∈ D.1 then none else some (x i)))).getD (depth jobs)
        ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, .peer⟩).count = (outputsOf jobs).length := by
    rw [hfirst, hx j₀ hj₀, length_batchTuples, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, tupleAt, hfirst, hlast j₀ hj₀]
  have h := hagree (depth jobs) (by rw [hfirst, hx j₀ hj₀, length_batchTuples]; omega) T j hjT j'
      hj'T hj hj' g
    (by rw [hcount]; exact hg)
  simp only [hj, hj', ↓reduceIte, Option.bind_some, hlast j hj, hlast j' hj', Option.map_some,
      Option.some.injEq,
    Prod.mk.injEq] at h
  exact h.2.2

end Glued

/-! ## The values of one trace with product tuples -/

section Values

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (mode : ReshareMode)
    (jobs : List Circuit)

/-- `appendLayer` reads the products only at the gates of the layer. -/
theorem appendLayer_congr (l : ℕ) (w : List (C.Term → List Bit)) (z z' : Shares C Bit)
    (h : ∀ T g, g < (gatesAt jobs l).length → z T g = z' T g) :
    appendLayer jobs l w z = appendLayer jobs l w z' := by
  unfold appendLayer
  refine List.map_congr_left fun p _ => funext fun T => ?_
  obtain ⟨w', k⟩ := p
  dsimp only
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hq, -⟩ := List.mem_filter.1 hq
  have hlt := List.snd_lt_of_mem_zipIdx hq
  obtain ⟨a, g⟩ := q
  exact h T g (by simpa using hlt)

variable (x : C.Party → List (C.Term → List Bit))

/-- With product tuples, the wires of a trace from the common inputs keep the invariant `LayerInv`
of the honest run. -/
theorem layerInv_layerPrefix (hx : MainInputs jobs noCoalition x) (Z : ℕ → Shares C Bit)
    (hprod : ∀ l < depth jobs, ∀ g < (gatesAt jobs l).length, shareValue (Z l) g =
      shareValue (layerX K jobs l (layerPrefix K mode jobs
        ((List.range jobs.length).map fun k => reconstruct fun i => (x i)[k]?) Z l).1) g *
      shareValue (layerY K jobs l (layerPrefix K mode jobs
        ((List.range jobs.length).map fun k => reconstruct fun i => (x i)[k]?) Z l).1) g) :
    ∀ d ≤ depth jobs, ∃ p Ts, LayerInv jobs x d p (layerPrefix K mode jobs
      ((List.range jobs.length).map fun k => reconstruct fun i => (x i)[k]?) Z d).1 Ts := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨_, _, layerInv_zero jobs x hx⟩
  | succ d ih =>
    intro hd
    obtain ⟨p, Ts, hinv⟩ := ih (by omega)
    set W := (layerPrefix K mode jobs ((List.range jobs.length).map fun k => reconstruct fun i =>
        (x i)[k]?) Z d).1
    set n := (gatesAt jobs d).length
    have hX : ∀ i T, i ∈ C.holders T → ∀ g, layerX K jobs d (p i).1 T g = layerX K jobs d W T g :=
      fun i T h g => by rw [layerX_congr K jobs d _ _ T (hinv.agree i T h)]
    have hY : ∀ i T, i ∈ C.holders T → ∀ g, layerY K jobs d (p i).1 T g = layerY K jobs d W T g :=
      fun i T h g => by rw [layerY_congr K jobs d _ _ T (hinv.agree i T h)]
    have hz : ∀ g, ∑ T, (fun T g => if g < n then Z d T g else 0) T g =
        ∑ i, mulRep K (localContext i) (layerX K jobs d (p i).1) (layerY K jobs d (p i).1) g := by
      intro g
      rw [mulRep_views_sum K _ _ (layerX K jobs d W) (layerY K jobs d W) g (fun i T h => hX i T h g)
        (fun i T h => hY i T h g)]
      by_cases hg : g < n
      · simp only [hg, ite_true]
        exact hprod d (by omega) g hg
      · have h0 : ∀ T, layerX K jobs d W T g = 0 := fun T => by
          simp [layerX, List.getElem?_eq_none (show (gatesAt jobs d).length ≤ g by omega)]
        simp [hg, shareValue, h0]
    have := layerInv_step K jobs x mode d p W Ts hinv _ hz
    rw [layerPrefix_succ, layerStep]
    dsimp only
    rw [appendLayer_congr jobs d W (Z d) _ fun T g hg => (show Z d T g = if g < n then
      (fun T g => if g < n then Z d T g else 0) T g else 0 by simp [n, hg])]
    exact ⟨_, _, this⟩

end Values

/-! ## The opening -/

section Opening

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (prims : Primitives hs C)

/-- The copy hashes that operator `j` sends in `OpenRep` of `v` with `H` fixed to `h`. -/
def copyHashes (h : (t : ι) → hs.Range t) (v : Shares C Bit) (count : ℕ) : List Seed :=
  C.terms.map fun T => seedOf prims h (.copy (vector count (v T)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem copyHashes_idxOf (h : (t : ι) → hs.Range t) (v : Shares C Bit) (count : ℕ) (T : C.Term) :
    (copyHashes prims h v count)[C.terms.idxOf T]? = some (seedOf prims h (.copy (vector count
        (v T)))) := by
  rw [copyHashes, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem
      (mem_terms T))]
  simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest messages arrive as sent, and no received copy has the hash of a different honest copy
of the same term. -/
theorem repCopy_sound (D : C.Coalition) (h : (t : ι) → hs.Range t) (w : Shares C Bit)
    (vr : C.Party → Shares C Bit) (count : ℕ)
    (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < count → vr j T g = w T g)
    (i : C.Party) (hiD : i ∉ D.1) (inbox : Mail C E)
    (hinbox : ∀ j, j ∉ D.1 → j ≠ i → inbox j = repOutbox K j (vr j) count (copyHashes prims h
        (vr j) count) i)
    (hcheck : repCheck K i inbox (copyHashes prims h (repCopy K i (vr i) count inbox) count))
    (hcopy : ∀ T j, j ∉ D.1 → j ∈ C.holders T →
      seedOf prims h (.copy (vector count (vr j T))) = seedOf prims h (.copy (vector count
          (repCopy K i
          (vr i) count inbox T))) →
      vector count (vr j T) = vector count (repCopy K i (vr i) count inbox T))
    (T : C.Term) (g : ℕ) (hg : g < count) :
    repCopy K i (vr i) count inbox T g = w T g := by
  by_cases hiT : i ∈ C.holders T
  · simpa only [repCopy, hiT, ↓reduceIte] using hvr i T g hiD hiT hg
  by_cases hown : K.owner T ∉ D.1
  · have hne : i ≠ K.owner T := fun e => hiT (e ▸ K.owner_held T)
    simp only [repCopy, hiT, hinbox _ hown (Ne.symm hne), repOutbox, hne, ↓reduceIte,
      Msg.part, List.getElem?_cons_zero, Msg.bitAt]
    rw [getD_flatMap_vector _ _ _ T (List.mem_filter.2 ⟨mem_terms T, by simp [hiT]⟩)
      (terms_nodup.filter _) g hg]
    exact hvr _ T g hown (K.owner_held T) hg
  · obtain ⟨j, hjT, hjD⟩ := exists_honest_holder D T
    have hne : j ≠ K.owner T := fun e => hown (e ▸ hjD)
    have hc := hcheck T hiT j hjT hne
    dsimp only at hc
    rw [hinbox j hjD (fun e => hiT (e ▸ hjT)), main_open_hash_sent K i j (vr j) count _
        (by simp [copyHashes]) T hiT hjT hne,
      lookup_zip_idxOf C.terms _ (by simp [copyHashes]) T (mem_terms T), copyHashes_idxOf,
      copyHashes_idxOf] at hc
    have heq := hcopy T j hjD hjT (Option.some.inj hc)
    have heqg := congrArg (fun l : List Bit => l.getD g 0) heq
    have hvec : ∀ f : ℕ → Bit, (vector count f).getD g 0 = f g := by
      intro f
      simp [vector, List.getD_eq_getElem?_getD, List.getElem?_range hg]
    rw [hvec, hvec] at heqg
    exact heqg.symm.trans (hvr j T g hjD hjT hg)

end Opening

/-! ## The opened outputs of a batch -/

section Output

variable {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) (K : Constants C E)
    (mode : ReshareMode)
  (circuits : Circuits)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem batchInputs_congr (h : (t : ι) → hs.Range t) (seed seeds : C.Term → Seed) (jobs : List Job)
    (j : C.Party) (hseed : ∀ T, j ∈ C.holders T → seed T = seeds T) :
    batchInputs prims h seed jobs j = batchInputs prims h seeds jobs j := by
  unfold batchInputs
  refine List.map_congr_left fun job _ => funext fun T => ?_
  split_ifs with hj
  · simp only [inputBits]
    rw [hseed T hj]
  · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Take right tuples `x` of the honest operators, agreeing parameters and seeds, honest copies of
`v'` that agree, the honest messages of `OpenRep` as sent, and no copy collision.
Then the opened outputs of the honest operator `i` that passes the hash check are the circuit
values on the PRF values of `seeds`. -/
theorem opened_right (parameter : PublicParam) (jobs : List Job) (D : C.Coalition) (i : C.Party)
    (hiD : i ∉ D.1) (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed)
        (keys : C.Party → Tsig.Keys C)
    (zs : C.Party → ℕ → Shares C Bit) (v' : C.Party → Shares C Bit) (x : C.Party → List (Tuple C))
    (inbox : Mail C E)
    (hshape : ∀ j, j ∉ D.1 → x j = batchTuples K mode (jobs.map (circuits
        (keys j).publicParam ·.kind))
      (batchInputs prims h (keys j).seed jobs j) (zs j) (v' j))
    (hparameter : ∀ j, j ∉ D.1 → (keys j).publicParam = parameter)
    (hseed : ∀ j T, j ∉ D.1 → j ∈ C.holders T → (keys j).seed T = seeds T)
    (hright : RightTuples D x)
    (hagree : ∀ T j j', j ∉ D.1 → j' ∉ D.1 → j ∈ C.holders T → j' ∈ C.holders T →
      ∀ g < (outputsOf (jobs.map (circuits parameter ·.kind))).length, v' j T g = v' j' T g)
    (hinbox : ∀ j, j ∉ D.1 → j ≠ i → inbox j = repOutbox K j (v' j) (outputsOf (jobs.map
        (circuits parameter ·.kind))).length
      (copyHashes prims h (v' j) (outputsOf (jobs.map (circuits parameter ·.kind))).length) i)
    (hcheck : repCheck K i inbox (copyHashes prims h (repCopy K i (v' i) (outputsOf (jobs.map
        (circuits parameter ·.kind))).length
      inbox) (outputsOf (jobs.map (circuits parameter ·.kind))).length))
    (hcopy : ∀ T j, j ∉ D.1 → j ∈ C.holders T →
      seedOf prims h (.copy (vector (outputsOf (jobs.map (circuits parameter ·.kind))).length
          (v' j T))) =
        seedOf prims h (.copy (vector (outputsOf (jobs.map (circuits parameter ·.kind))).length
          (repCopy K i (v' i) (outputsOf (jobs.map (circuits parameter ·.kind))).length inbox T))) →
      vector (outputsOf (jobs.map (circuits parameter ·.kind))).length (v' j T) =
        vector (outputsOf (jobs.map (circuits parameter ·.kind))).length
          (repCopy K i (v' i) (outputsOf (jobs.map (circuits parameter ·.kind))).length inbox T)) :
    ThresholdLeanXmssSecurity.assemble (jobs.map (circuits parameter ·.kind))
        (fun g => ∑ T, repCopy K i (v' i) (outputsOf (jobs.map
            (circuits parameter ·.kind))).length inbox T g) =
      jobs.map fun job => ThresholdLeanXmssSecurity.D prims h
          (roEvalJob prims circuits parameter seeds job) := by
  set circs := jobs.map (circuits parameter ·.kind) with hcircs
  set n := (outputsOf circs).length with hn
  set x0 := batchInputs prims h seeds jobs with hx0
  set W0 := (List.range circs.length).map fun k => reconstruct fun j => (x0 j)[k]? with hW0def
  set Z := gluedProducts D zs
  set V := gluedShares D v'
  have hshape' : ∀ j, j ∉ D.1 → x j = batchTuples K mode circs (x0 j) (zs j)
      (v' j) := fun j hj => by
    rw [hshape j hj, hparameter j hj, batchInputs_congr prims h _ seeds jobs j (hseed j · hj)]
  have hlen0 : ∀ j, (x0 j).length = jobs.length := fun j => by simp [hx0, batchInputs]
  have hW0 : ∀ k (hk : k < jobs.length) T, (W0.getD k fun _ => []) T = inputBits prims h seeds
      jobs[k]
      T := by
    intro k hk T
    rw [hW0def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (by simpa [circs] using hk)]
    simp only [Option.map_some, Option.getD_some]
    refine reconstruct_of_agree _ T _ fun j hj =>
      ⟨fun T => if j ∈ C.holders T then inputBits prims h seeds jobs[k] T else [], ?_, by simp [hj]⟩
    simp [hx0, batchInputs, List.getElem?_eq_getElem hk]
  have hI : ∀ T, W0.length = (x0 (refHolder D T)).length ∧
      ∀ k, (W0.getD k fun _ => []) T = ((x0 (refHolder D T)).getD k fun _ => []) T := by
    intro T
    refine ⟨by simp [hW0def, circs, hlen0], fun k => ?_⟩
    rcases Nat.lt_or_ge k jobs.length with hk | hk
    · rw [hW0 k hk T, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by rw [hlen0]; exact hk)]
      simp [hx0, batchInputs, (refHolder_spec D T).1]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none
        (by simp [W0, circs]; omega),
        List.getElem?_eq_none (by rw [hlen0]; exact hk)]
  -- The glued tuples are products.
  have hprod : ∀ (m : ℕ) (τ : Tuple C), (batchTuples K mode circs W0 Z V)[m]? = some τ → ∀ g <
      τ.count,
      shareValue τ.z g = shareValue τ.x g * shareValue τ.y g := by
    intro m τ hτ g hg
    obtain ⟨hxe, hye, hze, hce⟩ := tupleAt_glued K mode circs D x0 zs v' x hshape' W0 hI m τ hτ
    by_contra hne
    refine hright ⟨m, ?_, g, by rw [hce]; exact hg, ?_⟩
    · obtain ⟨j, hj, hfirst⟩ := firstInput_honest D x
      rw [hfirst, hshape' j hj, length_batchTuples]
      have := (List.getElem?_eq_some_iff.1 hτ).1
      rwa [length_batchTuples] at this
    · rw [hxe, hye, hze]
      exact sub_ne_zero.2 hne
  obtain ⟨p, Ts, hinv⟩ := layerInv_layerPrefix K mode circs x0
      (batchInputs_main prims h seeds circuits parameter jobs) Z
    (fun l hl g hg => hprod l _ (batchTuples_layer K mode circs W0 Z V l hl) g hg)
        (depth circs) le_rfl
  rw [← mainOutputs_batch prims h seeds circuits parameter jobs]
  refine assemble_eq K circs x0 p _ Ts hinv _ fun g hg => ?_
  have hopen : ∀ T, repCopy K i (v' i) n inbox T g = V T g := fun T =>
    repCopy_sound K prims D h V v' n (fun j T g hj hjT hg => hagree T j (refHolder D T) hj
        (refHolder_spec D T).2 hjT
      (refHolder_spec D T).1 g hg) i hiD inbox hinbox hcheck hcopy T g hg
  have hout := hprod (depth circs) _ (batchTuples_output K mode circs W0 Z V) g hg
  simp only [shareValue_one, mul_one] at hout
  simp only [hopen]
  exact hout

end Output

/-! ## The outcomes of a program with `H` fixed -/

section Holds

variable {E : Type} (h : (t : ι) → hs.Range t)

/-- Each outcome `some a` of `x` with `H` fixed to `h` has `P a`.
The rounds, `PRG` and the sampling stay free. -/
def Holds {α : Type} (P : α → Prop) (x : PartyM (RoSpec hs C) C E RealSpec α) : Prop :=
  ∀ z ∈ support (simulateQ (fixHash h) x.run), ∀ a, z = some a → P a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem holds_pure {α : Type} (P : α → Prop) (a : α) (ha : P a) : Holds h P (pure a : PartyM
    (RoSpec hs C) C E RealSpec α) := by
  intro z hz b hb
  simp at hz
  subst hz
  cases hb
  exact ha

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem holds_bind {α β : Type} (Q : α → Prop) (P : β → Prop) (x : PartyM
    (RoSpec hs C) C E RealSpec α)
    (f : α → PartyM (RoSpec hs C) C E RealSpec β) (hx : Holds h Q x) (hf : ∀ a, Q a → Holds h P
        (f a)) :
    Holds h P (x >>= f) := by
  intro z hz b hb
  subst hb
  rw [OptionT.run_bind, Option.elimM, simulateQ_bind, mem_support_bind_iff] at hz
  obtain ⟨o, ho, hz⟩ := hz
  rcases o with _ | a
  · simp at hz
  · exact hf a (hx _ ho a rfl) _ hz b rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem holds_require (c : Prop) : Holds h (fun _ => c) (require c : PartyM
    (RoSpec hs C) C E RealSpec Unit) := by
  intro z hz a ha
  unfold require at hz
  split_ifs at hz with hc
  · exact hc
  · simp [OptionT.run_failure] at hz
    subst hz
    cases ha

end Holds

section Pins

variable {E : Type} [Field E] [Algebra Bit E] (h : (t : ι) → hs.Range t) (prims : Primitives hs C)

/-- A step of `H` calls has the value with `H` fixed to `h`. -/
def Pins {β : Type} (oa : OracleComp (RoSpec hs C) β) : Prop :=
  Holds (E := E) h (· = ThresholdLeanXmssSecurity.D prims h oa) (oracleStep oa)

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pins_pure {β : Type} (b : β) : Pins (E := E) h prims (pure b : OracleComp
    (RoSpec hs C) β) := by
  unfold Pins
  rw [oracleStep_pure]
  exact holds_pure h _ b rfl

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pins_bind {β γ : Type} (oa : OracleComp (RoSpec hs C) β) (f : β → OracleComp
    (RoSpec hs C) γ)
    (ha : Pins (E := E) h prims oa) (hf : ∀ b, Pins (E := E) h prims (f b)) : Pins (E := E) h prims
        (oa >>= f) := by
  unfold Pins at *
  rw [oracleStep_bind]
  refine holds_bind h _ _ _ _ ha fun b hb => ?_
  subst hb
  rw [D_bind]
  exact hf _

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixHash_oracleStep_hashQuery (q : ι) :
    simulateQ (fixHash (E := E) (G := RealSpec) h) (oracleStep (query (spec := RoSpec hs C)
        (.inl q) :
        OracleComp (RoSpec hs C) _) : PartyM (RoSpec hs C) C E RealSpec (hs.Range q)).run =
      pure (some (h q)) := by
  rw [show (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) =
      (query (spec := RoSpec hs C) (.inl q) >>= pure : OracleComp (RoSpec hs C) _) by
    simp]
  simp only [oracleStep, localStep]
  simp [OptionT.run_lift]
  rfl

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pins_hashQuery (q : ι) :
    Pins (E := E) h prims (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) := by
  intro z hz a ha
  subst ha
  rw [D_hashQuery, fixHash_oracleStep_hashQuery] at *
  simp at hz
  exact hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pins_mapM {E : Type} [Field E] [Algebra Bit E]
    (h : (t : ι) → hs.Range t) (prims : Primitives hs C)
    {α β : Type} (f : α → OracleComp (RoSpec hs C) β) (hf : ∀ a, Pins (E := E) h prims (f a)) :
    ∀ l : List α, Pins (E := E) h prims (l.mapM f)
  | [] => pins_pure h prims _
  | a :: l => by
    rw [List.mapM_cons]
    exact pins_bind h prims _ _ (hf a) fun _ => pins_bind h prims _ _
        (pins_mapM h prims f hf l) fun _ => pins_pure h prims _

end Pins

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace OpenedAgreement

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (prims : Primitives hs C)

/-- The premise on the copy hashes of `OpenRep` at operator `i` with `H` fixed to `h`.
No received copy has the hash of a different honest copy of the same term. -/
def CopySound (D : C.Coalition) (h : (t : ι) → hs.Range t) (vr : C.Party → Shares C Bit) (count : ℕ)
    (i : C.Party) (inbox : Mail C E) : Prop :=
  ∀ T j, j ∉ D.1 → j ∈ C.holders T →
    seedOf prims h (.copy (vector count (vr j T))) = seedOf prims h (.copy (vector count
        (repCopy K i
        (vr i) count inbox T))) →
    vector count (vr j T) = vector count (repCopy K i (vr i) count inbox T)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The opened sum of an honest operator `i` that passes the hash check of `OpenRep` is the sum of
the agreed sharing `w`. -/
theorem openedSum_eq (D : C.Coalition) (h : (t : ι) → hs.Range t) (w : Shares C Bit)
    (vr : C.Party → Shares C Bit) (count : ℕ)
    (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < count → vr j T g = w T g)
    (i : C.Party) (hiD : i ∉ D.1) (inbox : Mail C E)
    (hinbox : ∀ j, j ∉ D.1 → j ≠ i → inbox j = repOutbox K j (vr j) count (copyHashes prims h
        (vr j) count) i)
    (hcheck : repCheck K i inbox (copyHashes prims h (repCopy K i (vr i) count inbox) count))
    (hcopy : CopySound K prims D h vr count i inbox) (g : ℕ) (hg : g < count) :
    ∑ T, repCopy K i (vr i) count inbox T g = ∑ T, w T g :=
  Finset.sum_congr rfl fun T _ => repCopy_sound K prims D h w vr count hvr i hiD inbox hinbox hcheck
      hcopy T g hg

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The equal opened sums.
Two honest operators `i` and `i'` that pass the hash check of `OpenRep` of one batch, with the
honest messages as sent and no copy collision, open sums that are both the sum of the agreed
sharing `w` at each `g < count`. -/
theorem openedSums_agree (D : C.Coalition) (h : (t : ι) → hs.Range t) (w : Shares C Bit)
    (vr : C.Party → Shares C Bit) (count : ℕ)
    (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < count → vr j T g = w T g)
    (i i' : C.Party) (hiD : i ∉ D.1) (hiD' : i' ∉ D.1) (inbox inbox' : Mail C E)
    (hinbox : ∀ j, j ∉ D.1 → j ≠ i → inbox j = repOutbox K j (vr j) count (copyHashes prims h
        (vr j) count) i)
    (hinbox' : ∀ j, j ∉ D.1 → j ≠ i' → inbox' j = repOutbox K j (vr j) count (copyHashes prims h
        (vr j) count) i')
    (hcheck : repCheck K i inbox (copyHashes prims h (repCopy K i (vr i) count inbox) count))
    (hcheck' : repCheck K i' inbox' (copyHashes prims h (repCopy K i' (vr i') count inbox') count))
    (hcopy : CopySound K prims D h vr count i inbox) (hcopy' : CopySound K prims D h vr count i'
        inbox')
    (g : ℕ) (hg : g < count) :
    ∑ T, repCopy K i (vr i) count inbox T g = ∑ T, w T g ∧
      ∑ T, repCopy K i' (vr i') count inbox' T g = ∑ T, w T g :=
  ⟨openedSum_eq K prims D h w vr count hvr i hiD inbox hinbox hcheck hcopy g hg,
    openedSum_eq K prims D h w vr count hvr i' hiD' inbox' hinbox' hcheck' hcopy' g hg⟩

end OpenedAgreement

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
