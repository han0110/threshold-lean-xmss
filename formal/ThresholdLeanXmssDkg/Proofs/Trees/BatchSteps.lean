module

public import ThresholdLeanXmssDkg.Proofs.Trees.Layers
public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# The batches of a tree ceremony as steps

The input sharings of a batch from the PRF calls, the values of the jobs in the clear, and the
honest real batches of a ceremony.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Bits

theorem getD_bitsOfDigest (d : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest d).getD b 0 = if (if b < 64 then d.lo.toBitVec.getLsbD b else
      d.hi.toBitVec.getLsbD (b - 64)) then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, bitsOfDigest, List.getElem?_ofFn]
  simp only [hb, Option.getD]
  rfl

theorem bit_xor (a b : Bool) : ((if (a ^^ b) then 1 else 0 : Bit)) = (if a then 1 else 0) +
    (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem getD_bitsOfDigest_xor (d e : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest (Tsig.xor d e)).getD b 0 =
      (bitsOfDigest d).getD b 0 + (bitsOfDigest e).getD b 0 := by
  rw [getD_bitsOfDigest _ _ hb, getD_bitsOfDigest _ _ hb, getD_bitsOfDigest _ _ hb]
  by_cases h64 : b < 64 <;>
    simp only [h64, ite_true, ite_false, Tsig.xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      bit_xor]

theorem getD_bitsOfDigest_foldl (ds : List Digest) (acc : Digest) (b : ℕ) (hb : b < 128) :
    (bitsOfDigest (ds.foldl Tsig.xor acc)).getD b 0 =
      (bitsOfDigest acc).getD b 0 + (ds.map fun d => (bitsOfDigest d).getD b 0).sum := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih, getD_bitsOfDigest_xor _ _ _ hb, List.map_cons, List.sum_cons,
        add_assoc]

theorem bitsOfDigest_zero_getD (b : ℕ) : (bitsOfDigest (⟨0, 0⟩ : Digest)).getD b 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, bitsOfDigest, List.getElem?_ofFn]
  by_cases hb : b < 128
  · simp [hb]
  · simp [hb]

/-- An entry of a concatenation of blocks of one length. -/
theorem getD_flatMap_block {β : Type} (f : β → List Bit) (w : ℕ) (hf : ∀ x, (f x).length = w) :
    ∀ (L : List β) (m b : ℕ) (hm : m < L.length), b < w → (L.flatMap f).getD (w * m + b) 0 =
        (f L[m]).getD b 0
  | [], m, _, hm, _ => absurd hm (by simp)
  | x :: L, m, b, hm, hb => by
    rw [List.flatMap_cons]
    rcases m with _ | m
    · rw [getD_append_of_lt _ _ _ _ (by rw [hf]; omega)]; simp
    · rw [getD_append_of_le _ _ _ _ (by rw [hf]; nlinarith), hf,
        show w * (m + 1) + b - w = w * m + b by rw [Nat.mul_succ]; omega]
      exact getD_flatMap_block f w hf L m b (by simpa using hm) hb

theorem length_flatMap_block {β : Type} (f : β → List Bit) (w : ℕ) (hf : ∀ x, (f x).length = w)
    (L : List β) :
    (L.flatMap f).length = w * L.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp [hf, ih]; ring

end Bits

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Inputs

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] {κ : Type} {G : OracleSpec κ}
        (prims : Primitives hs C)

/-- `H16(seed ‖ x)` as one decoded query of `H`. -/
def roPrf (seed : Seed) (x : Tsig.Point) : OracleComp (RoSpec hs C) Digest :=
  prims.prfDecode seed x <$>
    (query (spec := RoSpec hs C) (.inl (prims.prfCell seed x)) : OracleComp (RoSpec hs C) _)

/-- The lanes hash `H` as one decoded query of `H`. -/
def roLanes (input : Array UInt64) : OracleComp (RoSpec hs C) Hash.Keccak.Lanes4 :=
  prims.lanesDecode input <$>
    (query (spec := RoSpec hs C) (.inl (prims.lanesCell input)) : OracleComp (RoSpec hs C) _)

/-- The mask `H16(K_ij ‖ x ‖ m ‖ J)` as one decoded query of `H`. -/
def roMask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    OracleComp (RoSpec hs C) Digest :=
  prims.maskDecode key x message J <$>
    (query (spec := RoSpec hs C) (.inl (prims.maskCell key x message J)) :
      OracleComp (RoSpec hs C) _)

/-- The signing hash calls of the operators as single queries of `H`. -/
def roTsig : Tsig.Hash C (OracleComp (RoSpec hs C)) where
  lanes := roLanes prims
  prf := roPrf prims
  mask := roMask prims

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftStreams_prf (seed : Seed) (x : Tsig.Point) :
    prims.hash.prf seed x = liftComp (roPrf prims seed x) (LocalSpec hs C) := by
  change liftStreams (prims.real.prf seed x) = _
  rw [prims.prf_eq seed x]
  simp [liftStreams, roPrf]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftStreams_lanes (input : Array UInt64) :
    prims.hash.lanes input = liftComp (roLanes prims input) (LocalSpec hs C) := by
  change liftStreams (prims.real.lanes input) = _
  rw [prims.lanes_eq input]
  simp [liftStreams, roLanes]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftStreams_mask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    prims.hash.mask key x message J =
      liftComp (roMask prims key x message J) (LocalSpec hs C) := by
  change liftStreams (prims.real.mask key x message J) = _
  rw [prims.mask_eq key x message J]
  simp [liftStreams, roMask]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftComp_flatMapM {α β : Type} (f : α → OracleComp (RoSpec hs C) (List β)) :
    ∀ l : List α, liftComp (l.flatMapM f) (LocalSpec hs C) =
      l.flatMapM fun a => liftComp (f a) (LocalSpec hs C)
  | [] => by simp
  | a :: l => by
    rw [List.flatMapM_cons, List.flatMapM_cons, liftComp_bind]
    refine congrArg (_ >>= ·) (funext fun b => ?_)
    rw [liftComp_bind, liftComp_flatMapM f l]
    simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_roPrf (h : (t : ι) → hs.Range t) (seed : Seed) (x : Tsig.Point) :
    D prims h (roPrf prims seed x) = prims.prfDecode seed x (h (prims.prfCell seed x)) := by
  rw [roPrf, D_map, D_hashQuery]

/-- The queries of `inputShares`. -/
def inputQuery (ctx : Context C) (job : Job) : OracleComp (RoSpec hs C) (C.Term → List Bit) := do
  let terms ← C.terms.mapM fun T =>
    if ctx.self ∈ C.holders T then job.points.flatMapM fun x => bitsOfDigest <$> roPrf prims
        (ctx.keys.seed T) x
    else pure []
  pure fun T => terms.getD (C.terms.idxOf T) []

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem inputShares_eq (ctx : Context C) (job : Job) :
    (inputShares prims.hash (E := E) (G := G) ctx job) = oracleStep (inputQuery prims ctx job) := by
  simp only [inputShares, inputQuery, oracleStep_bind, oracleStep_pure]
  congr 1
  rw [oracleStep, liftComp_mapM]
  congr 1
  refine congrArg (List.mapM · C.terms) (funext fun T => ?_)
  split_ifs
  · rw [liftComp_flatMapM]
    refine congrArg (List.flatMapM · job.points) (funext fun x => ?_)
    rw [liftStreams_prf, liftComp_map]
  · simp

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapM_oracleStep {α β : Type} (q : α → OracleComp (RoSpec hs C) β) :
    ∀ l : List α, l.mapM (fun a => (oracleStep (E := E) (G := G) (q a))) = oracleStep (l.mapM q)
  | [] => by simp [oracleStep_pure]
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, oracleStep_bind, mapM_oracleStep q l]
    refine congrArg (_ >>= ·) (funext fun b => ?_)
    rw [oracleStep_bind]
    simp only [oracleStep_pure]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_flatMapM {α β : Type} (h : (t : ι) → hs.Range t) (f : α → OracleComp (RoSpec hs C)
    (List β)) :
    ∀ l : List α, D prims h (l.flatMapM f) = l.flatMap fun a => D prims h (f a)
  | [] => rfl
  | a :: l => by
    rw [List.flatMapM_cons, D_bind, D_bind, D_flatMapM h f l, D_pure, List.flatMap_cons]

/-- The view of term `T` of the input wires of a job, with `H` fixed to `h`. -/
def inputBits (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (job : Job)
    (T : C.Term) : List Bit :=
  job.points.flatMap fun x => bitsOfDigest (prims.prfDecode (seeds T) x (h (prims.prfCell (seeds T) x)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_inputQuery (h : (t : ι) → hs.Range t) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (kT : C.Term → Seed) (kP : C.Pair → Seed) (i : C.Party)
    (job : Job) (T : C.Term) :
    D prims h (inputQuery prims (prssCtx (dealtKeys parameter seeds pairKeys) kT kP i) job) T =
      if i ∈ C.holders T then inputBits prims h seeds job T else [] := by
  unfold inputQuery
  simp only [D_bind, D_pure, D_mapM]
  rw [getD_terms_idxOf]
  by_cases hi : i ∈ C.holders T
  · simp only [prssCtx, hi, ↓reduceIte, D_flatMapM, D_map, D_roPrf, inputBits, dealtKeys]
  · simp [prssCtx, hi, D_pure]

end Inputs

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section InputValues

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The inputs of an honest batch with `H` fixed to `h`. -/
def batchInputs (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (jobs : List Job) :
    C.Party → List (C.Term → List Bit) :=
  fun i => jobs.map fun job T => if i ∈ C.holders T then inputBits prims h seeds job T else []

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem length_inputBits (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (job : Job)
    (T : C.Term) :
    (inputBits prims h seeds job T).length = 128 * job.points.length := by
  unfold inputBits
  exact length_flatMap_block _ _ (fun _ => length_bitsOfDigest _) _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem batchInputs_main (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (circuits : Circuits)
    (parameter : PublicParam) (jobs : List Job) :
    MainInputs (jobs.map (circuits parameter ·.kind)) noCoalition (batchInputs prims h seeds jobs) := by
  refine ⟨jobs.map fun job => 128 * job.points.length, by simp, fun i _ => ⟨by
      simp [batchInputs], ?_⟩, ?_⟩
  · intro k hk T
    simp only [List.length_map] at hk
    simp only [batchInputs, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        Option.getD_some]
    split_ifs with hi
    · rw [length_inputBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
        hk]; rfl
    · rfl
  · intro k T i hi j hj _ _
    simp only [batchInputs, List.getElem?_map]
    rcases jobs[k]? with _ | job
    · rfl
    · simp [hi, hj]

theorem sum_terms_eq {M : Type} [AddCommMonoid M] (f : C.Term → M) :
    (C.terms.map f).sum = ∑ T, f T := by
  unfold Committee.terms
  exact Finset.sum_map_toList _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem inputValue_inputBits (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (job : Job) :
    inputValue (inputBits prims h seeds job) =
      (job.points.map fun x => (C.terms.map fun T => prims.prfDecode (seeds T) x (h (prims.prfCell (seeds T) x))).foldl
          Tsig.xor ⟨0, 0⟩).flatMap
        bitsOfDigest := by
  obtain ⟨T₀, -⟩ := lackedTerm_empty (C := C)
  have hne : C.terms ≠ [] := List.ne_nil_of_mem (mem_terms T₀)
  unfold inputValue
  rw [foldl_max_const _ (128 * job.points.length) (by simpa using hne)
    (fun a ha => by obtain ⟨T, -, rfl⟩ := List.mem_map.1 ha; exact length_inputBits prims h seeds job T)]
  refine List.ext_getElem (by rw [List.length_map, List.length_range,
    length_flatMap_block _ _ (fun _ => length_bitsOfDigest _), List.length_map]) fun g h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h₁
  have hd : 0 < 128 := by decide
  obtain ⟨m, b, hb, rfl⟩ : ∃ m b, b < 128 ∧ g = 128 * m + b :=
    ⟨g / 128, g % 128, Nat.mod_lt _ hd, (Nat.div_add_mod g 128).symm⟩
  have hm : m < job.points.length := by
    by_contra hc; push Not at hc; nlinarith
  rw [List.getElem_eq_getD 0, getD_flatMap_block _ _ (fun _ => length_bitsOfDigest _) _ m b
      (by simpa using hm) hb]
  simp only [List.getElem_map, getD_bitsOfDigest_foldl _ _ _ hb, bitsOfDigest_zero_getD, zero_add,
      List.map_map]
  rw [sum_terms_eq]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold inputBits
  rw [getD_flatMap_block _ _ (fun _ => length_bitsOfDigest _) _ m b hm hb]
  rfl

/-- A job in the clear on all seeds, with the PRF calls as single queries of `H`. -/
def roEvalJob (circuits : Circuits) (parameter : PublicParam) (seeds : C.Term → Seed) (job : Job) :
    OracleComp (RoSpec hs C) (List Bit) := do
  let values ← job.points.mapM (Tsig.F (roTsig prims) seeds)
  pure ((circuits parameter job.kind).eval (values.flatMap bitsOfDigest))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem evalJob_prgHash (circuits : Circuits) (parameter : PublicParam) (seeds : C.Term → Seed)
    (job : Job) :
    evalJob prims.hash circuits parameter seeds job =
      liftComp (roEvalJob prims circuits parameter seeds job) (LocalSpec hs C) := by
  simp only [evalJob, roEvalJob, liftComp_bind, liftComp_pure, liftComp_mapM]
  congr 1
  refine congrArg (List.mapM · job.points) (funext fun x => ?_)
  simp only [Tsig.F, liftComp_bind, liftComp_pure, liftComp_mapM]
  congr 1
  refine congrArg (List.mapM · C.terms) (funext fun T => ?_)
  exact liftStreams_prf prims (seeds T) x

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_evalJob (h : (t : ι) → hs.Range t) (circuits : Circuits) (parameter : PublicParam)
    (seeds : C.Term → Seed) (job : Job) :
    D prims h (roEvalJob prims circuits parameter seeds job) = (circuits parameter job.kind).eval
      ((job.points.map fun x => (C.terms.map fun T => prims.prfDecode (seeds T) x (h (prims.prfCell (seeds T) x))).foldl
          Tsig.xor ⟨0, 0⟩).flatMap
        bitsOfDigest) := by
  simp only [roEvalJob, Tsig.F, roTsig, D_bind, D_pure, D_mapM, D_roPrf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mainOutputs_batch (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (circuits : Circuits)
    (parameter : PublicParam) (jobs : List Job) :
    mainOutputs (jobs.map (circuits parameter ·.kind)) (batchInputs prims h seeds jobs) =
      jobs.map fun job => D prims h (roEvalJob prims circuits parameter seeds job) := by
  unfold mainOutputs
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.length_map] at h₂
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, D_evalJob]
  congr 1
  rw [← inputValue_inputBits]
  congr 1
  funext T
  refine reconstruct_of_agree _ T _ fun i hi => ⟨fun T => if i ∈ C.holders T then inputBits prims h seeds
      jobs[k] T else [],
    ?_, by simp [hi]⟩
  simp only [batchInputs, List.getElem?_map, List.getElem?_eq_getElem h₂, Option.map_some]

end InputValues

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section BatchStep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E)

theorem FrameR.flatMapM {α β : Type} (f : α → OracleComp (RoSpec hs C) (List β))
    (hf : ∀ a, FrameR prims (f a)) :
    ∀ l : List α, FrameR prims (l.flatMapM f)
  | [] => FrameR.pure _
  | a :: l => by
    rw [List.flatMapM_cons]
    exact (hf a).bind fun _ => (FrameR.flatMapM f hf l).bind fun _ => FrameR.pure _

theorem FrameR.inputQuery (ctx : Context C) (job : Job) : FrameR prims (inputQuery prims ctx job) := by
  unfold ThresholdLeanXmssSecurity.inputQuery
  refine (FrameR.mapM _ (fun T => FrameR.ite _ (FrameR.flatMapM prims _ (fun x => ?_) _)
      (FrameR.pure _)) _).bind
    fun _ => FrameR.pure _
  exact (FrameR.hashQuery (by
    rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> exact prims.prfCell_ne_setupCell _ _ _ h)).map _ |>.map _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] [Fintype E]
  [DecidableEq E] in
theorem inputShares_fun {κ : Type} {G : OracleSpec κ} (ctx : Context C) :
    (inputShares prims.hash (E := E) (G := G) ctx) = fun job => oracleStep (inputQuery prims ctx job) :=
  funext fun job => inputShares_eq prims ctx job

/-- One honest real batch of a ceremony, from its inputs on.
Every operator gets the outputs of the jobs in the clear. -/
theorem batch_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (mode : ReshareMode)
    (circuits : Circuits) (parameter : PublicParam) (seeds : C.Term → Seed)
        (pairKeys : C.Pair → Seed)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) (jobs : List Job)
    (lab tg Lk c : ℕ) (Ks : Finset Seed) (hLk : Lk ≤ lab) (hKs : Ks.card ≤ c)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims Ks Lk s) (fuel : ℕ)
    (g : C.Party → List (List Bit) × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ) (ε : ℝ≥0∞)
    (h : ∀ (outs : List (List Bit)) (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed)
        (s' : hs.QueryCache),
      (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h' s'' →
        outs = jobs.map fun job => D prims h' (roEvalJob prims circuits parameter seeds job)) →
      Ks'.card ≤ c + checkKeys (tupleCount (jobs.map (circuits parameter ·.kind))) →
      CacheOK prims Ks' (lab + depth (jobs.map (circuits parameter ·.kind)) + 1 +
        checkLabels (tupleCount (jobs.map (circuits parameter ·.kind)))) s' → NoMpc prims s' → s ≤
            s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (outs, ⟨hist' i, lab + depth (jobs.map
            (circuits parameter ·.kind)) + 1 +
          checkLabels (tupleCount (jobs.map (circuits parameter ·.kind))), tg⟩)) >>=
            hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (jobs.mapM (inputShares prims.hash (prssCtx
          (dealtKeys parameter seeds pairKeys) kT kP i))) >>=
        fun inputs => (runJobs K (realRunBuildingBlocks prims.hash K (prssCtx
            (dealtKeys parameter seeds pairKeys) kT kP i) mode)
          (jobs.map (circuits parameter ·.kind)) inputs).run ⟨fun _ => [], lab, tg⟩ >>= g i) >>=
        hybridHonestRounds F reply (fuel + depth (jobs.map (circuits parameter ·.kind)) *
            mode.rounds + 1 +
          checkLabels (tupleCount (jobs.map (circuits parameter ·.kind))) + 1))).run' s}[event z] ≤
      δ * checkCost E c (tupleCount (jobs.map (circuits parameter ·.kind))) Ks.card + ε := by
  set circs := jobs.map (circuits parameter ·.kind) with hcircs
  simp only [inputShares_fun, mapM_oracleStep]
  refine draw_step_later prims F reply _ (fun i => jobs.mapM (inputQuery prims (prssCtx
      (dealtKeys parameter seeds pairKeys) kT kP i)))
    (fun i => FrameR.mapM _ (fun job => FrameR.inputQuery prims _ job) _) _ event s hn _
    fun w s₁ hw hn₁ hle₁ hfr₁ => ?_
  have hwv : ∀ h' s'', Good prims h' → s₁ ≤ s'' → Agrees h' s'' → ∀ i, w i = batchInputs prims h' seeds
      jobs i := by
    intro h' s'' hg hle ha i
    rw [hw h' s'' hg hle ha i, D_mapM]
    exact List.map_congr_left fun job _ => funext fun T => D_inputQuery prims h' parameter seeds
        pairKeys kT kP i job T
  obtain ⟨h₁, hg₁, ha₁⟩ : ∃ h₁, Good prims h₁ ∧ Agrees h₁ s₁ := ⟨hashOf prims s₁, good_hashOf prims
      s₁,
    agrees_hashOf prims hn₁⟩
  have hw₁ : w = batchInputs prims h₁ seeds jobs := funext (hwv h₁ s₁ hg₁ le_rfl ha₁)
  rw [hw₁]
  simp only [runJobs_eq, StateT.run_bind, bind_assoc]
  rw [List.range_eq_range']
  have hW := layerInv_zero (jobs := circs) (x := batchInputs prims h₁ seeds jobs)
    (batchInputs_main prims h₁ seeds circuits parameter jobs)
  refine layers_bound prims K (dealtKeys parameter seeds pairKeys) kT kP F reply mode circs
      (batchInputs prims h₁ seeds jobs)
    (depth circs) 0 _ _ [] (by simp) hW (by simp) (fun _ _ => [])
        (fun _ _ _ _ _ => rfl) lab tg Lk c Ks hLk hKs s₁ hn₁
    (cacheOK_of_frame hcs hfr₁) fuel g event δ hδ ε fun hist' Ks' s' h1 h2 h3 h4 => ?_
  refine h _ hist' Ks' s' (fun h' s'' hg hle ha => ?_) h1 (by simpa using h2) h3 (hle₁.trans h4)
  rw [← mainOutputs_batch prims h' seeds circuits parameter jobs, ← hw₁]
  exact congrArg (mainOutputs _) (funext (hwv h' s'' hg (h4.trans hle) ha))

end BatchStep

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Chunks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (mode : ReshareMode)

theorem chunks_step [Nonempty C.Party] {L R : Type} (F : Functionality
    (RoSpec hs C) C PEmpty PEmpty L R) (reply : L → R)
    (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) {α : Type} :
    ∀ (js : List (List Job)) (lab k Lk c : ℕ) (Ks : Finset Seed), Lk ≤ lab → Ks.card ≤ c →
      ∀ (s : hs.QueryCache), NoMpc prims s → CacheOK prims Ks Lk s → ∀ (fuel : ℕ)
      (g : C.Party → List (Option (List (List Bit))) × (ℕ × ℕ) → PartyM
          (RoSpec hs C) C E RealSpec α)
      (event : (C.Party → Option α) → Prop) (δ : ℝ≥0∞), (event (fun _ => none) → 1 ≤ δ) → ∀
          (ε : ℝ≥0∞),
      (∀ (outs : List (Option (List (List Bit)))) (Ks' : Finset Seed) (s' : hs.QueryCache),
        (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h' s'' →
          outs = js.map fun jobs => some (jobs.map fun job => D prims h'
              (roEvalJob prims circuits parameter seeds job))) →
        Ks'.card ≤ c + (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum →
        CacheOK prims Ks' (lab + (js.map (batchLabels circuits parameter)).sum) s' → NoMpc prims s'
            → s ≤ s' →
        Pr{let z ← (simulateQ (prims.localAnswer)
          (honestStart (fun i => g i (outs, (lab + (js.map (batchLabels circuits parameter)).sum, k
              + js.length))) >>=
            hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => (js.mapM (realBatch prims.hash K circuits mode (prssCtx
            (dealtKeys parameter seeds pairKeys) kT kP i)
          parameter)).run (lab, k) >>= g i) >>=
          hybridHonestRounds F reply (fuel + (js.map (batchRounds circuits mode
              parameter)).sum))).run' s}[event z] ≤
        δ * chunksCost circuits E parameter c js + ε := by
  intro js
  induction js with
  | nil =>
    intro lab k Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    simp only [List.mapM_nil, StateT.run_pure, pure_bind, List.map_nil, List.sum_nil, Nat.add_zero,
        chunksCost,
      mul_zero, zero_add, List.length_nil] at h ⊢
    exact h [] Ks s (fun _ _ _ _ _ => rfl) hKs (hcs.mono_label hLk) hn le_rfl
  | cons jobs js ih =>
    intro lab k Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    simp only [List.mapM_cons, StateT.run_bind, realBatch_run, bind_assoc, pure_bind,
        StateT.run_pure]
    rw [show fuel + ((jobs :: js).map (batchRounds circuits mode parameter)).sum =
      (fuel + (js.map (batchRounds circuits mode parameter)).sum) + depth (jobs.map
          (circuits parameter ·.kind)) * mode.rounds +
        1 + checkLabels (tupleCount (jobs.map (circuits parameter ·.kind))) + 1 by
      simp only [List.map_cons, List.sum_cons, batchRounds, batchCount]; ring]
    refine le_trans (batch_step prims K F reply mode circuits parameter seeds pairKeys kT kP jobs
        lab k Lk c Ks hLk hKs s hn hcs
      _ _ event δ hδ (δ * chunksCost circuits E parameter (c + checkKeys
          (batchCount circuits parameter jobs)) js + ε) ?_) ?_
    · intro outs hist' Ks' s' houts hKs' hcs' hn' hle'
      dsimp only
      refine ih _ (k + 1) _ (c + checkKeys (batchCount circuits parameter jobs)) Ks' le_rfl hKs' s'
          hn' hcs' fuel _ event δ hδ ε ?_
      intro outs' Ks'' s'' houts' hKs'' hcs'' hn'' hle''
      dsimp only
      have hlab : lab + depth (jobs.map (circuits parameter ·.kind)) + 1 +
          checkLabels (tupleCount (jobs.map (circuits parameter ·.kind))) + (js.map
              (batchLabels circuits parameter)).sum =
          lab + ((jobs :: js).map (batchLabels circuits parameter)).sum := by
        simp only [List.map_cons, List.sum_cons, batchLabels, batchCount]; ring
      have hk : k + 1 + js.length = k + (jobs :: js).length := by simp; ring
      rw [hlab, hk]
      refine h _ Ks'' s'' (fun h' s₃ hg hle ha => ?_)
        (by simp only [List.map_cons, List.sum_cons]; omega) (hlab ▸ hcs'') hn''
        (hle'.trans hle'')
      rw [List.map_cons, houts h' s₃ hg (hle''.trans hle) ha, houts' h' s₃ hg hle ha]
    · rw [chunksCost, mul_add δ (checkCost E c _ c), add_assoc]
      gcongr
      exact checkCost_mono _ _ _ hKs

end Chunks

end ThresholdLeanXmssSecurity

