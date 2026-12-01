module

public import ThresholdLeanXmssDkg.Proofs.Trees.Tree
public import ThresholdLeanXmssDkg.Proofs.World.InlinePrograms

/-!
# The dealer of a tree is the clear ceremony

When the circuits compute `Th`, the dealer evaluates each job as `referenceJob` does, because the
inputs of `Th` that the MPC evaluates are in the table and never cached (`localAnswer_dealer`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section DealerRun

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The log of the dealer -/

/-- With its log dropped, the dealer runs `ceremonyOutput` with all jobs of a run at once. -/
theorem fst_dealerCeremony (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits)
    (settings : Settings) (hsize : 0 < settings.batchSize) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree) :
    Prod.fst <$> dealerCeremony hash circuits settings publicParam seeds held tree =
      ceremonyOutput hash.toHash publicParam
        (fun js => some <$> js.mapM (evalJob hash circuits publicParam seeds)) held tree := by
  let φ : ∀ {β : Type}, WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) β →
      OracleComp (unifSpec + hs) β := fun x => Prod.fst <$> x.run
  have hpure : ∀ {β : Type} (b : β), φ (pure b) = pure b := fun b => WriterT.fst_map_run_pure' b
  have hbind : ∀ {β γ : Type} (x : WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) β)
      (f : β → WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) γ),
      φ (x >>= f) = φ x >>= fun b => φ (f b) := fun x f => WriterT.fst_map_run_bind' x f
  have hlift : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
      φ (liftM oa : WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) β) = oa :=
    fun oa => by
      change Prod.fst <$> ((fun a => (a, (∅ : List (List (List Bit))))) <$> oa) = oa
      simp
  have htell : ∀ w : List (List (List Bit)),
      φ (tell w : WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) PUnit) =
        pure PUnit.unit := fun w => by
    change Prod.fst <$> (pure (PUnit.unit, w) : OracleComp (unifSpec + hs) _) = _
    simp
  have hmap : mapHash φ (mapHash (fun {β : Type} (oa : OracleComp (unifSpec + hs) β) =>
      (liftM oa : WriterT (List (List (List Bit))) (OracleComp (unifSpec + hs)) β)) hash.toHash) =
        hash.toHash := by
    simp only [mapHash, hlift]
  unfold dealerCeremony
  change φ _ = _
  rw [ceremonyOutput_map_monad φ hpure hbind, hmap]
  congr 1
  funext js
  rw [batched_map_monad φ hpure hbind, ← batched_some settings.batchSize hsize]
  congr 1
  funext js'
  simp only [hbind, hpure, hlift, htell, pure_bind]
  rw [map_eq_bind_pure_comp]
  rfl

/-! ## Runs that leave the cache as it is -/

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- A local computation that leaves each cache as it is and gives `a`. -/
def FixedL (prims : Primitives hs C) {α : Type} (oa : OracleComp (LocalSpec hs C) α) (a : α) :
    Prop :=
  ∀ s, (simulateQ prims.localAnswer oa).run s = pure (a, s)

variable {prims : Primitives hs C}

theorem FixedL.pure {α : Type} (a : α) : FixedL prims (pure a : OracleComp (LocalSpec hs C) α) a :=
  fun _ => by simp

theorem FixedL.bind {α β : Type} {oa : OracleComp (LocalSpec hs C) α}
    {f : α → OracleComp (LocalSpec hs C) β} {a : α} {b : β} (h1 : FixedL prims oa a)
    (h2 : FixedL prims (f a) b) : FixedL prims (oa >>= f) b := fun s => by
  rw [simulateQ_bind, StateT.run_bind, h1, pure_bind, h2]

theorem FixedL.map {α β : Type} {oa : OracleComp (LocalSpec hs C) α} {a : α} (g : α → β)
    (h : FixedL prims oa a) : FixedL prims (g <$> oa) (g a) := by
  rw [map_eq_bind_pure_comp]
  exact h.bind (FixedL.pure _)

/-- Each lanes call of `prims` at an input of the MPC gives the value of `Th` and leaves the cache
as it is. -/
def MpcLanes (prims : Primitives hs C) (Th : HashInput → HashOutput) : Prop :=
  ∀ x, MpcInput (lanesBytes x) →
    FixedL prims (prims.hash.toHash.lanes x) (ofOutputLanes (Th (lanesBytes x)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mpcLanes_typed (Th : HashInput → HashOutput) (aes : Aes) :
    MpcLanes (Primitives.typed (C := C) Th aes) Th := by
  intro x hx s
  let prims := Primitives.typed (C := C) Th aes
  have hq : simulateQ prims.localAnswer
      (query (spec := LocalSpec (DkgSpec C) C) (.inr (.inl (prims.lanesCell x))) :
        OracleComp (LocalSpec (DkgSpec C) C) _) = prims.hashAnswer (prims.lanesCell x) :=
    (simulateQ_query _ _).trans (id_map _)
  have hfix : prims.fixed (prims.lanesCell x) = some (Th (lanesBytes x)) := by
    show typedCache Th (.inl (lanesBytes x)) = _
    simp [typedCache, QueryCache.ofFn_apply, hx]
  have e : liftStreams (C := C) (prims.lanesDecode x <$>
      (query (spec := unifSpec + DkgSpec C) (.inr (prims.lanesCell x)) :
        OracleComp (unifSpec + DkgSpec C) _)) = prims.lanesDecode x <$>
      (query (spec := LocalSpec (DkgSpec C) C) (.inr (.inl (prims.lanesCell x))) :
        OracleComp (LocalSpec (DkgSpec C) C) _) := by
    simp [liftStreams]
  change (simulateQ prims.localAnswer (liftStreams (C := C) (prims.real.lanes x))).run s = _
  rw [prims.lanes_eq x, e, simulateQ_map, hq, StateT.run_map, hashAnswer_of_isFixed prims hfix]
  rfl

/-! ## One job -/

/-- `referenceJob` after the PRF values of its points. -/
def jobCore {m : Type → Type} [Monad m] (hash : Tsig.Hash C m) (publicParam : PublicParam)
    (kind : JobKind) (values : List Digest) : m (List Bit) :=
  let value := fun k => values.getD k ⟨0, 0⟩
  match kind with
  | .chainEnd e l =>
      bitsOfDigest <$> chain hash.lanes publicParam .top e l 0 (CHAIN_LENGTH - 1) (by decide)
          (value 0)
  | .chainRow e l => do
      let y₁ ← chainStep hash.lanes publicParam .bottom e l ⟨0, by decide⟩ (value 0)
      let y₂ ← chainStep hash.lanes publicParam .bottom e l ⟨1, by decide⟩ y₁
      let y₃ ← chainStep hash.lanes publicParam .bottom e l ⟨2, by decide⟩ y₂
      pure (bitsOfDigest (Tsig.xor y₁ (value 1)) ++ bitsOfDigest (Tsig.xor y₂ (value 2)) ++
        bitsOfDigest y₃)
  | .chainValue e l p =>
      bitsOfDigest <$> chain hash.lanes publicParam .top e l 0 p.val (by have := p.isLt; omega)
          (value 0)
  | .commitment e => bitsOfDigest <$> Tsig.commitment hash publicParam e (value 0)
  | .randomizer => pure (bitsOfDigest (value 0))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem referenceJob_eq_jobCore {m : Type → Type} [Monad m] (hash : Tsig.Hash C m)
    (F : Tsig.Point → m Digest) (publicParam : PublicParam) (job : Job) :
    referenceJob hash F publicParam job = job.points.mapM F >>= jobCore hash publicParam job.kind :=
  rfl

section Fixed

variable (Th : HashInput → HashOutput) (hL : MpcLanes prims Th)
include hL

theorem fixedL_chainStep (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (mu : Fin (CHAIN_LENGTH - 1)) (value : Digest) :
    FixedL prims (chainStep prims.hash.toHash.lanes publicParam layer e i mu value)
      (chainStep (fixedHash C Th).lanes publicParam layer e i mu value).run :=
  (hL _ (Or.inl ⟨publicParam, layer, e, i, mu, value, rfl⟩)).bind (FixedL.pure _)

omit hL in
theorem fixedL_wotsChain {n : ℕ} (step : Fin n → Digest → OracleComp (LocalSpec hs C) Digest)
    (step' : Fin n → Digest → Id Digest) (hstep : ∀ j v, FixedL prims (step j v) (step' j v).run)
    (start : ℕ) : ∀ (steps : ℕ) (h : start + steps ≤ n) (v : Digest),
      FixedL prims (Wots.chain step start steps h v) (Wots.chain step' start steps h v).run
  | 0, _, v => FixedL.pure v
  | k + 1, h, v => (fixedL_wotsChain step step' hstep start k (by omega) v).bind (hstep _ _)

theorem fixedL_chain (publicParam : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    FixedL prims (chain prims.hash.toHash.lanes publicParam layer e i start steps h value)
      (chain (fixedHash C Th).lanes publicParam layer e i start steps h value).run :=
  fixedL_wotsChain _ _ (fun j v => fixedL_chainStep Th hL publicParam layer e i j v) start
    steps _ value

theorem fixedL_commitment (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    FixedL prims (Tsig.commitment prims.hash.toHash publicParam e ρ)
      (Tsig.commitment (fixedHash C Th) publicParam e ρ).run :=
  (hL _ (Or.inr ⟨publicParam, e, ρ, rfl⟩)).bind (FixedL.pure _)

theorem fixedL_jobCore (publicParam : PublicParam) (kind : JobKind) (values : List Digest) :
    FixedL prims (jobCore prims.hash.toHash publicParam kind values)
      (jobCore (fixedHash C Th) publicParam kind values).run := by
  cases kind with
  | chainEnd e l =>
    simp only [jobCore, Id.run_map]
    exact (fixedL_chain Th hL _ _ _ _ _ _ _ _).map _
  | chainRow e l =>
    simp only [jobCore, Id.run_bind, Id.run_pure]
    exact (fixedL_chainStep Th hL _ _ _ _ _ _).bind <| (fixedL_chainStep Th hL _ _ _ _ _ _).bind <|
      (fixedL_chainStep Th hL _ _ _ _ _ _).bind (FixedL.pure _)
  | chainValue e l p =>
    simp only [jobCore, Id.run_map]
    exact (fixedL_chain Th hL _ _ _ _ _ _ _ _).map _
  | commitment e =>
    simp only [jobCore, Id.run_map]
    exact (fixedL_commitment Th hL _ _ _).map _
  | randomizer => exact FixedL.pure _

end Fixed

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- When the circuits compute `Th`, a circuit gives `jobCore` on values of its arity. -/
theorem eval_eq_jobCore {Th : HashInput → HashOutput} {circuits : Circuits}
    (hc : CircuitsCompute C circuits Th) (publicParam : PublicParam) (kind : JobKind)
    (v : List Digest) (hv : v.length = kind.arity) :
    (circuits publicParam kind).eval (v.flatMap bitsOfDigest) =
      (jobCore (fixedHash C Th) publicParam kind v).run := by
  have hlen : v.length ≤ 3 := by rw [hv]; cases kind <;> simp [JobKind.arity]
  let pts : List Tsig.Point :=
    (List.range v.length).map fun i => Tsig.Point.randomizer .top (UInt32.ofNat i)
  let F : Tsig.Point → Digest := fun x => match x with
    | .randomizer _ e => v.getD e.toNat ⟨0, 0⟩
    | _ => ⟨0, 0⟩
  have hpts : pts.map F = v := by
    refine List.ext_getElem (by simp [pts]) fun i h1 h2 => ?_
    have hi : i < v.length := h2
    have hmod : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (lt_of_lt_of_le (show i < 4 by omega) (by decide))
    simp [pts, F, hmod, hi]
  have h := hc publicParam ⟨kind, pts⟩ F (by simp [pts, hv])
  dsimp only at h
  rw [hpts] at h
  rw [h, referenceJob_eq_jobCore]
  simp only [List.mapM_pure, Id.run_bind, Id.run_pure]
  rw [hpts]

/-- The values of a list of points, padded to the length of the list. -/
def pad (k : ℕ) (v : List Digest) : List Digest := List.ofFn fun i : Fin k => v.getD i ⟨0, 0⟩

theorem pad_cons (k : ℕ) (a : Digest) (v : List Digest) : pad (k + 1) (a :: v) = a :: pad k v := by
  simp [pad, List.ofFn_succ]

theorem length_pad (k : ℕ) (v : List Digest) : (pad k v).length = k := by simp [pad]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapM_pad {n : Type → Type} [Monad n] [LawfulMonad n] {α : Type} (F : α → n Digest) :
    ∀ xs : List α, xs.mapM F = pad xs.length <$> xs.mapM F
  | [] => by simp [pad]
  | x :: xs => by
    conv_lhs => rw [List.mapM_cons, mapM_pad F xs]
    simp [List.mapM_cons, pad_cons]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapM_congr_mem {n : Type → Type} [Monad n] [LawfulMonad n] {α β : Type} (f g : α → n β) :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      mapM_congr_mem f g l fun a' ha' => h a' (by simp [ha'])]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two fixed signing hashes that agree on the inputs of the MPC give one value of each job. -/
theorem jobCore_congr_mpc (H H' : Tsig.Hash C Id)
    (hH : ∀ x, MpcInput (lanesBytes x) → H.lanes x = H'.lanes x) (publicParam : PublicParam)
    (kind : JobKind) (values : List Digest) :
    jobCore H publicParam kind values = jobCore H' publicParam kind values := by
  have hstep : ∀ (layer : Layer) (e : UInt32) (i : Fin V),
      chainStep H.lanes publicParam layer e i = chainStep H'.lanes publicParam layer e i := by
    intro layer e i
    funext mu value
    unfold chainStep th
    rw [hH _ (Or.inl ⟨publicParam, layer, e, i, mu, value, rfl⟩)]
  have hchain : ∀ (layer : Layer) (e : UInt32) (i : Fin V) (start steps : ℕ)
      (h : start + steps < CHAIN_LENGTH) (value : Digest),
      chain H.lanes publicParam layer e i start steps h value =
        chain H'.lanes publicParam layer e i start steps h value := by
    intro layer e i start steps h value
    unfold chain
    rw [hstep]
  cases kind with
  | chainEnd e l => simp only [jobCore, hchain]
  | chainRow e l => simp only [jobCore, hstep]
  | chainValue e l p => simp only [jobCore, hchain]
  | commitment e =>
    simp only [jobCore]
    unfold Tsig.commitment
    dsimp only
    rw [hH _ (Or.inr ⟨publicParam, e, values.getD 0 ⟨0, 0⟩, rfl⟩)]
  | randomizer => rfl

section Dealer

variable (Th : HashInput → HashOutput) (hL : MpcLanes prims Th) {circuits : Circuits}
  (hc : CircuitsCompute C circuits Th)
include hL hc

/-- When the circuits compute `Th`, the dealer evaluates a job as `referenceJob` with the PRF
values of the seeds. -/
theorem localAnswer_evalJob (publicParam : PublicParam) (seeds : C.Term → Seed) (job : Job)
    (harity : job.points.length = job.kind.arity) :
    simulateQ prims.localAnswer (evalJob prims.hash circuits publicParam seeds job) =
      simulateQ prims.localAnswer
        (referenceJob prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam job) := by
  rw [referenceJob_eq_jobCore]
  unfold evalJob
  rw [mapM_pad (Tsig.F prims.hash.toHash seeds) job.points]
  simp only [bind_map_left, simulateQ_bind]
  refine bind_congr fun v => ?_
  apply StateT.ext
  intro s
  rw [fixedL_jobCore Th hL, simulateQ_pure, StateT.run_pure,
    eval_eq_jobCore hc _ _ _ (by rw [length_pad, harity])]

/-- When the circuits compute `Th`, the dealer of a tree runs as `referenceTree`. -/
theorem localAnswer_dealer (settings : Settings) (hsize : 0 < settings.batchSize)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree) :
    simulateQ prims.localAnswer
        (Prod.fst <$> dealerCeremony prims.hash circuits settings publicParam seeds held tree) =
      simulateQ prims.localAnswer
        (referenceTree prims.hash.toHash (Tsig.F prims.hash.toHash seeds) publicParam held
          tree) := by
  have hp : ∀ {β : Type} (b : β),
      simulateQ prims.localAnswer (pure b : OracleComp (LocalSpec hs C) β) = pure b :=
    fun b => simulateQ_pure _ b
  have hb : ∀ {β γ : Type} (x : OracleComp (LocalSpec hs C) β)
      (f : β → OracleComp (LocalSpec hs C) γ),
      simulateQ prims.localAnswer (x >>= f) =
        simulateQ prims.localAnswer x >>= fun b => simulateQ prims.localAnswer (f b) :=
    fun x f => simulateQ_bind _ x f
  rw [fst_dealerCeremony prims.hash circuits settings hsize]
  unfold referenceTree
  rw [ceremonyOutput_map_monad (fun {β} oa => simulateQ prims.localAnswer oa) hp hb,
    ceremonyOutput_map_monad (fun {β} oa => simulateQ prims.localAnswer oa) hp hb]
  refine ceremonyOutput_congr _ _ _ _ (fun js hjs => ?_) held tree
  simp only [simulateQ_map, mapM_map_monad (fun {β} oa => simulateQ prims.localAnswer oa) hp hb]
  congr 1
  exact mapM_congr_mem _ _ js fun job hjob =>
    localAnswer_evalJob Th hL hc publicParam seeds job (hjs job hjob)

/-- When the circuits compute `Th`, the dealer of a tree followed by a continuation runs as
`referenceTree` followed by the same continuation. -/
theorem dealer_continuation (settings : Settings) (hsize : 0 < settings.batchSize)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (held : HeldTop) (tree : Tree)
    (i : C.Party) {α : Type} (k : Option TreeOutput → OracleComp (LocalSpec hs C) α)
    (s : hs.QueryCache) :
    (simulateQ prims.localAnswer (idealTree prims circuits settings publicParam seeds held tree >>=
        fun a => k (a i))).run' s =
      (simulateQ prims.localAnswer (referenceTree prims.hash.toHash
        (Tsig.F prims.hash.toHash seeds) publicParam held tree >>= k)).run' s := by
  have hI : idealTree prims circuits settings publicParam seeds held tree >>= (fun a => k (a i)) =
      (Prod.fst <$> dealerCeremony prims.hash circuits settings publicParam seeds held tree) >>=
        k := by
    simp only [idealTree, bind_map_left]
  rw [hI, simulateQ_bind, simulateQ_bind,
    localAnswer_dealer Th hL hc settings hsize publicParam seeds held tree]

end Dealer

end DealerRun

end ThresholdLeanXmssSecurity.DkgCompletenessProof
