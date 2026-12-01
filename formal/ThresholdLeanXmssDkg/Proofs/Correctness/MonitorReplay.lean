module

public import ThresholdLeanXmssDkg.Proofs.Base.Functionalities
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutRun
public import ThresholdLeanXmssDkg.Proofs.Correctness.RecordedRun
public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.SplitBase
public import ThresholdLeanXmssDkg.Proofs.Correctness.OpeningReach
public import ThresholdLeanXmssDkg.Proofs.Correctness.BatchRecords
public import ThresholdLeanXmssDkg.Proofs.Correctness.BatchRecords

/-!
# The replay of the monitor on the recorded run

Each call of `streamWorld` keeps `NoMpc` on the hash cache.
The section `GhostMonitor` gives the balance and the condition of the record of `recRun`, and
replays the reference of the monitor on the cache.
The section `MpcCells` removes the MPC cells from a cache, and a computation in `streamWorld`
from the clean world is the computation with its final world cleaned.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

/-! ## One call of the stream world -/

section World

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [∀ t, SampleableType (hs.Range t)] in
/-- The programming call keeps `NoMpc`.
It writes no cell on an input of the table. -/
theorem programAnswer_preservesInv (x : (ProgramSpec (RoSpec hs C)).Domain) :
    StateT.PreservesInv (prims.programAnswer x) (NoMpc prims) := by
  rcases x with ⟨t | _, u⟩
  · intro s hs z hz
    simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
      pure_bind] at hz
    split_ifs at hz with hg
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      intro y hy
      have hne : y ≠ t := fun he => hg (Or.inl (he ▸ hy))
      show (s.cacheQuery t u) y = none
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hs y hy
  · intro s hs z hz
    simp only [Primitives.programAnswer, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hs

theorem localAnswer_preservesInv (t : (LocalSpec hs C).Domain) :
    StateT.PreservesInv (prims.localAnswer t) (NoMpc prims) :=
  fun s hs p hp => (localAnswer_support (hashOf prims s) t s p hp).2.1 hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onHash_preservesInv {α : Type} {m : StateT hs.QueryCache ProbComp α}
    (hm : StateT.PreservesInv m (NoMpc prims)) :
    StateT.PreservesInv (onHash m) fun st : StreamState hs C => NoMpc prims st.1 := by
  intro st hst z hz
  simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hm st.1 hst r hr

/-- Each call of `streamWorld` keeps `NoMpc` on the hash cache. -/
theorem streamWorld_preservesInv (D : C.Coalition) :
    QueryImpl.PreservesInv (streamWorld prims D) fun st : StreamState hs C => NoMpc prims st.1 := by
  rintro ((t | p) | (u | q | x))
  · exact onHash_preservesInv prims (localAnswer_preservesInv prims t)
  · exact onHash_preservesInv prims (programAnswer_preservesInv prims p)
  · exact onHash_preservesInv prims (localAnswer_preservesInv prims _)
  · exact onHash_preservesInv prims (localAnswer_preservesInv prims _)
  · show StateT.PreservesInv (if Hidden D x.1.1 then _ else _) _
    split_ifs
    · intro st hst z hz
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hst
    · exact onHash_preservesInv prims (localAnswer_preservesInv prims _)

/-- Each computation in `streamWorld` from a start with `NoMpc` ends with `NoMpc`. -/
theorem streamWorld_noMpc (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (world : StreamState hs C)
    (h : NoMpc prims world.1) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run world), NoMpc prims z.2.1 :=
  OracleComp.simulateQ_run_preservesInv _ _ (streamWorld_preservesInv prims D) oa world h

omit [DecidableEq ι] in
/-- A cache with `NoMpc` agrees with a good `H`, namely `hashOf`. -/
theorem exists_good_agrees {s : hs.QueryCache} (h : NoMpc prims s) :
    ∃ hf, Good prims hf ∧ Agrees hf s :=
  ⟨hashOf prims s, good_hashOf prims s, agrees_hashOf prims h⟩

end World

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace GhostMonitor

attribute [local instance] Classical.propDecidable

/-! ## The support with `H` fixed -/

section Support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, a program has only outcomes of the program. -/
theorem support_fixHash_subset {κ : Type} {G : OracleSpec κ} (h : (t : ι) → hs.Range t) {α : Type}
    (oa : OracleComp (PartySpec (RoSpec hs C) C E G) α) : support (simulateQ
        (fixHash h) oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    intro z hz
    rw [simulateQ_bind, simulateQ_query, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    rw [mem_support_bind_iff]
    exact ⟨r, by simp, ih r hz⟩

end Support

/-! ## The records of the batches -/

section Records

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

theorem batchOutputsOf_append (r₁ r₂ : Record C E) :
    batchOutputsOf (r₁ ++ r₂) = batchOutputsOf r₁ ++ batchOutputsOf r₂ := by
  simp [batchOutputsOf, List.filterMap_append]

/-- A record has as many batch outputs as starts of checks. -/
def Balanced (record : Record C E) : Prop := (startsOf record).length =
    (batchOutputsOf record).length

theorem Balanced.append {r₁ r₂ : Record C E} (h₁ : Balanced r₁) (h₂ : Balanced r₂) : Balanced
    (r₁ ++ r₂) := by
  unfold Balanced at *
  rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening.startsOf_append, batchOutputsOf_append, List.length_append, List.length_append, h₁, h₂]

/-- The first `N` batches of a record are right. -/
def RightUpTo (right : BatchStart C → List (List Bit) → Prop) (N : ℕ)
    (record : Record C E) : Prop :=
  ∀ k < N, ∀ b out, (startsOf record)[k]? = some b → (batchOutputsOf record)[k]? = some out → right
      b out

theorem rightUpTo_left {right : BatchStart C → List (List Bit) → Prop} {N : ℕ} {r₁ r₂ : Record C E}
    (hb : Balanced r₁) (hr : RightUpTo right N (r₁ ++ r₂)) : RightUpTo right N r₁ := by
  intro k hk b out hs ho
  have hlt : k < (startsOf r₁).length := (List.getElem?_eq_some_iff.1 hs).1
  refine hr k hk b out ?_ ?_
  · rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening.startsOf_append, List.getElem?_append_left hlt]
    exact hs
  · rw [batchOutputsOf_append, List.getElem?_append_left (hb ▸ hlt)]
    exact ho

theorem rightUpTo_right {right : BatchStart C → List (List Bit) → Prop} {N M : ℕ}
    {r₁ r₂ : Record C E}
    (hb : Balanced r₁) (hlen : (startsOf r₁).length ≤ N) (hr : RightUpTo right (N + M) (r₁ ++ r₂)) :
    RightUpTo right M r₂ := by
  intro k hk b out hs ho
  refine hr ((startsOf r₁).length + k) (by omega) b out ?_ ?_
  · rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening.startsOf_append, List.getElem?_append_right (by omega)]
    simpa using hs
  · rw [batchOutputsOf_append, List.getElem?_append_right (by rw [← hb]; omega), hb]
    simpa using ho

end Records

/-! ## Balanced records -/

section Balance

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-- Each outcome of `x` with a value has a balanced record. -/
def BalR {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) : Prop :=
  ∀ st z, z ∈ support ((x.run st).run.run) → ∀ a st', z.1 = some (a, st') → Balanced z.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem balR_pure {β : Type} (b : β) : BalR (pure b : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) := by
  intro st z hz a st' _
  simp at hz
  subst hz
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem balR_bind {β γ : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) (f : β → StateT (ℕ × ℕ)
    (RecM (RoSpec hs C) C E) γ)
    (hx : BalR x) (hf : ∀ b, BalR (f b)) : BalR (x >>= f) := by
  intro st z hz a st' hza
  rw [StateT.run_bind] at hz
  obtain ⟨z₁, h₁, ⟨-, rfl⟩ | ⟨p, hp, z₂, h₂, rfl⟩⟩ := mem_support_recM_bind _ _ z hz
  · cases hza
  · obtain ⟨c, st₁⟩ := p
    exact (hx st z₁ h₁ c st₁ hp).append (hf c st₁ z₂ h₂ a st' hza)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem balR_liftS {β : Type} (x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) β) : BalR
    (RecM.liftS x) := by
  intro st z hz a st' _
  change z ∈ support (liftM (x.run st).run : WriterT (List (RecEvent C E)) _ _).run at hz
  rw [WriterT.run_liftM, support_map] at hz
  obtain ⟨o, -, rfl⟩ := hz
  rfl

end Balance

/-! ## The record of one batch -/

section BatchRecord

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (hash : Hash C (OracleComp (LocalSpec hs C))) (K : Constants C E) (circuits : Circuits)
  (settings : Settings)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An outcome of `recCheckOpen b` with a value records the start `b`, the opening of `b.v'` and the
batch output, and it gives this output. -/
theorem recCheckOpen_complete (b : BatchStart C) (k : ℕ) (st : ℕ × ℕ)
    (z : Option (Option (List (List Bit)) × (ℕ × ℕ)) × Record C E)
    (hz : z ∈ support ((recCheckOpen hash K b k).run st).run.run) (a : Option (List (List Bit)))
        (st' : ℕ × ℕ)
    (hza : z.1 = some (a, st')) :
    ∃ inbox out, z.2 = [RecEvent.start b, RecEvent.opened b.v' inbox, RecEvent.output out] ∧ a =
        some out := by
  unfold recCheckOpen at hz
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, RecM.liftS, StateT.run_mk,
      StateT.run_set,
    StateT.run_pure] at hz
  obtain ⟨z₁, h₁, rfl⟩ := mem_support_record_bind _ _ z hz
  rcases mem_support_lift_bind _ _ z₁ h₁ with rfl | ⟨p, z₂, h₂, rfl⟩
  · cases hza
  rcases mem_support_lift_bind _ _ _ h₂ with rfl | ⟨p₁, z₃, h₃, rfl⟩
  · cases hza
  rcases mem_support_lift_bind _ _ _ h₃ with rfl | ⟨p₂, z₄, h₄, rfl⟩
  · cases hza
  obtain ⟨z₅, h₅, rfl⟩ := mem_support_record_bind _ _ _ h₄
  rcases mem_support_lift_bind _ _ _ h₅ with rfl | ⟨p₃, z₆, h₆, rfl⟩
  · cases hza
  obtain ⟨z₇, h₇, rfl⟩ := mem_support_record_bind _ _ _ h₆
  simp at h₇
  subst h₇
  simp only [Option.some.injEq, Prod.mk.injEq] at hza
  exact ⟨p₂.1, _, by simp, hza.1.symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An outcome of `recBatch` with a value records one start of the jobs and the parameter of the
batch, the opening and the batch output, and it gives this output. -/
theorem recBatch_complete (ctx : Context C) (parameter : PublicParam) (jobs : List Job)
    (st : ℕ × ℕ)
    (z : Option (Option (List (List Bit)) × (ℕ × ℕ)) × Record C E)
    (hz : z ∈ support ((recBatch hash K circuits settings ctx parameter jobs).run st).run.run)
    (a : Option (List (List Bit))) (st' : ℕ × ℕ) (hza : z.1 = some (a, st')) :
    ∃ b : BatchStart C, b.jobs = jobs ∧ b.publicParam = parameter ∧ ∃ inbox out,
      z.2 = [RecEvent.start b, RecEvent.opened b.v' inbox, RecEvent.output out] ∧ a = some out := by
  rcases st with ⟨label, k⟩
  simp only [recBatch, StateT.run_bind, StateT.run_get, pure_bind, RecM.liftS, StateT.run_mk,
      StateT.run_lift] at hz
  rcases mem_support_lift_bind _ _ z hz with rfl | ⟨p, z₂, h₂, rfl⟩
  · cases hza
  rcases mem_support_lift_bind _ _ _ h₂ with rfl | ⟨p₁, z₃, h₃, rfl⟩
  · cases hza
  rcases mem_support_lift_bind _ _ _ h₃ with rfl | ⟨p₂, z₄, h₄, rfl⟩
  · cases hza
  exact ⟨_, rfl, rfl, recCheckOpen_complete hash K _ _ _ _ h₄ a st' hza⟩

end BatchRecord

/-! ## Graded soundness of a recorded program -/

section Graded

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (h : (t : ι) → hs.Range t) (right : BatchStart C → List
        (List Bit) → Prop)

/-- Each outcome of `x` with `H` fixed to `h` and a value, whose first `N` batches are right, has at
most `N` batches and a value with `P`. -/
def CondR (N : ℕ) {β : Type} (P : β → Prop) (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) : Prop :=
  ∀ st z, z ∈ support (simulateQ (fixHash h) ((x.run st).run.run)) → ∀ a st', z.1 = some (a, st') →
    RightUpTo right N z.2 → (startsOf z.2).length ≤ N ∧ P a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_pure {β : Type} (P : β → Prop) (b : β) (hb : P b) :
    CondR (E := E) h right 0 P (pure b) := by
  intro st z hz a st' hza _
  simp at hz
  subst hz
  simp only [Option.some.injEq, Prod.mk.injEq] at hza
  obtain ⟨rfl, -⟩ := hza
  exact ⟨by simp [startsOf], hb⟩

variable {h right}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_mono {β : Type} {N N' : ℕ} {P : β → Prop} {x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β}
    (hx : CondR h right N P x) (hle : N ≤ N') : CondR h right N' P x := by
  intro st z hz a st' hza hr
  obtain ⟨hlen, hP⟩ := hx st z hz a st' hza fun k hk => hr k (by omega)
  exact ⟨hlen.trans hle, hP⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_bind {β γ : Type} {n k : ℕ} {Q : β → Prop} {P : γ → Prop}
    {x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β}
    {f : β → StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) γ} (hx : CondR h right n Q x) (hbal : BalR x)
    (hf : ∀ b, Q b → CondR h right k P (f b)) : CondR h right (n + k) P (x >>= f) := by
  intro st z hz a st' hza hr
  rw [StateT.run_bind] at hz
  obtain ⟨z₁, h₁, ⟨-, rfl⟩ | ⟨p, hp, z₂, h₂, rfl⟩⟩ := ThresholdLeanXmssSecurity.DkgCorrectnessProof.GhostBatch.mem_support_fix_bind h _ _ z hz
  · cases hza
  · obtain ⟨c, st₁⟩ := p
    have hb₁ := hbal st z₁ (support_fixHash_subset h _ h₁) c st₁ hp
    obtain ⟨hlen₁, hQ⟩ := hx st z₁ h₁ c st₁ hp fun j hj => rightUpTo_left hb₁ hr j (by omega)
    obtain ⟨hlen₂, hP⟩ := hf c hQ st₁ z₂ h₂ a st' hza (rightUpTo_right hb₁ hlen₁ hr)
    refine ⟨?_, hP⟩
    rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening.startsOf_append, List.length_append]
    omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_liftS {β : Type} (P : β → Prop) (x : StateT (ℕ × ℕ) (PartyM
    (RoSpec hs C) C E RealSpec) β)
    (hx : ∀ st o, o ∈ support (simulateQ (fixHash h) (x.run st).run) → ∀ b st', o = some
        (b, st') → P b) :
    CondR h right 0 P (RecM.liftS x) := by
  intro st z hz a st' hza _
  obtain ⟨hnil, ho⟩ := ThresholdLeanXmssSecurity.DkgCorrectnessProof.GhostBatch.mem_support_fix_lift h (x.run st) z hz
  rw [hnil]
  exact ⟨by simp [startsOf], hx st _ ho a st' hza⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_true {β : Type} (x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) β) :
    CondR h right 0 (fun _ => True) (RecM.liftS x) :=
  condR_liftS _ x fun _ _ _ _ _ _ => trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_mapM {β γ : Type} (f : β → StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) γ) (g : β → γ)
    (hf : ∀ b, CondR h right 1 (· = g b) (f b)) (hb : ∀ b, BalR (f b)) :
    ∀ l : List β, CondR h right l.length (· = l.map g) (l.mapM f)
  | [] => condR_pure h right _ _ rfl
  | b :: l => by
    rw [List.mapM_cons]
    refine condR_mono (condR_bind (hf b) (hb b) fun c hc => condR_bind (condR_mapM f g hf hb l)
      (closed_mapM (fun x => BalR x) balR_pure balR_bind f hb l) fun cs hcs => condR_pure h right _
          _ ?_)
      (by simp; omega)
    rw [hc, hcs, List.map_cons]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_batched (size : ℕ) (run : List Job → StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (Option (List
    (List Bit))))
    (run' : List Job → Option (List (List Bit))) (hr : ∀ js, CondR h right 1 (· = run' js) (run js))
    (hb : ∀ js, BalR (run js)) (jobs : List Job) :
    CondR h right (chunks size jobs).length (· = batched (m := Id) size run' jobs)
        (batched size run jobs) := by
  unfold batched
  refine condR_mono (condR_bind (condR_mapM run run' hr hb _) (closed_mapM
      (fun x => BalR x) balR_pure balR_bind
    run hb _) fun outs houts => condR_pure h right _ _ ?_) (by omega)
  rw [houts, id_bind_eq_apply, id_mapM]
  rfl

end Graded

/-! ## The recorded program with right batches -/

section Program

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
        (hash : Hash C (OracleComp (LocalSpec hs C))) (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (prims : Primitives hs C)

/-- A batch start `b` with the output `out` is right for `h` on `seeds`. -/
def RightAt (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (b : BatchStart C) (out : List
    (List Bit)) :
    Prop :=
  RightBatch prims circuits h b.publicParam seeds b.jobs (some out)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem balR_recBatch (ctx : Context C) (parameter : PublicParam) (jobs : List Job) :
    BalR (recBatch hash K circuits settings ctx parameter jobs) := by
  intro st z hz a st' hza
  obtain ⟨b, -, -, inbox, out, hz2, -⟩ := recBatch_complete hash K circuits settings ctx parameter jobs
      st z hz a st' hza
  rw [hz2]
  simp [Balanced, startsOf, batchOutputsOf]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_recBatch (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed) (ctx : Context C)
    (parameter : PublicParam) (jobs : List Job) :
    CondR h (RightAt circuits prims h seeds) 1
      (· = some (jobs.map fun job => D prims h (roEvalJob prims circuits parameter seeds job)))
      (recBatch hash K circuits settings ctx parameter jobs) := by
  intro st z hz a st' hza hr
  obtain ⟨b, hjobs, hparameter, inbox, out, hz2, rfl⟩ :=
    recBatch_complete hash K circuits settings ctx parameter jobs st z
        (support_fixHash_subset h _ hz) a st' hza
  rw [hz2] at hr ⊢
  refine ⟨by simp [startsOf], ?_⟩
  have hright := hr 0 Nat.one_pos b out (by simp [startsOf]) (by simp [batchOutputsOf])
  unfold RightAt RightBatch at hright
  rw [hright, hjobs, hparameter]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem balR_recRun (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    BalR (recRun hash K circuits settings i keys jobs) :=
  balR_bind _ _ (balR_liftS _) fun _ =>
    closed_batched (fun x => BalR x) balR_pure balR_bind _ _
        (balR_recBatch hash K circuits settings _ _) jobs

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem condR_recRun (h : (t : ι) → hs.Range t) (seeds : C.Term → Seed)
    (hsize : 0 < settings.batchSize)
    (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    CondR h (RightAt circuits prims h seeds) (chunks settings.batchSize jobs).length
      (· = evalRun prims circuits keys.publicParam seeds h jobs)
          (recRun hash K circuits settings i keys jobs) := by
  rw [evalRun_eq, ← batched_id settings.batchSize hsize]
  refine condR_mono (condR_bind (condR_true _) (balR_liftS _) fun prss _ => ?_) (Nat.zero_add _).le
  exact condR_batched _ _ _ (fun js => condR_recBatch hash K circuits settings prims h seeds _ _ js)
    (fun js => balR_recBatch hash K circuits settings _ _ js) jobs

end Program

/-! ## A computation of `H` on the free copy of `streamWorld` -/

section Reference

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- From a cache that agrees with a good `h`, some answer of `H` is `h q` with a cache that agrees
with `h`. -/
theorem hashAnswer_exists (q : ι) (s : hs.QueryCache) (h : (t : ι) → hs.Range t)
    (hg : Good prims h) (ha : Agrees h s) :
    ∃ p ∈ support ((prims.hashAnswer q).run s), p.1 = h q ∧ Agrees h p.2 := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hu]
    exact ⟨(u, s), by simp, (hg q u hu).symm, ha⟩
  · rw [hashAnswer_of_not_isFixed prims hq]
    rcases hsq : s q with _ | u
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hsq]
      refine ⟨(h q, QueryCache.cacheQuery s q (h q)), ?_, rfl, ?_⟩
      · rw [support_map]
        exact ⟨h q, by simp [uniformSampleImpl], rfl⟩
      · intro q' v hv
        by_cases hqq : q' = q
        · subst hqq
          simp at hv
          exact hv
        · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hv
          exact ha q' v hv
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hsq]
      exact ⟨(u, s), by simp, (ha q u hsq).symm, ha⟩

/-- The runs of a computation on the free copy of `streamWorld` have the value with `H` fixed to
each good `h` that agrees with the end cache, and from each cache that agrees with a good `h` one
run has this value and an end cache that agrees with `h`.
A computation of `H` alone has this property. -/
def RefW {α : Type} (oa : OracleComp (RoSpec hs C) α) : Prop :=
  (∀ s z, z ∈ support ((simulateQ (streamWorld prims D)
      (free (liftComp oa (LocalSpec hs C)))).run s) →
      ∀ h, Good prims h → Agrees h z.2.1 → z.1 = ThresholdLeanXmssSecurity.D prims h oa) ∧
    ∀ s h, Good prims h → Agrees h s.1 →
      ∃ z ∈ support ((simulateQ (streamWorld prims D)
          (free (liftComp oa (LocalSpec hs C)))).run s),
        z.1 = ThresholdLeanXmssSecurity.D prims h oa ∧ Agrees h z.2.1

theorem refW_pure {α : Type} (a : α) : RefW prims D (pure a : OracleComp (RoSpec hs C) α) := by
  refine ⟨fun s z hz h _ _ => ?_, fun s h _ ha => ⟨(a, s), by simp [free], rfl, ha⟩⟩
  simp [free] at hz
  rw [hz]
  rfl

theorem refW_bind {α β : Type} (x : OracleComp (RoSpec hs C) α)
    (f : α → OracleComp (RoSpec hs C) β) (hx : RefW prims D x) (hf : ∀ a, RefW prims D (f a)) :
    RefW prims D (x >>= f) := by
  refine ⟨fun s z hz h hg ha => ?_, fun s h hg ha => ?_⟩
  · simp only [liftComp_bind, free, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hle := streamWorld_run_mono prims D _ y.2 z hz
    rw [D_bind, ← hx.1 s y hy h hg (ha.mono hle)]
    exact (hf y.1).1 y.2 z hz h hg ha
  · obtain ⟨y, hy, hyv, hya⟩ := hx.2 s h hg ha
    obtain ⟨z, hz, hzv, hza⟩ := (hf y.1).2 y.2 h hg hya
    refine ⟨z, ?_, ?_, hza⟩
    · simp only [liftComp_bind, free, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨y, hy, hz⟩
    · rw [hzv, D_bind, hyv]

theorem refW_hashQuery (q : ι) :
    RefW prims D (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) := by
  have hrun : ∀ s, (simulateQ (streamWorld prims D) (free (liftComp
      (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) (LocalSpec hs C)))).run s =
      (onHash (prims.hashAnswer q)).run s := fun s => by
    rw [show free (liftComp (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _)
        (LocalSpec hs C)) = (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr (.inl q)))) :
          OracleComp (WorldSpec (RoSpec hs C)) _) from rfl, simulateQ_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  refine ⟨fun s z hz h hg ha => ?_, fun s h hg ha => ?_⟩
  · rw [hrun] at hz
    obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ s z hz
    rw [D_hashQuery]
    exact ((hashAnswer_support q s.1 r hr).2.2 h hg ha).symm
  · obtain ⟨p, hp, hpv, hpa⟩ := hashAnswer_exists prims q s.1 h hg ha
    refine ⟨(p.1, (p.2, s.2)), ?_, by rw [D_hashQuery]; exact hpv, hpa⟩
    rw [hrun]
    simp only [onHash, StateT.run_mk, support_map, Set.mem_image]
    exact ⟨p, hp, rfl⟩

theorem refW_map {α β : Type} (f : α → β) (x : OracleComp (RoSpec hs C) α)
    (hx : RefW prims D x) : RefW prims D (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact refW_bind prims D _ _ hx fun _ => refW_pure prims D _

/-- The computations of `H` with `RefW`, as a monad. -/
def RefM (α : Type) : Type := {oa : OracleComp (RoSpec hs C) α // RefW prims D oa}

instance : Monad (RefM prims D) where
  pure a := ⟨pure a, refW_pure prims D a⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, refW_bind prims D _ _ x.2 fun a => (f a).2⟩

instance : LawfulMonad (RefM prims D) := LawfulMonad.mk'
  (id_map := fun x => Subtype.ext (by
    change (x.1 >>= fun b => pure (id b)) = x.1
    simp))
  (pure_bind := fun x f => Subtype.ext (by
    change (pure x >>= fun b => (f b).1) = (f x).1
    simp))
  (bind_assoc := fun x f g => Subtype.ext (by
    change ((x.1 >>= fun b => (f b).1) >>= fun c => (g c).1) =
      x.1 >>= fun b => ((f b).1 >>= fun c => (g c).1)
    simp))

/-- The signing hash calls as single queries of `H`, in `RefM`. -/
def refHash : Tsig.Hash C (RefM prims D) where
  lanes input := ⟨roLanes prims input, refW_map prims D _ _ (refW_hashQuery prims D _)⟩
  prf seed x := ⟨roPrf prims seed x, refW_map prims D _ _ (refW_hashQuery prims D _)⟩
  mask key x message J :=
    ⟨roMask prims key x message J, refW_map prims D _ _ (refW_hashQuery prims D _)⟩

theorem mapHash_refHash :
    mapHash (fun {β : Type} (x : RefM prims D β) => x.1) (refHash prims D) = roTsig prims := rfl

theorem refW_topTree (publicParam : PublicParam) (seeds : C.Term → Seed) :
    RefW prims D (Tsig.topTree (roTsig prims) publicParam seeds) := by
  rw [← mapHash_refHash prims D, ← ThresholdLeanXmss.Reduction.MapMonad.topTree_map_monad
    (m := RefM prims D) (fun x => x.1) (fun _ => rfl) (fun _ _ => rfl)]
  exact (Tsig.topTree (refHash prims D) publicParam seeds).2

theorem refW_topLeaves (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    RefW prims D (topLeaves (roTsig prims) publicParam chainEnds) := by
  rw [← mapHash_refHash prims D, ← ThresholdLeanXmss.Dkg.topLeaves_map_monad
    (m := RefM prims D) (fun x => x.1) (fun _ => rfl) (fun _ _ => rfl)]
  exact (topLeaves (refHash prims D) publicParam chainEnds).2

theorem refW_bottomTree (publicParam : PublicParam) (seeds : C.Term → Seed) (top : Tsig.TopTree)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    RefW prims D (Tsig.bottomTree (roTsig prims) publicParam seeds top b) := by
  rw [← mapHash_refHash prims D, ← ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad
    (m := RefM prims D) (fun x => x.1) (fun _ => rfl) (fun _ _ => rfl)]
  exact (Tsig.bottomTree (refHash prims D) publicParam seeds top b).2

/-- The reference of `wrongOutput`, the tree of the dealer on the seeds and the parameter of the
game, as single queries of `H`.
It is irreducible, so that the elaborator does not unfold a hypothesis on its runs. -/
@[irreducible] def monitorReference (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    OracleComp (RoSpec hs C) (Option TreeOutput) := do
  let seeds := gameSeeds D keys
  let publicParam := gameParam D keys
  let top ← Tsig.topTree (roTsig prims) publicParam seeds
  match tree with
  | .top => (fun leaves => some (TreeOutput.top top leaves)) <$>
      topLeaves (roTsig prims) publicParam top.chainEnds
  | .bottom b => (fun bottom => bottom.map TreeOutput.bottom) <$>
      Tsig.bottomTree (roTsig prims) publicParam seeds top b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing hash of `prims` is the lift of the single queries of `H`. -/
theorem hash_toHash_eq :
    prims.hash.toHash = mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      liftComp oa (LocalSpec hs C)) (roTsig prims) := by
  have hl : prims.hash.toHash.lanes = fun input => liftComp (roLanes prims input) (LocalSpec hs C) :=
    funext (liftStreams_lanes prims)
  have hp : prims.hash.toHash.prf = fun seed x => liftComp (roPrf prims seed x) (LocalSpec hs C) :=
    funext fun seed => funext (liftStreams_prf prims seed)
  have hm : prims.hash.toHash.mask = fun key x message J =>
      liftComp (roMask prims key x message J) (LocalSpec hs C) :=
    funext fun key => funext fun x => funext fun message => funext (liftStreams_mask prims key x message)
  cases hh : prims.hash.toHash with
  | mk lanes prf mask =>
    rw [hh] at hl hp hm
    subst hl hp hm
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem wrongOutput_eq (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    wrongOutput prims.hash.toHash D keys tree outputs = (do
      let reference ← liftComp (monitorReference prims D keys tree) (LocalSpec hs C)
      pure (decide (∃ i, i ∉ D.1 ∧ (outputs i).isSome ∧ outputs i ≠ reference))) := by
  have mp : ∀ {β : Type} (b : β),
      liftComp (pure b : OracleComp (RoSpec hs C) β) (LocalSpec hs C) = pure b :=
    fun b => liftComp_pure _ _
  have mb : ∀ {β γ : Type} (x : OracleComp (RoSpec hs C) β) (f : β → OracleComp (RoSpec hs C) γ),
      liftComp (x >>= f) (LocalSpec hs C) =
        liftComp x (LocalSpec hs C) >>= fun b => liftComp (f b) (LocalSpec hs C) :=
    fun x f => liftComp_bind _ _ _
  unfold monitorReference wrongOutput
  rw [hash_toHash_eq prims]
  dsimp only
  rw [← ThresholdLeanXmss.Reduction.MapMonad.topTree_map_monad
    (fun oa => liftComp oa (LocalSpec hs C)) mp mb, liftComp_bind, bind_assoc]
  refine bind_congr fun top => ?_
  cases tree with
  | top =>
    rw [← ThresholdLeanXmss.Dkg.topLeaves_map_monad (fun oa => liftComp oa (LocalSpec hs C)) mp mb]
    simp
  | bottom b =>
    dsimp only
    rw [← ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad
      (fun oa => liftComp oa (LocalSpec hs C)) mp mb]
    simp

theorem refW_monitorReference (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    RefW prims D (monitorReference prims D keys tree) := by
  unfold monitorReference
  refine refW_bind prims D _ _ (refW_topTree prims D _ _) fun top => ?_
  rcases tree with _ | b
  · exact refW_map prims D _ _ (refW_topLeaves prims D _ _)
  · exact refW_map prims D _ _ (refW_bottomTree prims D _ _ _ _)

/-- A run of a computation of `H` from a cache that agrees with a good `h` has the value with `H`
fixed to `h`, so a property of all outcomes holds for this value. -/
theorem refW_forall {α : Type} {oa : OracleComp (RoSpec hs C) α} (hW : RefW prims D oa)
    (s : StreamState hs C) (h : (t : ι) → hs.Range t) (hg : Good prims h) (ha : Agrees h s.1)
    (P : α → Prop)
    (hP : ∀ z ∈ support ((simulateQ (streamWorld prims D)
      (free (liftComp oa (LocalSpec hs C)))).run s), P z.1) :
    P (ThresholdLeanXmssSecurity.D prims h oa) := by
  obtain ⟨z, hz, hzv, -⟩ := hW.2 s h hg ha
  rw [← hzv]
  exact hP z hz

end Reference

/-! ## The hop -/

section Hop

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (prims : Primitives hs C)
    (budget : StartBudget)

/-- An outcome of a computation and a test of its value in a world, from its two parts. -/
theorem mem_support_run_test {ι : Type} {spec : OracleSpec ι} {σ α β : Type} (impl : QueryImpl spec
    (StateT σ ProbComp))
    (A : OracleComp spec α) (B : α → OracleComp spec β) (s : σ) (ω : (α × β) × σ)
    (hω : ω ∈ support ((simulateQ impl (do let r ← A; let b ← B r; pure (r, b))).run s)) :
    ∃ y ∈ support ((simulateQ impl A).run s), ∃ w ∈ support ((simulateQ impl (B y.1)).run y.2),
      ω = ((y.1, w.1), w.2) := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hω
  obtain ⟨y, hy, w, hw, rfl⟩ := hω
  exact ⟨y, hy, w, hw, rfl⟩

end Hop

end GhostMonitor

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Tprf (StateMap)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.MpcCells

attribute [local instance] Classical.propDecidable

section Cache

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] (prims : Primitives hs C)

/-- The cell is an input of the table of `prims`. -/
def MpcCell (t : ι) : Prop := (prims.fixed t).isSome

/-- The hash cache without its cells on the inputs of the table. -/
def cleanCache (c : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if MpcCell prims t then none else c t

/-- The world with a clean hash cache. -/
def cleanWorld (w : StreamState hs C) : StreamState hs C := (cleanCache prims w.1, w.2)

omit [DecidableEq ι] in
theorem cleanCache_of_not {c : hs.QueryCache} {t : ι} (ht : ¬ MpcCell prims t) :
    cleanCache prims c t = c t := by
  simp [cleanCache, ht]

omit [DecidableEq ι] in
theorem cleanCache_ne_none {c : hs.QueryCache} {t : ι} (h : cleanCache prims c t ≠ none) :
    c t ≠ none := by
  by_cases ht : MpcCell prims t
  · simp [cleanCache, ht] at h
  · rwa [cleanCache_of_not prims ht] at h

theorem cleanCache_cacheQuery {c : hs.QueryCache} {t : ι} (ht : ¬ MpcCell prims t)
    (u : hs.Range t) : cleanCache prims (c.cacheQuery t u) = (cleanCache prims c).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases htt : t' = t
  · subst htt
    rw [cleanCache_of_not prims ht, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ htt]
    by_cases hm : MpcCell prims t'
    · simp [cleanCache, hm]
    · rw [cleanCache_of_not prims hm, cleanCache_of_not prims hm, QueryCache.cacheQuery_of_ne _ _ htt]

omit [DecidableEq ι] in
theorem noMpc_cleanCache (c : hs.QueryCache) : NoMpc prims (cleanCache prims c) := fun t ht => by
  simp [cleanCache, show MpcCell prims t from ht]

omit [DecidableEq ι] in
/-- A setup cell is no input of the table, so the cells of a domain of setup queries stay. -/
theorem splitRegionCache_cleanCache (P : SetupQuery C → Prop) (c : hs.QueryCache) :
    splitRegionCache prims P (cleanCache prims c) = splitRegionCache prims P c := by
  refine QueryCache.ext fun t => ?_
  simp only [splitRegionCache, QueryCache.ofFn_apply]
  split_ifs with ht
  · refine cleanCache_of_not prims ?_
    obtain ⟨q, -, rfl⟩ := ht
    simp [MpcCell, prims.fixed_setupCell q]
  · rfl

end Cache

/-! ## One call of the stream world -/

section World

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- `H` from the clean cache is `H` from the cache with its final cache cleaned. -/
theorem hashAnswer_stateMap (q : ι) :
    StateMap (cleanCache prims) (prims.hashAnswer q) (prims.hashAnswer q) := by
  intro g
  by_cases hm : MpcCell prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hm
    simp [hashAnswer_of_isFixed prims hu]
  · rw [hashAnswer_of_not_isFixed prims hm]
    have hc := cleanCache_of_not prims (c := g) hm
    cases hg : g q with
    | some v =>
      simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hg,
        QueryImpl.withCaching_run_some _ (hc.trans hg), map_pure, Prod.map_apply, id]
    | none =>
      simp only [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hg,
        QueryImpl.withCaching_run_none _ (hc.trans hg), Functor.map_map, Prod.map_apply, id,
        cleanCache_cacheQuery prims hm]

theorem localAnswer_stateMap (t : (LocalSpec hs C).Domain) :
    StateMap (cleanCache prims) (prims.localAnswer t) (prims.localAnswer t) := by
  rcases t with n | u | x
  · intro g
    simp [Primitives.localAnswer, unifFwdImpl]
  · exact hashAnswer_stateMap prims u
  · change StateMap _ (prims.prgAnswer x) (prims.prgAnswer x)
    simp only [Primitives.prgAnswer]
    exact (hashAnswer_stateMap prims _).bind fun d => StateMap.pure _

omit [∀ t, SampleableType (hs.Range t)] in
theorem programAnswer_stateMap (x : (ProgramSpec (RoSpec hs C)).Domain) :
    StateMap (cleanCache prims) (prims.programAnswer x) (prims.programAnswer x) := by
  rcases x with ⟨t | _, u⟩
  · intro g
    by_cases hm : MpcCell prims t
    · have hm' : (prims.fixed t).isSome = true := hm
      simp [Primitives.programAnswer, Dkg.programAnswer, hm']
    · have hn : (prims.fixed t).isSome = false := by simpa [MpcCell] using hm
      have hc := cleanCache_of_not prims (c := g) hm
      cases hg : g t with
      | some v => simp [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, hn, hc, hg]
      | none => simp [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, hn, hc, hg,
          cleanCache_cacheQuery prims hm]
  · intro g
    simp [Primitives.programAnswer]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onHash_stateMap {α : Type} {m : StateT hs.QueryCache ProbComp α}
    (h : StateMap (cleanCache prims) m m) :
    StateMap (cleanWorld (C := C) prims) (onHash m) (onHash m) := by
  intro st
  simp only [onHash, StateT.run_mk, cleanWorld]
  rw [h st.1]
  simp only [Functor.map_map]
  rfl

/-- Each call of `streamWorld` from the clean world is the call from the world with its final
world cleaned. -/
theorem streamWorld_stateMap (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain) :
    StateMap (cleanWorld prims) (streamWorld prims D t) (streamWorld prims D t) := by
  rcases t with ((t | p) | (u | q | x))
  · exact onHash_stateMap prims (localAnswer_stateMap prims t)
  · exact onHash_stateMap prims (programAnswer_stateMap prims p)
  · exact onHash_stateMap prims (localAnswer_stateMap prims _)
  · exact onHash_stateMap prims (localAnswer_stateMap prims _)
  · show StateMap _ (if Hidden D x.1.1 then _ else _) (if Hidden D x.1.1 then _ else _)
    split_ifs
    · intro st
      simp [cleanWorld, Functor.map_map]
    · exact onHash_stateMap prims (localAnswer_stateMap prims _)

/-- Each computation in `streamWorld` from the clean world is the computation from the world
with its final world cleaned. -/
theorem streamWorld_run_clean (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (world : StreamState hs C) :
    (simulateQ (streamWorld prims D) oa).run (cleanWorld prims world) =
      Prod.map id (cleanWorld prims) <$> (simulateQ (streamWorld prims D) oa).run world :=
  ThresholdLeanXmss.Tprf.StateMap.simulateQ (streamWorld_stateMap prims D) oa world

end World

/-! ## The events and the readiness -/

section Events

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] (prims : Primitives hs C)

omit [DecidableEq ι] in
theorem domainCollision_cleanCache (P : SetupQuery C → Prop) (c : hs.QueryCache) :
    DomainCollision prims P (cleanCache prims c) ↔ DomainCollision prims P c := by
  rw [DomainCollision, DomainCollision, splitRegionCache_cleanCache]

omit [DecidableEq ι] in
theorem splitHash_cleanCache (c : hs.QueryCache) :
    DomainCollision prims SplitHashDomain (cleanCache prims c) ↔
      DomainCollision prims SplitHashDomain c :=
  domainCollision_cleanCache prims _ c

omit [DecidableEq ι] in
/-- The global events read no cell on an input of the table. -/
theorem globalEvent_cleanWorld (w : StreamState hs C) :
    GlobalEvent prims (cleanWorld prims w) ↔ GlobalEvent prims w := by
  simp only [GlobalEvent, cleanWorld]
  rw [domainCollision_cleanCache, domainCollision_cleanCache, domainCollision_cleanCache,
    splitHash_cleanCache]

variable [∀ t, SampleableType (hs.Range t)]

private theorem forall_support_cleanWorld {α : Type} (D : C.Coalition)
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (world : StreamState hs C) (P : α → Prop)
    (hP : ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run world), P z.1) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run (cleanWorld prims world)), P z.1 := by
  rw [streamWorld_run_clean, support_map, Set.forall_mem_image]
  exact hP

/-- The clean world of a ready start is ready. -/
theorem runReady_cleanWorld (budget : StartBudget) (D : C.Coalition) {σ : Type}
    {s : RealState C σ} {world : StreamState hs C} (ready : RunReady prims budget D s world) :
    RunReady prims budget D s (cleanWorld prims world) := by
  obtain ⟨hseeds, htop, hsplit, ⟨seen, keys, hsound, hseen, hkeys⟩, ⟨salts, hsalts, hcard⟩,
    hhidden⟩ := ready
  refine ⟨hseeds, ?_, ?_, ⟨seen, keys, ⟨?_, ?_⟩, hseen, hkeys⟩, ⟨salts, ?_, hcard⟩, hhidden⟩
  · intro i hi held hheld
    exact forall_support_cleanWorld prims D _ world (fun z : Tsig.TopTree × Vector Digest (2 ^ LAYER_HEIGHT) =>
        held = ⟨z.2, z.1.root⟩)
      (htop i hi held hheld)
  · show SplitCacheBound (splitRegionCache prims SplitHashDomain (cleanCache prims world.1))
      budget.split
    rw [splitRegionCache_cleanCache]
    exact hsplit
  · exact fun tag label bits hL h => hsound.1 tag label bits hL (cleanCache_ne_none prims h)
  · exact fun key idx h => hsound.2 key idx (cleanCache_ne_none prims h)
  · exact fun salt h hd => hsalts salt h (cleanCache_ne_none prims hd)

end Events

/-! ## The runs and the hop -/

section Run

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

theorem streamTreeRun_clean (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (world : StreamState hs C) :
    (streamTreeRun prims K circuits settings D net tree s).run (cleanWorld prims world) =
      Prod.map id (cleanWorld prims) <$>
        (streamTreeRun prims K circuits settings D net tree s).run world :=
  streamWorld_run_clean prims D _ world

end Run

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.MpcCells

end

end
