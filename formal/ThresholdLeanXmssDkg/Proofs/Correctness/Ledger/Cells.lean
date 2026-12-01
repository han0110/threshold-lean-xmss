module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Sound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Budgets

/-!
# The honest cells of one ceremony by class

`NewWithin c start cache k` states that the new cells of class `c` lie in a set of at most `k`
inputs. One phase adds at most `fuel * step + ∑ j, budget j` such cells. The module gives the
honest budgets of one ceremony and of its prefix, and the ledgers at the end of each.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open FirstCounts DigestBudgets
open GameCount (CellIn)

attribute [local instance] Classical.propDecidable

/-! ## The new cells of a class -/

section NewCells

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The cells of class `c` of `cache` that are not cells of `start` lie in a set of at most `k`
inputs. -/
def NewWithin (c : HashClass) (start cache : hs.QueryCache) (k : ℕ) : Prop :=
  ∃ cells : Finset ι, cells.card ≤ k ∧
    ∀ x, CellIn prims c x → cache x ≠ none → start x ≠ none ∨ x ∈ cells

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NewWithin.mono {c : HashClass} {start cache : hs.QueryCache} {k l : ℕ}
    (h : NewWithin prims c start cache k) (hkl : k ≤ l) : NewWithin prims c start cache l := by
  obtain ⟨cells, hcard, hcover⟩ := h
  exact ⟨cells, hcard.trans hkl, hcover⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem newWithin_refl (c : HashClass) (cache : hs.QueryCache) : NewWithin prims c cache cache 0 :=
  ⟨∅, le_rfl, fun _ _ h => Or.inl h⟩

/-- One call of `streamWorld` adds at most one new cell of class `c`, and only for a call of
`Adds c`. -/
theorem streamWorld_newWithin (c : HashClass) (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (start : hs.QueryCache) (w : StreamState hs C) (k : ℕ) (hw : NewWithin prims c start w.1 k) :
    ∀ z ∈ support ((streamWorld prims D t).run w),
      NewWithin prims c start z.2.1 (k + if Adds prims c t then 1 else 0) := by
  intro z hz
  obtain ⟨key, hkey⟩ := streamWorld_cells prims c D t w z hz
  obtain ⟨cells, hcard, hcover⟩ := hw
  split_ifs with ht
  · refine ⟨insert key cells, (Finset.card_insert_le _ _).trans (by omega), fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨_, rfl⟩
    · exact (hcover x hx h).imp_right Finset.mem_insert_of_mem
    · exact Or.inr (Finset.mem_insert_self _ _)
  · refine ⟨cells, by omega, fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨h, _⟩
    · exact hcover x hx h
    · exact absurd h ht

/-- A computation of the world with at most `n` calls of `Adds c` adds at most `n` new cells of
class `c` under `streamWorld`. -/
theorem simulateQ_newWithin (c : HashClass) (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ n, IsQueryBoundP oa (Adds prims c) n → ∀ (start : hs.QueryCache) w k, NewWithin prims c start w.1 k →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run w), NewWithin prims c start z.2.1 (k + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ start w k hw z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hw.mono (Nat.le_add_right _ _)
  | query_bind t f ih =>
    intro n hn start w k hw z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine (ih y.1 _ (hn.2 y.1) start y.2 _ (streamWorld_newWithin prims c D t start w k hw y hy) z hz).mono ?_
    split_ifs with ht
    · have := hn.1.resolve_left (not_not.2 ht)
      omega
    · omega

end NewCells

/-! ## The calls of a class in one phase -/

section Phase

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase on the real network makes at most `fuel * step` calls of the adversary and the sum of
the honest budgets of class `c` of calls of `Adds c`. -/
theorem executePhase_adds (c : HashClass) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step fuel : ℕ) (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step)
    (st : net.State) {α : Type} (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (hp : ∀ j, j ∉ D.1 → ClassBound prims c (program j) (budget j)) :
    IsQueryBoundP (executePhase worldRoles D net fuel st program) (Adds prims c)
      (fuel * step + ∑ j, budget j) :=
  isQueryBoundP_add (fun _ h => adds_or prims c h) _ _ _
    (ownAdds_executePhase prims c D net step (fun s m => (hround s m).of_imp fun _ h =>
      counted_of_inClass prims h) fuel st program)
    (executePhase_bound prims c D net fuel st program budget hp)

/-- The count of one phase. From each world, a phase in `streamWorld` adds at most `fuel * step`
cells of the adversary and the sum of the honest budgets of new cells of class `c`. -/
theorem phase_newWithin (c : HashClass) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step fuel : ℕ) (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step)
    (st : net.State) {α : Type} (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (hp : ∀ j, j ∉ D.1 → ClassBound prims c (program j) (budget j))
    (w : StreamState hs C) :
    ∀ r ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net fuel st program)).run w),
      NewWithin prims c w.1 r.2.1 (fuel * step + ∑ j, budget j) := by
  intro r hr
  have h := simulateQ_newWithin prims c D _ _
    (executePhase_adds prims c D net step fuel hround st program budget hp) w.1 w 0
    (newWithin_refl prims c w.1) r hr
  rwa [Nat.zero_add] at h

end Phase

/-! ## The honest budgets of one ceremony and of its prefix -/

section Budgets

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  {c : HashClass}

attribute [local instance] inhabitedField

/-- The class `c` is not a class of the PRSS randomness, of the coins, of the PRF or of the
setup. -/
def BatchClass (c : HashClass) : Prop := c ≠ .stream ∧ c ≠ .challenge ∧ c ≠ .signing ∧ c ≠ .prssSetup

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The program of one ceremony makes the calls of its batches. -/
theorem ceremonyProgram_bound (hc : BatchClass c) (i : C.Party) {σ : Type} (s : CeremonyStart C σ) :
    ClassBound prims c (ceremonyProgram prims K circuits settings i s)
      ((chunks settings.batchSize s.jobs).length * (digestCost C c + copyCost C c)) := by
  unfold ceremonyProgram
  rcases s.keys i with _ | keys
  · exact ClassBound.failure.mono (Nat.zero_le _)
  · have e : (fun ctx (_ : ℕ) (_ : List Job) => realRunBuildingBlocks (G := RealSpec) prims.hash K ctx
        settings.mode) = fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode := by
      funext ctx _ _
      exact (realRunBuildingBlocks_withLanes K ctx settings.mode).symm
    have e' : ceremonyRun (G := RealSpec) prims.hash K circuits settings =
        ceremonyRun (signHash prims) K circuits settings :=
      (ceremonyRun_withLanes K circuits settings).symm
    dsimp only
    rw [e, e']
    refine (ClassBound.bind (m := 0)
      (ceremonyRun_bound prims K circuits settings hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 i keys s.jobs s.counters)
      fun p => ?_).mono (Nat.add_zero _).le
    rcases p with ⟨_ | outputs, st⟩
    · exact ClassBound.failure
    · exact ClassBound.pure _

/-- A program that stops at a check makes at most `n` local calls in class `c` before its stop or
end. -/
def PausedBound {α : Type} (x : Paused prims.hash K α) (n : ℕ) : Prop := ClassBound prims c x.run n

/-- A program on the counters that stops at a check makes at most `n` local calls in class `c` from
each counter pair. -/
def CutBound {α : Type} (x : CutM prims.hash K α) (n : ℕ) : Prop :=
  ∀ st, PausedBound prims K (c := c) (x.run st) n

variable {prims K}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem PausedBound.bind {α β : Type} {x : Paused prims.hash K α} {f : α → Paused prims.hash K β}
    {n m : ℕ} (hx : PausedBound prims K (c := c) x n) (hf : ∀ a, PausedBound prims K (c := c) (f a) m) :
    PausedBound prims K (c := c) (x >>= f) (n + m) := by
  unfold PausedBound
  rw [Paused.run_bind]
  refine ClassBound.bind hx fun o => ?_
  rcases o with a | ⟨point, rest⟩
  · exact hf a
  · exact (ClassBound.pure _).mono (Nat.zero_le _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.mono {α : Type} {x : CutM prims.hash K α} {n m : ℕ} (h : CutBound prims K (c := c) x n)
    (hnm : n ≤ m) : CutBound prims K (c := c) x m := fun st => ClassBound.mono (h st) hnm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.pure {α : Type} (a : α) : CutBound prims K (c := c) (pure a : CutM prims.hash K α) 0 :=
  fun _ => ClassBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.bind {α β : Type} {x : CutM prims.hash K α} {f : α → CutM prims.hash K β} {n m : ℕ}
    (hx : CutBound prims K (c := c) x n) (hf : ∀ a, CutBound prims K (c := c) (f a) m) :
    CutBound prims K (c := c) (x >>= f) (n + m) := fun st => by
  rw [StateT.run_bind]
  exact PausedBound.bind (hx st) fun a => hf a.1 a.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.zero_bind {α β : Type} {x : CutM prims.hash K α} {f : α → CutM prims.hash K β} {n : ℕ}
    (hx : CutBound prims K (c := c) x 0) (hf : ∀ a, CutBound prims K (c := c) (f a) n) :
    CutBound prims K (c := c) (x >>= f) n :=
  (CutBound.bind hx hf).mono (Nat.zero_add _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.bind_zero {α β : Type} {x : CutM prims.hash K α} {f : α → CutM prims.hash K β} {n : ℕ}
    (hx : CutBound prims K (c := c) x n) (hf : ∀ a, CutBound prims K (c := c) (f a) 0) :
    CutBound prims K (c := c) (x >>= f) n :=
  (CutBound.bind hx hf).mono (Nat.add_zero _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.get : CutBound prims K (c := c) (get : CutM prims.hash K (ℕ × ℕ)) 0 :=
  fun _ => ClassBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.set (s : ℕ × ℕ) : CutBound prims K (c := c) (set s : CutM prims.hash K PUnit) 0 :=
  fun _ => ClassBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.lift {α : Type} {y : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α} {n : ℕ}
    (h : StateBound prims c y n) : CutBound prims K (c := c) (CutM.lift y) n := fun st => by
  unfold PausedBound
  rw [CutM.lift_run]
  unfold Paused.lift ClassBound
  rw [OptionT.run_map]
  exact (isQueryBoundP_map_iff _ _ _).2 (h st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.stop (point : CheckPoint C) :
    CutBound prims K (c := c) (StateT.lift (Paused.stop point) : CutM prims.hash K (RunState C)) 0 :=
  fun st => by
    change PausedBound prims K (c := c)
      (Paused.stop point >>= fun a => (Pure.pure (a, st) : Paused prims.hash K _)) (0 + 0)
    exact PausedBound.bind (ClassBound.pure _) fun a => ClassBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutBound.mapM {α β : Type} (f : α → CutM prims.hash K β) (n : ℕ)
    (hf : ∀ a, CutBound prims K (c := c) (f a) n) :
    ∀ xs : List α, CutBound prims K (c := c) (xs.mapM f) (xs.length * n)
  | [] => by simpa using CutBound.pure (prims := prims) (K := K) (c := c) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a).bind fun b => (CutBound.mapM f n hf xs).bind fun bs =>
        CutBound.pure (prims := prims) (K := K) (c := c) (b :: bs)

variable (prims K)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The real batch on the hash of `prims` is the real batch on `signHash prims`. -/
theorem realBatch_signHash (mode : ReshareMode) :
    realBatch (signHash prims) K circuits mode = realBatch prims.hash K circuits mode := by
  funext ctx parameter js
  simp only [realBatch, inputShares_withLanes, realRunBuildingBlocks_withLanes]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A full real batch makes the digest calls of one comparison and the copy calls of one
`OpenRep`. -/
theorem realBatch_bound (hc : BatchClass c) (ctx : Context C) (parameter : PublicParam) (js : List Job) :
    StateBound prims c (realBatch prims.hash K circuits settings.mode ctx parameter js)
      (digestCost C c + copyCost C c) := by
  rw [← realBatch_signHash]
  unfold realBatch
  refine StateBound.zero_bind prims StateBound.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine StateBound.zero_bind prims (StateBound.lift_zero prims ((ClassBound.mapM _ 0
    (fun job => inputShares_bound prims ctx hc.2.2.1 job) _).mono (by simp))) fun inputs => ?_
  refine StateBound.bind_zero' prims (StateBound.lift (runJobs_bound prims K ctx hc.1 hc.2.1 _ _ _ _))
    fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact StateBound.bind_zero prims (StateBound.set _) fun _ => StateBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The cut batch makes no digest call, and at most the copy calls of one `OpenRep` after its
stop. -/
theorem cutBatch_bound (hstream : c ≠ .stream) (hsig : c ≠ .signing) (ctx : Context C)
    (parameter : PublicParam) (js : List Job) :
    CutBound prims K (c := c) (cutBatch prims.hash K circuits settings ctx parameter js)
      (digestCost C c + copyCost C c) := by
  unfold cutBatch
  refine CutBound.zero_bind CutBound.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  have hin : ∀ job, ClassBound prims c (inputShares prims.hash ctx job :
      PartyM (RoSpec hs C) C E RealSpec _) 0 := fun job => by
    have h := inputShares_bound (E := E) prims ctx hsig job
    rwa [inputShares_withLanes] at h
  refine CutBound.zero_bind (CutBound.lift (StateBound.lift_zero prims ((ClassBound.mapM _ 0
    hin _).mono (by simp)))) fun inputs => ?_
  have hhead := runJobsHead_bound prims K ctx hstream settings.mode
    (js.map (circuits parameter ·.kind)) inputs
  rw [realRunBuildingBlocks_withLanes] at hhead
  refine CutBound.zero_bind (CutBound.lift (StateBound.lift_zero prims (hhead _))) fun head => ?_
  rcases head with ⟨head, state⟩
  refine CutBound.zero_bind (CutBound.stop _) fun after => ?_
  have ho := openRep_bound (c := c) prims K ctx head.2.1 head.2.2.1
  rw [openRep_withLanes] at ho
  have hout : StateBound prims c ((realRunBuildingBlocks prims.hash K ctx settings.mode).output head.2.1
      head.2.2.1 : RunM (RoSpec hs C) C E RealSpec _) (copyCost C c) :=
    StateBound.lift ho
  exact (CutBound.bind (CutBound.lift (StateBound.lift (σ := ℕ × ℕ) (hout after))) fun r =>
    CutBound.zero_bind (CutBound.set _) fun _ => CutBound.pure _).mono (n := copyCost C c + 0) (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- One ceremony that stops at the check of the batch with the tag `k` makes at most the calls of
its batches. -/
theorem cutRun_bound (hc : BatchClass c) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    CutBound prims K (c := c) (cutRun prims.hash K circuits settings k i keys jobs)
      ((chunks settings.batchSize jobs).length * (digestCost C c + copyCost C c)) := by
  unfold cutRun batched
  refine CutBound.zero_bind (CutBound.lift (StateBound.lift_zero prims (prssSetup_bound prims hc.2.2.2 i)))
    fun prss => ?_
  refine CutBound.bind_zero (CutBound.mapM _ _ (fun js => ?_) _) fun _ => CutBound.pure _
  refine CutBound.zero_bind CutBound.get fun p => ?_
  rcases p with ⟨_, tag⟩
  dsimp only
  split_ifs
  · exact cutBatch_bound prims K circuits settings hc.1 hc.2.2.1 _ _ _
  · exact CutBound.lift (realBatch_bound prims K circuits settings hc _ _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The program of one operator in the prefix of one ceremony up to the check of batch `k` makes at
most the calls of the batches of the ceremony. -/
theorem cutCeremony_bound (hc : BatchClass c) (k : ℕ) (i : C.Party) {σ : Type} (s : CeremonyStart C σ) :
    ClassBound prims c (cutCeremony prims K circuits settings k i s)
      ((chunks settings.batchSize s.jobs).length * (digestCost C c + copyCost C c)) := by
  unfold cutCeremony
  rcases s.keys i with _ | keys
  · exact ClassBound.failure.mono (Nat.zero_le _)
  · exact cutRun_bound prims K circuits settings hc _ i keys s.jobs s.counters

end Budgets

/-! ## The ledgers of the history, digest and salt cells -/

section Ledgers

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The class `digest` is a class of the batches. -/
theorem batchClass_digest : BatchClass .digest := ⟨nofun, nofun, nofun, nofun⟩

/-- The honest budget of the class `digest` of `batches` batches over all operators. -/
theorem sum_digestBudget (batches : ℕ) :
    ∑ _j : C.Party, batches * (digestCost C .digest + copyCost C .digest) = batches * termHashes C := by
  have hterms : C.terms.length = termCount C := by
    simp [Committee.terms, termCount, Fintype.card_finset_len]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [digestCost, copyCost, ↓reduceIte, reduceCtorEq, Nat.add_zero, hterms]
  unfold termHashes
  ring

omit [∀ t, SampleableType (hs.Range t)] in
/-- The history and digest cells of a cache are its new cells of class `digest` and the cells of
the start. -/
theorem splitCacheBound_of_newWithin {start cache : hs.QueryCache} {n m : ℕ}
    (h0 : SplitCacheBound (splitRegionCache prims SplitHashDomain start) n)
    (h : NewWithin prims .digest start cache m) :
    SplitCacheBound (splitRegionCache prims SplitHashDomain cache) (n + m) := by
  obtain ⟨S, hS, hcover⟩ := h0
  obtain ⟨cells, hcells, hnew⟩ := h
  refine ⟨S ∪ cells, (Finset.card_union_le _ _).trans (by omega), fun q hq => ?_⟩
  simp only [splitRegionCache, QueryCache.ofFn_apply] at hq
  split_ifs at hq with hP
  · have hcell : CellIn prims .digest q := by
      obtain ⟨q', hq', rfl⟩ := hP
      exact Or.inl ⟨q', rfl, by cases q' <;> simp_all [SplitHashDomain, queryClass]⟩
    rcases hnew q hcell hq with h | h
    · exact Finset.mem_union_left _ (hcover q (by simp [splitRegionCache, hP, h]))
    · exact Finset.mem_union_right _ h
  · exact absurd rfl hq

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem saltOf_digest (salt : List Bit) (x : Seed) :
    ThresholdLeanXmssSecurity.DkgCorrectnessProof.FirstCounts.saltOf prims (prims.setupCell (.digest salt x)) = salt := by
  have h : ∃ salt' x', prims.setupCell (.digest salt' x') = prims.setupCell (.digest salt x) :=
    ⟨salt, x, rfl⟩
  unfold ThresholdLeanXmssSecurity.DkgCorrectnessProof.FirstCounts.saltOf
  split
  · rename_i h'
    obtain ⟨x', hx'⟩ := h'.choose_spec
    have heq := prims.setupCell_injective hx'
    simp only [SetupQuery.digest.injEq] at heq
    exact heq.1
  · exact absurd h ‹_›

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The digest salts of a cache are the salts of its new cells of class `digest` and the salts of
the start. -/
theorem digestSalts_of_newWithin {start cache : hs.QueryCache} {salts : Finset (List Bit)} {m : ℕ}
    (h0 : DigestSaltsCovered prims start salts) (h : NewWithin prims .digest start cache m) :
    ∃ salts' : Finset (List Bit), DigestSaltsCovered prims cache salts' ∧ salts'.card ≤ salts.card + m := by
  obtain ⟨cells, hcells, hnew⟩ := h
  refine ⟨salts ∪ cells.image (ThresholdLeanXmssSecurity.DkgCorrectnessProof.FirstCounts.saltOf prims), fun salt d hd => ?_, (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le.trans hcells) _)⟩
  rcases hnew (prims.setupCell (.digest salt d)) (Or.inl ⟨_, rfl, rfl⟩) hd with h | h
  · exact Finset.mem_union_left _ (h0 salt d h)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, saltOf_digest prims salt d⟩)

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [Fintype E] [DecidableEq E] in
/-- The new history and digest cells of one ceremony, `rounds * step` of the adversary and
`batches * termHashes C` of the honest operators. -/
theorem ceremony_newWithin (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step rounds : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step)
    (c : CeremonyStart C net.State) (world : StreamState hs C) :
    ∀ r ∈ support ((ceremonyPhase prims K circuits settings D net rounds c).run world),
      NewWithin prims .digest world.1 r.2.1
        (rounds * step + (chunks settings.batchSize c.jobs).length * termHashes C) := by
  intro r hr
  have h := phase_newWithin prims .digest D net step rounds hround c.adversary _ _
    (fun j _ => ceremonyProgram_bound prims K circuits settings batchClass_digest j c) world r hr
  rwa [sum_digestBudget] at h

omit [Fintype E] [DecidableEq E] in
/-- The new history and digest cells of the prefix of one ceremony up to the check of batch `k`, in
a phase of `rounds` rounds. -/
theorem prefix_newWithin (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step rounds k : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step)
    (c : CeremonyStart C net.State) (world : StreamState hs C) :
    ∀ z ∈ support ((ceremonyPrefix prims K circuits settings D net rounds k c).run world),
      NewWithin prims .digest world.1 z.2.1
        (rounds * step + (chunks settings.batchSize c.jobs).length * termHashes C) := by
  intro z hz
  have h := phase_newWithin prims .digest D net step rounds hround c.adversary _ _
    (fun j _ => cutCeremony_bound prims K circuits settings batchClass_digest k j c) world z hz
  rwa [sum_digestBudget] at h

omit [Fintype E] [DecidableEq E] in
/-- `LedgerSplit`. -/
theorem ledgerSplit : LedgerSplit prims K circuits settings := by
  intro D net step rounds hround n c world hstart r hr
  rw [Nat.add_assoc]
  exact splitCacheBound_of_newWithin prims hstart
    (ceremony_newWithin prims K circuits settings D net step rounds hround c world r hr)

omit [Fintype E] [DecidableEq E] in
/-- `LedgerSalts`. -/
theorem ledgerSalts : LedgerSalts prims K circuits settings := by
  intro D net step rounds hround n c world ⟨salts, hcover, hcard⟩ r hr
  obtain ⟨salts', h, hcard'⟩ := digestSalts_of_newWithin prims hcover
    (ceremony_newWithin prims K circuits settings D net step rounds hround c world r hr)
  exact ⟨salts', h, hcard'.trans (by omega)⟩

omit [Fintype E] [DecidableEq E] in
/-- The ledger of the history and digest cells at the end of the prefix of one ceremony up to the
check of batch `k`, in a phase of `rounds` rounds. -/
theorem prefixSplit (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step rounds k : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) (n : ℕ)
    (c : CeremonyStart C net.State) (world : StreamState hs C)
    (hstart : SplitCacheBound (splitRegionCache prims SplitHashDomain world.1) n) :
    ∀ z ∈ support ((ceremonyPrefix prims K circuits settings D net rounds k c).run world),
      SplitCacheBound (splitRegionCache prims SplitHashDomain z.2.1)
        (n + rounds * step + (chunks settings.batchSize c.jobs).length * termHashes C) := by
  intro z hz
  rw [Nat.add_assoc]
  exact splitCacheBound_of_newWithin prims hstart
    (prefix_newWithin prims K circuits settings D net step rounds k hround c world z hz)

omit [Fintype E] [DecidableEq E] in
/-- The ledger of the digest salts at the end of the prefix of one ceremony up to the check of batch
`k`, in a phase of `rounds` rounds. -/
theorem prefixSalts (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step rounds k : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) (n : ℕ)
    (c : CeremonyStart C net.State) (world : StreamState hs C)
    (hstart : ∃ salts : Finset (List Bit), DigestSaltsCovered prims world.1 salts ∧ salts.card ≤ n) :
    ∀ z ∈ support ((ceremonyPrefix prims K circuits settings D net rounds k c).run world),
      ∃ salts : Finset (List Bit), DigestSaltsCovered prims z.2.1 salts ∧
        salts.card ≤ n + rounds * step + (chunks settings.batchSize c.jobs).length * termHashes C := by
  intro z hz
  obtain ⟨salts, hcover, hcard⟩ := hstart
  obtain ⟨salts', h, hcard'⟩ := digestSalts_of_newWithin prims hcover
    (prefix_newWithin prims K circuits settings D net step rounds k hround c world z hz)
  exact ⟨salts', h, hcard'.trans (by omega)⟩

end Ledgers

/-! ## The ledger of the coin keys at the end of a prefix -/

section PrefixSound

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

/-- The flows of a program on the counters that stops at a check, from each counter pair. -/
def CutFlows {α : Type} (x : CutM prims.hash K α) (n : ℕ) : Prop := ∀ st, Flows prims ((x.run st).run) n

variable {prims K}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutFlows.mono {α : Type} {x : CutM prims.hash K α} {n m : ℕ} (h : CutFlows prims K x n)
    (hnm : n ≤ m) : CutFlows prims K x m :=
  fun st => (h st).mono prims hnm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutFlows.of_cutBound {α : Type} {x : CutM prims.hash K α} (h : CutBound prims K (c := .challenge) x 0) :
    CutFlows prims K x 0 :=
  fun st => Flows.of_classBound prims (h st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutFlows.bind {α β : Type} {x : CutM prims.hash K α} {f : α → CutM prims.hash K β} {n m : ℕ}
    (hx : CutFlows prims K x n) (hf : ∀ a, CutFlows prims K (f a) m) :
    CutFlows prims K (x >>= f) (n + m) := fun st => by
  rw [StateT.run_bind, Paused.run_bind]
  refine Flows.bind prims (hx st) fun o _ => ?_
  rcases o with a | ⟨point, rest⟩
  · exact hf a.1 a.2
  · exact (Flows.of_classBound prims (ClassBound.pure _)).mono prims (Nat.zero_le _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutFlows.lift {α : Type} {y : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α} {n : ℕ}
    (h : SFlows prims y n) : CutFlows prims K (CutM.lift y) n := fun st => by
  rw [CutM.lift_run]
  show Flows prims (Sum.inl <$> y.run st) n
  rw [map_eq_bind_pure_comp]
  exact (Flows.bind prims (m := 0) (h st) fun a _ => Flows.of_classBound prims (ClassBound.pure _)).mono prims
    (Nat.add_zero _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem CutFlows.mapM {α β : Type} (f : α → CutM prims.hash K β) (n : ℕ) :
    ∀ xs : List α, (∀ a ∈ xs, CutFlows prims K (f a) n) → CutFlows prims K (xs.mapM f) (xs.length * n)
  | [], _ => by
    simpa using CutFlows.of_cutBound (CutBound.pure (prims := prims) (K := K) (c := .challenge) ([] : List β))
  | a :: xs, hf => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a (List.mem_cons_self ..)).bind fun b => (CutFlows.mapM f n xs fun a' ha' =>
        hf a' (List.mem_cons_of_mem _ ha')).bind fun bs =>
          CutFlows.of_cutBound (CutBound.pure (prims := prims) (K := K) (c := .challenge) (b :: bs))

variable (prims K)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- One ceremony that stops at the check of the batch with the tag `k` makes at most `batchCoins`
coin calls for each batch. -/
theorem cutFlows_cutRun (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (hadm : AdmissibleJobs circuits settings jobs) :
    CutFlows prims K (cutRun prims.hash K circuits settings k i keys jobs)
      ((chunks settings.batchSize jobs).length * batchCoins circuits settings) := by
  unfold cutRun batched
  refine (CutFlows.bind (n := 0) (CutFlows.of_cutBound (CutBound.lift (StateBound.lift_zero prims
    (prssSetup_bound (c := .challenge) prims nofun i)))) fun prss => ?_).mono (Nat.zero_add _).le
  refine (CutFlows.bind (m := 0) (CutFlows.mapM _ _ _ fun js hjs => ?_)
    fun _ => CutFlows.of_cutBound (CutBound.pure _)).mono (Nat.add_zero _).le
  refine (CutFlows.bind (n := 0) (CutFlows.of_cutBound CutBound.get) fun p => ?_).mono (Nat.zero_add _).le
  rcases p with ⟨_, tag⟩
  dsimp only
  split_ifs
  · exact (CutFlows.of_cutBound ((cutBatch_bound prims K circuits settings (c := .challenge) nofun nofun
      _ _ _).mono (by simp [digestCost, copyCost]))).mono (Nat.zero_le _)
  · rw [← realBatch_signHash]
    exact CutFlows.lift (sflows_realBatch prims K circuits settings _ _ js _
      (hadm keys.publicParam js hjs).2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The coin calls of the program of one honest operator in the prefix of one ceremony up to the
check of batch `k`. -/
theorem flows_cutCeremony (k : ℕ) (i : C.Party) {σ : Type} (s : CeremonyStart C σ)
    (hadm : AdmissibleJobs circuits settings s.jobs) :
    Flows prims (cutCeremony prims K circuits settings k i s)
      ((chunks settings.batchSize s.jobs).length * batchCoins circuits settings) := by
  unfold cutCeremony
  rcases s.keys i with _ | keys
  · exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
  · exact cutFlows_cutRun prims K circuits settings _ i keys s.jobs hadm s.counters

omit [Fintype E] [DecidableEq E] in
/-- The ledger of the coin inputs and of the expansion keys at the end of the prefix of one ceremony
of admissible jobs up to the check of batch `k`, in a phase of `rounds` rounds. -/
theorem prefixSound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step rounds k : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) (coins keys : ℕ)
    (c : CeremonyStart C net.State) (world : StreamState hs C) (hadm : AdmissibleJobs circuits settings c.jobs)
    (hstart : ∃ (seen : Finset ι) (expansionKeys : Finset Seed), SoundCache prims 0 world.1 seen expansionKeys ∧
      seen.card ≤ coins ∧ expansionKeys.card ≤ keys) :
    ∀ z ∈ support ((ceremonyPrefix prims K circuits settings D net rounds k c).run world),
      ∃ (seen : Finset ι) (expansionKeys : Finset Seed), SoundCache prims 0 z.2.1 seen expansionKeys ∧
        seen.card ≤ coins + rounds * step + coinKeysOf circuits settings C (chunks settings.batchSize c.jobs).length ∧
        expansionKeys.card ≤ keys + coinKeysOf circuits settings C (chunks settings.batchSize c.jobs).length := by
  intro z hz
  obtain ⟨seen, ekeys, hseen0, hseen, hkeys⟩ := hstart
  obtain ⟨seen', keys', h', hc', hk'⟩ := phase_soundCache prims D net step rounds hround c.adversary _ _
    (fun j _ => flows_cutCeremony prims K circuits settings k j c hadm) world seen ekeys hseen0 z hz
  rw [sum_batchCoins] at hc' hk'
  exact ⟨seen', keys', h', by omega, by omega⟩

end PrefixSound

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
