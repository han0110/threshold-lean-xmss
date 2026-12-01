module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Statements
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutWalk
public import ThresholdLeanXmssDkg.Proofs.Correctness.OpeningReach

/-!
# The round count of a prefix of one ceremony

`prefixRounds` is the number of rounds of one ceremony up to the start of the check of batch `k`.
The program that stops at that check takes exactly `prefixRounds` rounds on each path with no
abort.
The recorded ceremony splits into its prefix, the record of the start and the check, the rest.
The twins with the suffix `At` take the place `early` of the opening record.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

/-! ## Timed programs with a premise on the support -/

section Timed

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {κ : Type} {G : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mem_support_liftBind_of {α : Type} (t : (PartySpec (RoSpec hs C) C E G).Domain)
    (f : (PartySpec (RoSpec hs C) C E G).Range t → OracleComp (PartySpec (RoSpec hs C) C E G) α)
        (r : (PartySpec (RoSpec hs C) C E G).Range t) (a : α)
    (h : a ∈ support (f r)) : a ∈ support (PFunctor.FreeM.liftBind t f : OracleComp (PartySpec
        (RoSpec hs C) C E G) α) := by
  change a ∈ support (OracleComp.lift (OracleSpec.query (spec := PartySpec
      (RoSpec hs C) C E G) t) >>= f)
  rw [mem_support_bind_iff]
  exact ⟨r, by simp, h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `Timed.bind` with a premise on the continuation only for the outputs in the support. -/
theorem _root_.ThresholdLeanXmssSecurity.Timed.bind_of_support {α β : Type} {m n : ℕ}
    {p : PartyM (RoSpec hs C) C E G α} {k : α → PartyM (RoSpec hs C) C E G β}
    (hp : Timed m p.run) (hk : ∀ a, some a ∈ support p.run → Timed n (k a).run) : Timed (m + n)
        (p >>= k).run := by
  simp only [OptionT.run_bind, Option.elimM]
  change Timed (m + n) (p.run >>= fun a => a.elim (pure none) (fun a => (k a).run))
  generalize p.run = oa at hp hk ⊢
  induction hp with
  | abort m => simpa only [pure_bind, Option.elim_none] using Timed.abort (α := β) (m + n)
  | done a => simpa only [pure_bind, Option.elim_some, Nat.zero_add] using hk a (by simp)
  | queryLocal m q f _ ih =>
    exact Timed.queryLocal (m + n) q _ fun r => ih r fun a ha => hk a (mem_support_liftBind_of
        (.inl (.inl q)) f r _ ha)
  | round m out f _ ih =>
    rw [Nat.add_right_comm m 1 n]
    exact Timed.round (m + n) out _ fun r => ih r fun a ha => hk a (mem_support_liftBind_of (.inl
        (.inr out)) f r _ ha)
  | call m input f _ ih =>
    rw [Nat.add_right_comm m 1 n]
    exact Timed.call (m + n) input _ fun r => ih r fun a ha => hk a (mem_support_liftBind_of
        (.inr input) f r _ ha)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem _root_.ThresholdLeanXmssSecurity.Timed.of_eq {α : Type} {m n : ℕ}
    {p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α)} (h : Timed m p)
    (hmn : m = n) : Timed n p := hmn ▸ h

end Timed

/-! ## The rounds of a prefix -/

section Rounds

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The rounds of the head of a batch of the circuits `cs`, namely its AND layers and `Rerand`. -/
def headRounds (mode : ReshareMode) (cs : List Circuit) : ℕ := depth cs * mode.rounds + 1

/-- The rounds of the batches `l` up to the start of the check of batch `j`.
For `j` at least the length of `l`, it is the rounds of all the batches. -/
def stopRounds (parameter : PublicParam) (l : List (List Job)) (j : ℕ) : ℕ :=
  ((l.take j).map fun batch => CheckTiming.exactBatchRounds settings.mode (batch.map
      (circuits parameter ·.kind))).sum +
    match l[j]? with
    | some batch => headRounds settings.mode (batch.map (circuits parameter ·.kind))
    | none => 0

/-- The rounds of one ceremony of `jobs` under `parameter` up to the start of the check of batch
`k`.
For `k` at least the number of the batches, it is the whole ceremony. -/
def prefixRounds (parameter : PublicParam) (jobs : List Job) (k : ℕ) : ℕ :=
  setupRounds + stopRounds circuits settings parameter (chunks settings.batchSize jobs) k

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
theorem stopRounds_cons_zero (parameter : PublicParam) (b : List Job) (l : List (List Job)) :
    stopRounds circuits settings parameter (b :: l) 0 =
      headRounds settings.mode (b.map (circuits parameter ·.kind)) := by
  simp [stopRounds]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
theorem stopRounds_cons_succ (parameter : PublicParam) (b : List Job) (l : List (List Job))
    (j : ℕ) :
    stopRounds circuits settings parameter (b :: l) (j + 1) =
      CheckTiming.exactBatchRounds settings.mode (b.map (circuits parameter ·.kind)) +
        stopRounds circuits settings parameter l j := by
  simp only [stopRounds, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem?_cons_succ]
  omega

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
theorem stopRounds_nil (parameter : PublicParam) (j : ℕ) : stopRounds circuits settings
    parameter [] j = 0 := by
  simp [stopRounds]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
theorem headRounds_le (mode : ReshareMode) (cs : List Circuit) :
    headRounds mode cs ≤ CheckTiming.exactBatchRounds mode cs := by
  unfold headRounds CheckTiming.exactBatchRounds
  omega

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
theorem stopRounds_le (parameter : PublicParam) :
    ∀ (l : List (List Job)) (j : ℕ), stopRounds circuits settings parameter l j ≤
      (l.map fun batch => CheckTiming.exactBatchRounds settings.mode (batch.map
          (circuits parameter ·.kind))).sum
  | [], j => by simp [stopRounds_nil]
  | b :: l, 0 => by
    rw [stopRounds_cons_zero, List.map_cons, List.sum_cons]
    exact (headRounds_le _ _).trans (Nat.le_add_right _ _)
  | b :: l, j + 1 => by
    rw [stopRounds_cons_succ, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (stopRounds_le parameter l j) _

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
/-- A prefix has at most the rounds of the whole ceremony. -/
theorem prefixRounds_le (parameter : PublicParam) (jobs : List Job) (k : ℕ) :
    prefixRounds circuits settings parameter jobs k ≤ CheckTiming.ceremonyRounds circuits settings
        parameter jobs :=
  Nat.add_le_add_left (stopRounds_le circuits settings parameter _ k) _

end Rounds

/-! ## The timing of the program that stops at a check -/

section Cut

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head of a batch takes its AND layers and `Rerand`. -/
theorem runTimed_runJobsHead (ctx : Context C) (mode : ReshareMode) (cs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    RunTimed (headRounds mode cs) (runJobsHead K (realRunBuildingBlocks
        (G := RealSpec) prims.hash K ctx mode) cs inputs) := by
  rw [runJobsHead_eq, headRounds]
  have hlayer : ∀ p l, RunTimed mode.rounds (layerBody K (realRunBuildingBlocks
      (G := RealSpec) prims.hash K ctx mode) cs p l) :=
    fun p l => by
      rw [layerBody_apply]
      exact (RunTimed.bind (runTimed_realMult prims.hash K ctx mode _ _ _) fun _ => runTimed_pure _).of_eq
          (Nat.add_zero _)
  have hfold := RunTimed.foldlM _ hlayer (List.range (depth cs)) (inputs, [])
  rw [List.length_range] at hfold
  exact hfold.bind fun p => (RunTimed.bind (runTimed_realRerand prims.hash K ctx mode _ _) fun _ =>
      runTimed_pure _).of_eq
    (Nat.add_zero _)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The batch that stops takes its head, and then it stops. -/
theorem timed_cutBatch (ctx : Context C) (parameter : PublicParam) (js : List Job)
    (st : ℕ × ℕ) :
    Timed (headRounds settings.mode (js.map (circuits parameter ·.kind)))
      ((cutBatch prims.hash K circuits settings ctx parameter js).run st).run.run := by
  unfold cutBatch
  simp only [StateT.run_bind, StateT.run_get, CutM.lift_run, StateT.run_lift, Paused.run_bind,
    Paused.lift, Paused.stop, map_bind, map_pure, pure_bind, bind_assoc]
  exact ((timed_inputShares prims.hash ctx js).bind fun inputs => ((runTimed_runJobsHead prims K ctx settings.mode _
      inputs _).bind
    fun _ => timed_pure _).of_eq (Nat.add_zero _)).of_eq (Nat.zero_add _)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rounds of a sequence of programs that stop at a check.
A stop of the first program ends the sequence at once, so the second program must take no round
after a stop in the support. -/
theorem timed_cutM_bind {α β : Type} {x : CutM prims.hash K α} {f : α → CutM prims.hash K β} {st : ℕ × ℕ} {m n : ℕ}
    (hx : Timed m (x.run st).run.run)
    (hf : ∀ a, some (.inl a) ∈ support (x.run st).run.run → Timed n ((f a.1).run a.2).run.run)
    (hstop : ∀ point rest, some (.inr (point, rest)) ∈ support (x.run st).run.run → n = 0) :
    Timed (m + n) ((x >>= f).run st).run.run := by
  rw [StateT.run_bind, Paused.run_bind]
  refine Timed.bind_of_support hx fun o ho => ?_
  rcases o with a | ⟨point, rest⟩
  · exact hf a ho
  · rw [hstop point rest ho]
    exact timed_pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem timed_cutM_pure {α : Type} (a : α) (st : ℕ × ℕ) : Timed 0
    ((pure a : CutM prims.hash K α).run st).run.run :=
  timed_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The batches of a ceremony that stops at the tag `k`, from the tag `st.2 ≤ k`, take the rounds up
to the start of the check of the batch at the tag `k`. -/
theorem timed_cutBatches_mapM (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C) :
    ∀ (l : List (List Job)) (st : ℕ × ℕ), st.2 ≤ k →
      Timed (stopRounds circuits settings keys.publicParam l (k - st.2))
        ((l.mapM fun js => (do
          let (_, tag) ← get
          if tag = k then cutBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam js
          else CutM.lift (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam js) :
              CutM prims.hash K _)).run st).run.run
  | [], st, _ => by
    rw [stopRounds_nil, List.mapM_nil]
    exact timed_cutM_pure prims K _ st
  | b :: l, st, hk => by
    rw [List.mapM_cons]
    by_cases ht : st.2 = k
    · subst ht
      have hb : ((do
          let (_, tag) ← get
          if tag = st.2 then cutBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam b
          else CutM.lift (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam b) :
              CutM prims.hash K _).run st) =
          (cutBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam b).run st := by
        simp only [StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
      rw [Nat.sub_self, stopRounds_cons_zero, ← Nat.add_zero (headRounds _ _)]
      refine timed_cutM_bind prims K ?_ (fun a ha => ?_) fun _ _ _ => rfl
      · rw [hb]
        exact timed_cutBatch prims K circuits settings ⟨i, keys, prss⟩ keys.publicParam b st
      · rw [hb] at ha
        exact absurd ((cutWalk_cutBatch K circuits settings prims i keys prss b st _ ha).1 a rfl) id
    · have hlt : st.2 < k := lt_of_le_of_ne hk ht
      have hb : ((do
          let (_, tag) ← get
          if tag = k then cutBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam b
          else CutM.lift (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam b) :
              CutM prims.hash K _).run st) =
          (CutM.lift (hash := prims.hash) (K := K) (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam
              b)).run st := by
        simp only [StateT.run_bind, StateT.run_get, pure_bind, ht, ↓reduceIte]
      have hw := cutWalk_lift (hash := prims.hash) (K := K) (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩
          keys.publicParam b)
        (fun _ _ => False)
      rw [show k - st.2 = (k - (st.2 + 1)) + 1 by omega, stopRounds_cons_succ]
      refine timed_cutM_bind prims K ?_ (fun a ha => ?_) fun point rest ho => ?_
      · rw [hb, CutM.lift_run]
        exact Timed.map _ (CheckTiming.runTimed_realBatch_exact prims.hash K circuits settings.mode _
            keys.publicParam b st)
      · rw [hb] at ha
        have hr := realBatch_support K circuits settings prims _ keys.publicParam b st a
            ((hw st _ ha).1 a rfl)
        rw [← Nat.add_zero (stopRounds _ _ _ _ _)]
        refine timed_cutM_bind prims K ?_ (fun xs _ => timed_cutM_pure prims K _ _) fun _ _ _ => rfl
        have h := timed_cutBatches_mapM k i keys prss l a.2 (by rw [hr]; exact hlt)
        rw [hr] at h ⊢
        exact h
      · rw [hb] at ho
        exact ((hw st _ ho).2 point rest rfl).elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony that stops at the tag `k`, from the tag `st.2 ≤ k`, takes its PRSS setup and the
rounds of its batches up to the start of the check of the batch at the tag `k`. -/
theorem timed_cutRun (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) (st : ℕ × ℕ)
    (hk : st.2 ≤ k) :
    Timed (setupRounds + stopRounds circuits settings keys.publicParam
        (chunks settings.batchSize jobs) (k - st.2))
      ((cutRun prims.hash K circuits settings k i keys jobs).run st).run.run := by
  rw [SetupCut.cutRun_eq]
  have hw := cutWalk_lift (hash := prims.hash) (K := K) (StateT.lift (prssSetup (E := E) (G := RealSpec) prims.hash i) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (PrssKeys C)) (fun _ _ => False)
  refine timed_cutM_bind prims K ?_ (fun a ha => ?_) fun point rest ho =>
      ((hw st _ ho).2 point rest rfl).elim
  · rw [CutM.lift_run]
    exact Timed.map _ (RunTimed.lift (timed_prssSetup prims.hash i) st)
  · have hst := lift_counters (prssSetup prims.hash i) st a ((hw st _ ha).1 a rfl)
    unfold SetupCut.cutBatches batched
    rw [← Nat.add_zero (stopRounds _ _ _ _ _), hst]
    exact timed_cutM_bind prims K (timed_cutBatches_mapM prims K circuits settings k i keys a.1 _ st hk)
      (fun _ _ => timed_cutM_pure prims K _ _) fun _ _ _ => rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The round count of a prefix.
The program of an operator that stops at the check of batch `k` of one ceremony takes exactly
`prefixRounds` rounds under the parameter `parameter` of its keys, on each path with no abort.
For `k` at least the number of the batches, it is the whole ceremony. -/
theorem timed_cutCeremony (k : ℕ) (i : C.Party) {σ : Type} (c : CeremonyStart C σ)
    (parameter : PublicParam)
    (hparameter : ∀ keys, c.keys i = some keys → keys.publicParam = parameter) :
    Timed (prefixRounds circuits settings parameter c.jobs k)
        (cutCeremony prims K circuits settings k i c).run := by
  unfold cutCeremony
  cases hkeys : c.keys i with
  | none => exact timed_failure _
  | some keys =>
    have h := timed_cutRun prims K circuits settings (c.counters.2 + k) i keys c.jobs c.counters
        (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left, hparameter keys hkeys] at h
    exact h

end Cut

/-! ## The recorded ceremony as a prefix and a rest -/

section Recorded

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The head of a recorded batch, namely its input sharings, its AND layers and `Rerand`.
It gives the start of the check of the batch and the tag of its counters.
The code is the code of `recBatch`. -/
def recHead (ctx : Context C) (parameter : PublicParam) (jobs : List Job) :
    StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (BatchStart C × ℕ) := do
  let (label, k) ← get
  let cs := jobs.map (circuits parameter ·.kind)
  let B := realRunBuildingBlocks (G := RealSpec) prims.hash K ctx settings.mode
  let inputs ← RecM.liftS (StateT.lift (jobs.mapM (inputShares prims.hash ctx)))
  let (zs, s1) ← RecM.liftS (StateT.lift ((recLayers K B cs inputs
      (depth cs)).run ⟨fun _ => [], label, k⟩))
  let (v', s2) ← RecM.liftS (StateT.lift ((B.rerand (outputShares K cs
    (layerPrefix K B.mode cs inputs zs (depth cs)).1) (outputsOf cs).length).run s1))
  pure (⟨B.mode, jobs, parameter, cs, inputs, zs, v', ctx, s2⟩, k)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem recBatchAt_eq_head (early : Bool) (ctx : Context C) (parameter : PublicParam)
    (jobs : List Job) :
    recBatchAt prims.hash K circuits settings early ctx parameter jobs =
      recHead prims K circuits settings ctx parameter jobs >>= fun h => recCheckOpenWith prims.hash K early h.1
          h.2 := by
  unfold recBatchAt recHead
  simp only [bind_assoc, pure_bind]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem recBatch_eq_head (ctx : Context C) (parameter : PublicParam) (jobs : List Job) :
    recBatch prims.hash K circuits settings ctx parameter jobs =
      recHead prims K circuits settings ctx parameter jobs >>= fun h => recCheckOpen prims.hash K h.1 h.2 :=
  recBatchAt_eq_head prims K circuits settings false ctx parameter jobs

/-- The recorded ceremony up to the start of the check of batch `k`.
It gives the outputs of the batches before `k` and the start of the check of batch `k` with its
tag. -/
def recPrefix (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (PrssKeys C × List (Option (List (List Bit))) ×
        (BatchStart C × ℕ)) := do
  let prss ← RecM.liftS (StateT.lift (prssSetup prims.hash i))
  let outs ← ((chunks settings.batchSize jobs).take k).mapM
    (recBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam)
  let head ← recHead prims K circuits settings ⟨i, keys, prss⟩ keys.publicParam
      ((chunks settings.batchSize jobs).getD k [])
  pure (prss, outs, head)

/-- `recPrefix` with the record of the opening at its place for `early`. -/
def recPrefixAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (PrssKeys C × List (Option (List (List Bit))) ×
        (BatchStart C × ℕ)) := do
  let prss ← RecM.liftS (StateT.lift (prssSetup prims.hash i))
  let outs ← ((chunks settings.batchSize jobs).take k).mapM
    (recBatchAt prims.hash K circuits settings early ⟨i, keys, prss⟩ keys.publicParam)
  let head ← recHead prims K circuits settings ⟨i, keys, prss⟩ keys.publicParam
      ((chunks settings.batchSize jobs).getD k [])
  pure (prss, outs, head)

/-- `recRest` with the record of the opening at its place for `early`. -/
def recRestAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (d : PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) :
    StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (Option (List (List Bit))) := do
  let x ← recCheckOpenWith prims.hash K early d.2.2.1 d.2.2.2
  let xs ← ((chunks settings.batchSize jobs).drop (k + 1)).mapM
    (recBatchAt prims.hash K circuits settings early ⟨i, keys, d.1⟩ keys.publicParam)
  pure ((d.2.1 ++ x :: xs).foldlM (fun acc batch => batch.map (acc ++ ·)) [])

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The recorded ceremony is its prefix up to the start of the check of batch `k` and then its rest,
at both places of the opening record. -/
theorem recRunAt_eq_prefix (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job)
    (hk : k < (chunks settings.batchSize jobs).length) :
    recRunAt prims.hash K circuits settings early i keys jobs =
      recPrefixAt prims K circuits settings early k i keys jobs >>= recRestAt prims K circuits settings early k
          i keys jobs := by
  have hsplit : chunks settings.batchSize jobs = (chunks settings.batchSize jobs).take k ++
      (chunks settings.batchSize jobs).getD k [] :: (chunks settings.batchSize jobs).drop
          (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  unfold recRunAt recPrefixAt recRestAt batched
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun prss => ?_
  conv_lhs => rw [hsplit]
  rw [List.mapM_append, List.mapM_cons]
  simp only [bind_assoc, pure_bind, recBatchAt_eq_head]

end Recorded

/-! ## The starts in the leaves of a recorded program -/

section Starts

open RecordedOpening

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {α β : Type}

/-- Each leaf of a recorded program holds at most `n` starts in its record. -/
def LeafStarts (n : ℕ) (p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec)
    (Option α × Record C E)) : Prop :=
  ∀ x ∈ support p, (startsOf x.2).length ≤ n

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_recBind {m n : ℕ} {x : RecM (RoSpec hs C) C E α} {f : α → RecM (RoSpec hs C) C E β}
    (hx : LeafStarts m x.run.run)
    (hf : ∀ a, LeafStarts n (f a).run.run) : LeafStarts (m + n) (x >>= f).run.run := by
  intro z hz
  rw [run_recBind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rcases y with ⟨_ | a, w⟩
  · simp only [recCont, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact (hx _ hy).trans (Nat.le_add_right _ _)
  · simp only [recCont, support_map, Set.mem_image] at hz
    obtain ⟨y', hy', rfl⟩ := hz
    rw [length_startsOf_append]
    exact Nat.add_le_add (hx _ hy) (hf a _ hy')

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_lift (p : PartyM (RoSpec hs C) C E RealSpec α) : LeafStarts 0
    (RecM.lift p).run.run := by
  intro z hz
  rw [run_recLift, support_map] at hz
  obtain ⟨o, -, rfl⟩ := hz
  simp [startsOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_pure (a : α) : LeafStarts 0 (pure a : RecM (RoSpec hs C) C E α).run.run := by
  intro z hz
  rw [run_recPure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp [startsOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_record (events : List (RecEvent C E)) :
    LeafStarts (startsOf events).length (RecM.record (hs := RoSpec hs C) events).run.run := by
  intro z hz
  have h : (RecM.record events >>= fun u => (pure u : RecM (RoSpec hs C) C E PUnit)).run.run =
      (fun y => (y.1, events ++ y.2)) <$> (pure PUnit.unit : RecM (RoSpec hs C) C E PUnit).run.run :=
    run_recRecord_bind events pure
  rw [bind_pure] at h
  rw [h, run_recPure, map_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp [startsOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem LeafStarts.mono {m n : ℕ}
    {p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option α × Record C E)}
    (h : LeafStarts m p) (hmn : m ≤ n) : LeafStarts n p := fun x hx => (h x hx).trans hmn

variable {S : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_stateBind {m n : ℕ} {x : StateT S (RecM (RoSpec hs C) C E) α} {f : α → StateT S (RecM (RoSpec hs C) C E) β}
    (hx : ∀ st, LeafStarts m (x.run st).run.run) (hf : ∀ a st, LeafStarts n
        ((f a).run st).run.run) :
    ∀ st, LeafStarts (m + n) ((x >>= f).run st).run.run := fun st => by
  rw [StateT.run_bind]
  exact leafStarts_recBind (hx st) fun p => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_statePure (a : α) : ∀ st : S, LeafStarts 0 ((pure a : StateT S
    (RecM (RoSpec hs C) C E) α).run st).run.run :=
  fun st => by
    rw [StateT.run_pure]
    exact leafStarts_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_liftS (y : StateT S (PartyM (RoSpec hs C) C E RealSpec) α) :
    ∀ st, LeafStarts 0 ((RecM.liftS y).run st).run.run := fun _ => leafStarts_lift _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_stateLift {n : ℕ} (x : RecM (RoSpec hs C) C E α) (hx : LeafStarts n x.run.run) :
    ∀ st : S, LeafStarts n ((StateT.lift x : StateT S (RecM (RoSpec hs C) C E) α).run st).run.run := fun st => by
  rw [StateT.run_lift, ← Nat.add_zero n]
  exact leafStarts_recBind hx fun a => leafStarts_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_get : ∀ st : S, LeafStarts 0 ((get : StateT S
    (RecM (RoSpec hs C) C E) S).run st).run.run := fun st => by
  rw [StateT.run_get]
  exact leafStarts_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_set (t : S) : ∀ st : S, LeafStarts 0 ((set t : StateT S
    (RecM (RoSpec hs C) C E) PUnit).run st).run.run :=
  fun st => by
    rw [StateT.run_set]
    exact leafStarts_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_mapM {γ : Type} {n : ℕ} (f : γ → StateT S (RecM (RoSpec hs C) C E) α)
    (hf : ∀ a st, LeafStarts n ((f a).run st).run.run) :
    ∀ (l : List γ) (st : S), LeafStarts (l.length * n) ((l.mapM f).run st).run.run
  | [], st => by
    rw [List.mapM_nil, List.length_nil, Nat.zero_mul]
    exact leafStarts_statePure _ st
  | a :: l, st => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (l.length * n), ← Nat.add_zero
        (n + _),
      ← Nat.add_zero (l.length * n)]
    exact leafStarts_stateBind (hf a) (fun b => leafStarts_stateBind (leafStarts_mapM f hf l)
      fun bs => leafStarts_statePure _) st

end Starts

section StartsBatch

open RecordedOpening

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_recCheckOpenWith (early : Bool) (b : BatchStart C) (k : ℕ) :
    ∀ st, LeafStarts 1 ((recCheckOpenWith prims.hash K early b k).run st).run.run := by
  have hz : ∀ {γ δ : Type} {x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) γ} {f : γ → StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) δ}
      {n : ℕ},
      (∀ st, LeafStarts 0 (x.run st).run.run) → (∀ a st, LeafStarts n ((f a).run st).run.run) →
      ∀ st, LeafStarts n ((x >>= f).run st).run.run := fun hx hf st => by
    simpa only [Nat.zero_add] using leafStarts_stateBind hx hf st
  have hrec : ∀ e : RecEvent C E, (∀ b, e ≠ .start b) →
      ∀ st, LeafStarts 0 ((StateT.lift (RecM.record [e]) : StateT (ℕ × ℕ)
          (RecM (RoSpec hs C) C E) PUnit).run st).run.run := by
    intro e he st
    have h := leafStarts_stateLift (S := ℕ × ℕ) _ (leafStarts_record (hs := hs) (C := C) (E := E) [e]) st
    cases e with
    | start b' => exact absurd rfl (he b')
    | opened v inbox => simpa [startsOf] using h
    | output o => simpa [startsOf] using h
  have h1 := leafStarts_stateLift (S := ℕ × ℕ) _ (leafStarts_record (hs := hs) (C := C) (E := E) [.start b])
  simp only [startsOf, List.filterMap_cons, List.filterMap_nil, List.length_singleton] at h1
  cases early <;>
  simp only [recCheckOpenWith, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
  rw [← Nat.add_zero 1] <;>
  refine leafStarts_stateBind h1 fun _ => ?_ <;>
  refine hz (leafStarts_liftS _) fun _ => ?_
  · refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (hrec _ fun _ h => by cases h) fun _ => ?_
    refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (hrec _ fun _ h => by cases h) fun _ => ?_
    exact hz (leafStarts_set _) fun _ => leafStarts_statePure _
  · refine hz (hrec _ fun _ h => by cases h) fun _ => ?_
    refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (leafStarts_liftS _) fun _ => ?_
    refine hz (hrec _ fun _ h => by cases h) fun _ => ?_
    exact hz (leafStarts_set _) fun _ => leafStarts_statePure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_recHead (ctx : Context C) (parameter : PublicParam) (jobs : List Job) :
    ∀ st, LeafStarts 0 ((recHead prims K circuits settings ctx parameter jobs).run st).run.run := by
  have hz : ∀ {γ δ : Type} {x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) γ} {f : γ → StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) δ},
      (∀ st, LeafStarts 0 (x.run st).run.run) → (∀ a st, LeafStarts 0 ((f a).run st).run.run) →
      ∀ st, LeafStarts 0 ((x >>= f).run st).run.run := fun hx hf st => leafStarts_stateBind hx hf st
  unfold recHead
  refine hz leafStarts_get fun _ => ?_
  refine hz (leafStarts_liftS _) fun _ => ?_
  refine hz (leafStarts_liftS _) fun _ => ?_
  exact hz (leafStarts_liftS _) fun _ => leafStarts_statePure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem leafStarts_recBatchAt (early : Bool) (ctx : Context C) (parameter : PublicParam)
    (jobs : List Job) :
    ∀ st, LeafStarts 1 ((recBatchAt prims.hash K circuits settings early ctx parameter jobs).run
        st).run.run := by
  rw [recBatchAt_eq_head]
  intro st
  simpa only [Nat.zero_add] using leafStarts_stateBind (leafStarts_recHead prims K circuits settings ctx
      parameter jobs)
    (fun h => leafStarts_recCheckOpenWith prims K early h.1 h.2) st

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each outcome of the recorded prefix up to the start of the check of batch `k` holds at most `k`
starts, at both places of the opening record. -/
theorem leafStarts_recPrefixAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job)
    (st : ℕ × ℕ) : LeafStarts k ((recPrefixAt prims K circuits settings early k i keys jobs).run
        st).run.run := by
  unfold recPrefixAt
  refine LeafStarts.mono (m := 0 + (k + 0)) ?_ (by omega)
  refine leafStarts_stateBind (leafStarts_liftS _) (fun prss => ?_) st
  refine leafStarts_stateBind (fun st' => ?_) (fun outs => ?_)
  · refine (leafStarts_mapM _ (leafStarts_recBatchAt prims K circuits settings early ⟨i, keys, prss⟩
      keys.publicParam) _
      st').mono ?_
    rw [List.length_take, Nat.mul_one]
    exact Nat.min_le_left _ _
  · intro st'
    simpa only [Nat.zero_add] using leafStarts_stateBind (leafStarts_recHead prims K circuits settings _
        _ _)
      (fun h => leafStarts_statePure _) st'

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head of a recorded batch takes its AND layers and `Rerand`, and it records nothing. -/
theorem timedLog_recHead {γ : Type} (ctx : Context C) (parameter : PublicParam)
    (jobs : List Job)
    (f : BatchStart C × ℕ → γ) (st : ℕ × ℕ) :
    TimedLog (Stop 0) (Full 0 0) (headRounds settings.mode (jobs.map (circuits parameter ·.kind)))
      ((recHead prims K circuits settings ctx parameter jobs >>= fun h => pure
          (f h)).run st).run.run := by
  obtain ⟨label, k⟩ := st
  simp only [recHead, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, RecM.liftS,
      StateT.run_mk,
    bind_assoc, StateT.run_pure]
  rw [headRounds, ← Nat.zero_add (_ * _ + 1), ← Nat.add_zero (_ * _ + 1)]
  refine timedLog_lift_bind (timed_pair (timed_inputShares prims.hash ctx jobs) _) ⟨rfl, by simp [openingsOf]⟩
      fun p => ?_
  rw [Nat.add_assoc]
  refine timedLog_lift_bind (timed_pair (runTimed_recLayers prims.hash K ctx settings.mode _ _ _ _) _)
    ⟨rfl, by simp [openingsOf]⟩ fun p₁ => ?_
  rw [← Nat.add_zero 1]
  refine timedLog_lift_bind (timed_pair (runTimed_realRerand prims.hash K ctx settings.mode _ _ _) _)
    ⟨rfl, by simp [openingsOf]⟩ fun p₂ => ?_
  rw [run_recPure]
  exact TimedLog.done _ ⟨rfl, rfl, rfl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The recorded prefix up to the start of the check of batch `k` takes `prefixRounds` rounds, at
both places of the opening record.
An abort keeps at most `k` openings, and a result has `k` starts and `k` openings. -/
theorem timedLog_recPrefixAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job)
    (hk : k < (chunks settings.batchSize jobs).length) (st : ℕ × ℕ) :
    TimedLog (Stop k) (Full k k) (prefixRounds circuits settings keys.publicParam jobs k)
      ((recPrefixAt prims K circuits settings early k i keys jobs).run st).run.run := by
  have hlen : ((chunks settings.batchSize jobs).take k).length = k := by
    rw [List.length_take, Nat.min_eq_left hk.le]
  simp only [recPrefixAt, StateT.run_bind, RecM.liftS, StateT.run_mk, StateT.run_lift]
  unfold prefixRounds stopRounds
  rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  refine timedLog_lift_bind (timed_pair (timed_prssSetup prims.hash i) st) ⟨rfl, by simp [openingsOf]⟩ fun p
      => ?_
  have hb := timedLog_recBatchesAt prims.hash K circuits settings early ⟨i, keys, p.1⟩ keys.publicParam
    ((chunks settings.batchSize jobs).take k) p.2
  rw [hlen] at hb
  refine timedLog_recBind (a₂ := 0) (s₂ := 0) (o₂ := 0) hb (fun c => ?_) le_rfl (by omega)
      (by omega) (by omega)
  have h := timedLog_recHead prims K circuits settings ⟨i, keys, p.1⟩ keys.publicParam
      ((chunks settings.batchSize jobs)[k])
    (fun h => (p.1, c.1, h)) c.2
  rw [StateT.run_bind] at h
  exact h

end StartsBatch

/-! ## The recorded prefix and the cut -/

section PrefixCut

open RecordedOpening

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The start of the check at which an outcome of a program stops, with `some none` for an end with
no stop and `none` for an abort. -/
def cutStop {α : Type} (o : Option (CutOf hs C E α)) : Option (Option (CheckPoint C)) :=
  o.map fun r => r.elim (fun _ => none) fun pr => some pr.1

/-- The start of the check of a recorded start. -/
def pointOf (b : BatchStart C) : CheckPoint C :=
  ⟨b.ctx, batchTuples K b.mode b.circuits b.inputs b.zs b.v', b.state⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cutStop_bind {α β : Type} (x : Paused prims.hash K α) (f : α → Paused prims.hash K β) :
    cutStop <$> (x >>= f).run.run = x.run.run >>= fun o => match o with
      | none => pure none
      | some (.inl a) => cutStop <$> (f a).run.run
      | some (.inr pr) => pure (some (some pr.1)) := by
  rw [Paused.run_bind, OptionT.run_bind, Option.elimM, map_bind]
  refine bind_congr fun o => ?_
  rcases o with _ | a | pr
  · simp [cutStop]
  · rfl
  · simp [cutStop]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cutStop_lift {α : Type} (p : PartyM (RoSpec hs C) C E RealSpec α) :
    (Paused.lift (hash := prims.hash) (K := K) p).run.run = Option.map Sum.inl <$> p.run := by
  rw [Paused.lift, OptionT.run_map]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The batch that stops stops at the start of the check of the recorded head. -/
theorem cutStop_cutBatch {β : Type} (ctx : Context C) (parameter : PublicParam)
    (jobs : List Job)
    (f : Option (List (List Bit)) → CutM prims.hash K β) (st : ℕ × ℕ) :
    cutStop <$> ((cutBatch prims.hash K circuits settings ctx parameter jobs >>= f).run st).run.run =
      Option.map (fun h => some (pointOf K h.1.1)) <$>
        ((dropRecS (recHead prims K circuits settings ctx parameter jobs)).run st).run := by
  unfold cutBatch recHead
  simp only [bind_assoc, MonadHom.mmap_bind, MonadHom.mmap_pure, dropRecS_get, dropRecS_liftS]
  obtain ⟨label, k⟩ := st
  simp only [StateT.run_bind, StateT.run_get, pure_bind, CutM.lift_run, StateT.run_lift,
      Paused.run_bind,
    Paused.lift, Paused.stop, map_bind, map_pure, bind_assoc, StateT.run_pure, OptionT.run_bind,
    OptionT.run_pure, Option.elimM]
  refine bind_congr fun inputs => ?_
  rcases inputs with _ | inputs
  · simp [cutStop]
  simp only [Option.elim]
  rw [runJobsHead_eq, StateT.run_bind, foldlM_layerBody_eq, StateT.run_map]
  simp only [OptionT.run_bind, Option.elimM, map_bind, bind_map_left, bind_assoc]
  refine bind_congr fun z => ?_
  rcases z with _ | z
  · simp [cutStop]
  simp only [Option.elim, StateT.run_bind, StateT.run_pure, OptionT.run_bind, Option.elimM,
      bind_assoc, map_bind]
  refine bind_congr fun y => ?_
  rcases y with _ | y
  · simp [cutStop]
  · simp [cutStop, pointOf, batchTuples]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The batches of a ceremony that stops at the tag `k'`, from the tag `k' - pre.length`, stop at
the start of the check of the recorded head of the batch after `pre`. -/
theorem cutStop_batches {β : Type} (k' : ℕ) (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C)
    (js : List Job)
    (suf : List (List Job)) :
    ∀ (pre : List (List Job)) (st : ℕ × ℕ) (g : List (Option (List
        (List Bit))) → CutM prims.hash K β), st.2 + pre.length = k' →
      cutStop <$> (((pre ++ js :: suf).mapM (fun js => (do
          let (_, tag) ← get
          if tag = k' then cutBatch prims.hash K circuits settings ⟨i, keys, prss⟩ keys.publicParam js
          else CutM.lift (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩ keys.publicParam js) :
              CutM prims.hash K _)) >>= g).run
          st).run.run =
        Option.map (fun x => some (pointOf K x.1.2.1)) <$> ((pre.mapM
            (realBatch prims.hash K circuits settings.mode ⟨i, keys, prss⟩
          keys.publicParam) >>= fun outs => dropRecS (recHead prims K circuits settings ⟨i, keys, prss⟩
              keys.publicParam js) >>=
            fun h => pure (outs, h)).run st).run
  | [], ⟨label, t⟩, g, hk => by
    simp only [List.length_nil, Nat.add_zero] at hk
    subst hk
    rw [List.nil_append, List.mapM_cons]
    simp only [bind_assoc]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [ite_eq_left rfl, cutStop_cutBatch, List.mapM_nil, pure_bind, StateT.run_bind,
        OptionT.run_bind, Option.elimM,
      map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    rcases o with _ | o <;> rfl
  | b :: pre, ⟨label, t⟩, g, hk => by
    simp only [List.length_cons] at hk
    rw [List.cons_append, List.mapM_cons, List.mapM_cons]
    simp only [bind_assoc]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [ite_eq_right (by omega : t ≠ k'), StateT.run_bind, StateT.run_bind, CutM.lift_run,
        realBatch_run,
      cutStop_bind, cutStop_lift, bind_map_left]
    simp only [OptionT.run_bind, Option.elimM, bind_assoc, map_bind, OptionT.run_pure, pure_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | inputs
    · rfl
    simp only [Option.elim, bind_assoc, map_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | r
    · rfl
    have ih := cutStop_batches k' i keys prss js suf pre (r.2.label, t + 1)
      (fun x => g (some r.1 :: x)) (by simp only; omega)
    refine Eq.trans ?_ (ih.trans ?_)
    · rw [pure_bind]
      rfl
    have hmap : ∀ {δ : Type} (M : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (List (Option
        (List (List Bit)))))
        (R : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) δ) (a : Option (List (List Bit))),
        (do let x ← M; let h ← R; pure (a :: x, h)) =
          (fun y => (a :: y.1, y.2)) <$> (do let x ← M; let h ← R; pure (x, h)) := by
      intro δ M R a
      simp only [map_bind, map_pure]
    dsimp only
    rw [hmap, StateT.run_map, OptionT.run_map, Functor.map_map]
    congr 1
    funext a
    cases a <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The cut of one ceremony at check `k` stops at the start of the check of the recorded prefix.
With the records dropped and the rest of the cut program dropped, the two programs have the same
stops. -/
theorem cutStop_cutCeremony (k : ℕ) (i : C.Party) {σ : Type} (c : CeremonyStart C σ)
    (keys : Tsig.Keys C)
    (hkeys : c.keys i = some keys) (hk : k < (chunks settings.batchSize c.jobs).length) :
    cutStop <$> (cutCeremony prims K circuits settings k i c).run =
      Option.map (fun x => some (pointOf K x.1.2.2.1)) <$>
        ((dropRecS (recPrefix prims K circuits settings k i keys c.jobs)).run c.counters).run := by
  have hsplit : chunks settings.batchSize c.jobs = (chunks settings.batchSize c.jobs).take k ++
      (chunks settings.batchSize c.jobs).getD k [] :: (chunks settings.batchSize c.jobs).drop
          (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hlen : ((chunks settings.batchSize c.jobs).take k).length = k := by
    rw [List.length_take, Nat.min_eq_left hk.le]
  simp only [cutCeremony, hkeys]
  rw [SetupCut.cutRun_eq, StateT.run_bind, CutM.lift_run, cutStop_bind, cutStop_lift, bind_map_left]
  unfold recPrefix
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, dropRecS_liftS, monadHom_list_mapM,
      dropRecS_recBatch]
  rw [StateT.run_bind, StateT.run_lift]
  simp only [OptionT.run_bind, Option.elimM, bind_assoc, map_bind, OptionT.run_pure, pure_bind]
  refine bind_congr fun o => ?_
  rcases o with _ | prss
  · simp
  simp only [Option.elim]
  unfold SetupCut.cutBatches batched
  rw [hsplit]
  have h := cutStop_batches prims K circuits settings (c.counters.2 + k) i keys prss
    ((chunks settings.batchSize c.jobs).getD k []) ((chunks settings.batchSize c.jobs).drop (k + 1))
    ((chunks settings.batchSize c.jobs).take k) c.counters
    (fun outs => pure ((outs.foldlM (fun acc batch => batch.map (acc ++ ·)) []))) (by rw [hlen])
  refine h.trans ?_
  have hmap : ∀ {δ : Type} (M : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (List (Option
      (List (List Bit)))))
      (R : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) δ),
      (do let x ← M; let h ← R; pure (prss, x, h)) =
        (fun y => (prss, y.1, y.2)) <$> (do let x ← M; let h ← R; pure (x, h)) := by
    intro δ M R
    simp only [map_bind, map_pure]
  rw [← hsplit, hmap, StateT.run_map, OptionT.run_map, Functor.map_map]
  congr 1
  funext a
  cases a <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With its record dropped, the recorded prefix is the same program at both places of the opening
record. -/
theorem dropRecS_recPrefixAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job) :
    dropRecS (recPrefixAt prims K circuits settings early k i keys jobs) =
      dropRecS (recPrefix prims K circuits settings k i keys jobs) := by
  unfold recPrefixAt recPrefix
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, dropRecS_liftS, monadHom_list_mapM,
      dropRecS_recBatchAt,
    dropRecS_recBatch]

/-- `recFinish` with the record of the opening at its place for `early`. -/
def recFinishAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (p : (PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) × (ℕ × ℕ)) :
    RecM (RoSpec hs C) C E CeremonyResult :=
  (recRestAt prims K circuits settings early k i keys jobs p.1).run p.2 >>= fun q =>
    q.1.elim failure fun outputs => pure (outputs, q.2)

/-- `recCeremony` with the record of the opening at its place for `early`. -/
def recCeremonyAt (early : Bool) (i : C.Party) {σ : Type} (c : CeremonyStart C σ) : RecM (RoSpec hs C) C E
    CeremonyResult :=
  match c.keys i with
  | some keys => (recRunAt prims.hash K circuits settings early i keys c.jobs).run c.counters >>= fun p =>
      p.1.elim failure fun outputs => pure (outputs, p.2)
  | none => failure

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The recorded program of one ceremony is its recorded prefix up to the start of the check of
batch `k`, and then its rest, at both places of the opening record. -/
theorem recCeremonyAt_eq (early : Bool) (k : ℕ) (i : C.Party) {σ : Type} (c : CeremonyStart C σ)
    (keys : Tsig.Keys C)
    (hkeys : c.keys i = some keys) (hk : k < (chunks settings.batchSize c.jobs).length) :
    (recCeremonyAt prims K circuits settings early i c).run.run =
      ((recPrefixAt prims K circuits settings early k i keys c.jobs).run c.counters).run.run >>=
        RecordedOpening.recCont (recFinishAt prims K circuits settings early k i keys c.jobs) := by
  simp only [recCeremonyAt, hkeys]
  rw [recRunAt_eq_prefix prims K circuits settings early k i keys c.jobs hk, StateT.run_bind, bind_assoc,
    RecordedOpening.run_recBind]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On each result of the recorded prefix, the start of the check of batch `k` is a start of the cut
program at check `k`, at both places of the opening record.
It has the PRSS keys of the prefix, the counts of the head of batch `k`, and the filled history
of its tuples at the label of the batches before `k` and the tag of batch `k`. -/
theorem recPrefixAt_pointAt (early : Bool) (k : ℕ) (i : C.Party) {σ : Type} (c : CeremonyStart C σ)
    (keys : Tsig.Keys C)
    (hkeys : c.keys i = some keys) (hk : k < (chunks settings.batchSize c.jobs).length)
    (x : Option ((PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) ×
        (ℕ × ℕ)) × Record C E)
    (hx : x ∈ support ((recPrefixAt prims K circuits settings early k i keys c.jobs).run
        c.counters).run.run)
    (d : (PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) × (ℕ × ℕ))
        (hd : x.1 = some d) :
    ∃ prss, PointAt K i ⟨i, keys, prss⟩
      (headCounts (((chunks settings.batchSize c.jobs).getD k []).map
          (circuits keys.publicParam ·.kind)))
      (c.counters.1 + (((chunks settings.batchSize c.jobs).take k).map
          (jobLabel circuits keys.publicParam)).sum)
      (c.counters.2 + k) (pointOf K d.1.2.2.1) := by
  have h1 : some d ∈ support ((dropRecS (recPrefix prims K circuits settings k i keys c.jobs)).run
      c.counters).run := by
    rw [← dropRecS_recPrefixAt prims K circuits settings early, ← hd]
    change x.1 ∈ support (Prod.fst <$> ((recPrefixAt prims K circuits settings early k i keys c.jobs).run
        c.counters).run.run)
    rw [support_map]
    exact ⟨x, hx, rfl⟩
  have h2 : some (some (pointOf K d.1.2.2.1)) ∈ support (cutStop <$>
      (cutCeremony prims K circuits settings k i c).run) := by
    rw [cutStop_cutCeremony prims K circuits settings k i c keys hkeys hk, support_map]
    exact ⟨some d, h1, rfl⟩
  rw [support_map] at h2
  obtain ⟨o, ho, hstop⟩ := h2
  simp only [cutCeremony, hkeys] at ho
  rcases o with _ | ⟨r⟩ | ⟨point, rest⟩
  · cases hstop
  · cases hstop
  · simp only [cutStop, Option.map_some, Sum.elim_inr, Option.some.injEq] at hstop
    obtain ⟨prss, pre, js, suf, hsplit, hlen, hpoint⟩ :=
      (cutWalk_cutRun K circuits settings prims (c.counters.2 + k) i keys c.jobs c.counters _ ho).2 point
          rest rfl
    have hpre : pre.length = k := by omega
    have htake : (chunks settings.batchSize c.jobs).take k = pre := by
      rw [hsplit, ← hpre, List.take_left]
    have hget : (chunks settings.batchSize c.jobs).getD k [] = js := by
      rw [hsplit, ← hpre, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp
    rw [htake, hget, ← hstop]
    exact ⟨prss, hpoint⟩

/-- The record of the start of the check of `b` and the check, as `recCheckOpen` runs them, with the
counters `st` kept. -/
def recCheck (b : BatchStart C) (st : ℕ × ℕ) : RecM (RoSpec hs C) C E ((Unit × RunState C) × (ℕ × ℕ)) :=
  RecM.record [.start b] >>= fun _ => RecM.lift (do
    let a ← ((realRunBuildingBlocks (G := RealSpec) prims.hash K b.ctx b.mode).verify
      (batchTuples K b.mode b.circuits b.inputs b.zs b.v')).run b.state
    pure (a, st))

/-- The rest of the finish with the record of the opening at its place for `early`.
With `early` the pass is recorded first, before the copy hashes and the exchange of `OpenRep`. -/
def finRestAt (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (p : (PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) × (ℕ × ℕ))
    (x : (Unit × RunState C) × (ℕ × ℕ)) : RecM (RoSpec hs C) C E CeremonyResult := do
  if early then RecM.record [.opened p.1.2.2.1.v' fun _ => none]
  let x₁ ← RecM.lift (do
    let a ← localStep (C.terms.mapM fun T =>
      prims.hash.copy (vector (outputsOf p.1.2.2.1.circuits).length (p.1.2.2.1.v' T)))
    pure (a, x.2))
  let x₂ ← RecM.lift (do
    let a ← exchange (repOutbox K p.1.2.2.1.ctx.self p.1.2.2.1.v'
        (outputsOf p.1.2.2.1.circuits).length x₁.1)
    pure (a, x₁.2))
  if !early then RecM.record [.opened p.1.2.2.1.v' x₂.1]
  let x₄ ← RecM.lift (do
    let a ← repRest prims.hash K p.1.2.2.1.ctx.self p.1.2.2.1.v' (outputsOf p.1.2.2.1.circuits).length x₂.1
    pure (a, x₂.2))
  RecM.record [.output (ThresholdLeanXmssSecurity.assemble p.1.2.2.1.circuits x₄.1)]
  let y ← (set (x.1.2.label, p.1.2.2.2 + 1) : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) PUnit).run x₄.2
  let z ← (((chunks settings.batchSize jobs).drop (k + 1)).mapM
    (recBatchAt prims.hash K circuits settings early ⟨i, keys, p.1.1⟩ keys.publicParam)).run y.2
  let q ← (pure ((p.1.2.1 ++ some (ThresholdLeanXmssSecurity.assemble p.1.2.2.1.circuits x₄.1) ::
      z.1).foldlM
    (fun acc batch => batch.map (acc ++ ·)) []) : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) (Option (List
        (List Bit)))).run z.2
  q.1.elim failure fun outputs => pure (outputs, q.2)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest after the prefix is the record of the start and the check, and then the rest after the
check, at both places of the opening record. -/
theorem recFinishAt_eq (early : Bool) (k : ℕ) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (p : (PrssKeys C × List (Option (List (List Bit))) × (BatchStart C × ℕ)) × (ℕ × ℕ)) :
    recFinishAt prims K circuits settings early k i keys jobs p =
      recCheck prims K p.1.2.2.1 p.2 >>= finRestAt prims K circuits settings early k i keys jobs p := by
  unfold recFinishAt recRestAt recCheckOpenWith recCheck finRestAt
  cases early <;>
  simp only [StateT.run_bind, StateT.run_lift, RecM.liftS, StateT.run_mk, bind_assoc, pure_bind,
      Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, Bool.not_true]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The record of the start and the check take the check rounds.
Each leaf holds the record of the start only. -/
theorem timedLog_recCheck (b : BatchStart C) (st : ℕ × ℕ) :
    TimedLog (fun x : Option ((Unit × RunState C) × (ℕ × ℕ)) × Record C E => x.1 = none ∧ x.2
        = [.start b])
      (fun x => x.1.isSome ∧ x.2 = [.start b]) (checkLabels (tupleCount b.circuits))
          (recCheck prims K b st).run.run := by
  have hcheck := runTimed_realCheck prims.hash (G := RealSpec) K b.ctx (batchTuples K b.mode b.circuits
      b.inputs b.zs b.v')
    b.state
  rw [RecordedOpening.sum_batchTuples] at hcheck
  have h := timedLog_lift_bind (A := fun x : Option ((Unit × RunState C) × (ℕ × ℕ)) × Record C E =>
      x.1 = none ∧ x.2 = []) (B := fun x => x.1.isSome ∧ x.2 = []) (n := 0)
    (f := fun a => (pure a : RecM (RoSpec hs C) C E ((Unit × RunState C) × (ℕ × ℕ))))
        (timed_pair hcheck st) ⟨rfl, rfl⟩
    (fun a => by rw [run_recPure]; exact TimedLog.done _ ⟨rfl, rfl⟩)
  rw [bind_pure] at h
  unfold recCheck
  rw [run_recRecord_bind]
  exact h.map _ (fun x hx => ⟨hx.1, by rw [hx.2]; rfl⟩) fun x hx => ⟨hx.1, by rw [hx.2]; rfl⟩

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A record before the rest of a recorded bind moves into the rest. -/
theorem map_prepend_recCont {α β : Type} (w : Record C E) (A : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) (Option α × Record C E))
    (f : α → RecM (RoSpec hs C) C E β) :
    (fun y => (y.1, w ++ y.2)) <$> (A >>= recCont f) = ((fun y =>
        (y.1, w ++ y.2)) <$> A) >>= recCont f := by
  rw [map_bind, bind_map_left]
  refine bind_congr fun y => ?_
  rcases y with ⟨_ | a, w'⟩
  · simp [recCont]
  · simp only [recCont, Functor.map_map, List.append_assoc]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With its record dropped and its result forgotten, the check part of a recorded start is the
program of the batch check at that start. -/
theorem dropRec_recCheck (b : BatchStart C) (st : ℕ × ℕ) (keys : C.Party → Tsig.Keys C)
    (prss : C.Party → PrssKeys C)
    (i : C.Party) (x : List (Tuple C)) (L tg : ℕ) (hctx : b.ctx = batchCheckContext keys prss i)
    (hx : batchTuples K b.mode b.circuits b.inputs b.zs b.v' = x)
        (hstate : b.state = ⟨filledHistory K i x, L, tg⟩) :
    (fun _ => ()) <$> dropRec (recCheck prims K b st) =
      (check prims.hash K (batchCheckContext keys prss i) (realCheckBuildingBlocks prims.hash K
          (batchCheckContext keys prss i)) x).run'
        ⟨filledHistory K i x, L, tg⟩ := by
  unfold recCheck
  rw [MonadHom.mmap_bind, dropRec_record, pure_bind, dropRec_lift, StateT.run'_eq, map_bind]
  simp only [map_pure]
  rw [← hstate, ← hx, ← hctx, map_eq_bind_pure_comp]
  rfl

end PrefixCut

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
