module

public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheck.History
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Split
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.TailErasure

/-!
# The assembly of the soundness of the batch check

The rows of the join give `BatchCheckSound`.
`splitAcceptEvidence` proves the trace facts `SplitAcceptEvidence` of an accepted check.
`batchCheckSound` is the theorem, with the join `batchCheckJoinOut`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable inhabitedField

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (prims : Primitives hs C)

omit [Fintype E] [DecidableEq E] in
/-- With no tuple position, the honest copies agree.
So split copies give a positive count. -/
theorem splitCopies_sum_ne_zero (K : Constants C E) {counts : List ℕ} {D : C.Coalition}
    {x : C.Party → List (Tuple C)} (hx : TupleInputs K counts D x)
    (hsplit : ¬ MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i))) :
    counts.sum ≠ 0 := by
  intro hzero
  apply hsplit
  intro k hk T i _ j _ _ _ g hg
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
    tupleAt_count K hx k, List.getD_eq_getElem _ _ (by rw [firstInput_length K hx] at hk; exact
        hk)] at hg
  rw [firstInput_length K hx] at hk
  have hle := List.le_sum_of_mem (List.getElem_mem hk)
  omega

/-- A program with only calls of `PRG` keeps `SoundCache` and `DigestSaltsCovered`.
The new covers are not larger than the old covers. -/
theorem onlyStreams_keeps (prims : Primitives hs C) {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : RealNetworkStreamCalls.OnlyStreams oa) {L : ℕ} {cache : hs.QueryCache}
        {seen : Finset ι}
    {keys : Finset Seed} {salts : Finset (List Bit)} (hc : SoundCache prims L cache seen keys)
    (rs : DigestSaltsCovered prims cache salts) (p : α × hs.QueryCache)
    (hp : p ∈ support ((simulateQ (prims.localAnswer) oa).run cache)) :
    (∃ seen' : Finset ι, SoundCache prims L p.2 seen' keys ∧ seen'.card ≤ seen.card) ∧
      ∃ salts' : Finset (List Bit), DigestSaltsCovered prims p.2 salts' ∧ salts'.card ≤ salts.card := by
  refine ⟨?_, ?_⟩
  · simpa using LocalSplit.soundCache_local prims oa 0 (RealNetworkStreamCalls.OnlyStreams.fills prims h) L cache seen keys hc p hp
  · simpa using localProgram_digest_covered prims oa (DigestQuery prims)
      (fun t ht => ht) 0 (RealNetworkStreamCalls.OnlyStreams.digest prims h) cache salts rs p hp

variable [SampleableType E]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
/-- A run that ends with a test `f` gives `true` with the probability of the event `f` on the
run. -/
theorem prEvent_bool (prims : Primitives hs C) {β : Type} (oa : OracleComp (LocalSpec hs C) β)
    (f : β → Bool)
    (c : hs.QueryCache) :
    Pr{let b ← (simulateQ (prims.localAnswer) (oa >>= fun r => pure (f r))).run' c}[b = true] =
      Pr{let r ← (simulateQ (prims.localAnswer) oa).run' c}[f r = true] := by
  rw [show (oa >>= fun r => pure (f r)) = f <$> oa from (map_eq_bind_pure_comp _ _ _).symm]
  simp [simulateQ_map, StateT.run'_eq, StateT.run_map]

omit [SampleableType E] [Fintype E] [DecidableEq E] in
/-- Two honest holders of a hidden term have the same filled history. -/
theorem tupleInputs_hiddenHist (K : Constants C E) {counts : List ℕ} {D : C.Coalition}
    {x : C.Party → List (Tuple C)} (hx : TupleInputs K counts D x) :
    ∀ T, ¬ KnownTo D.1 T → ∀ i j, i ∉ D.1 → j ∉ D.1 → i ∈ C.holders T → j ∈ C.holders T →
      filledHistory K i (x i) T = filledHistory K j (x j) T := by
  intro T hT i j hi hj hiT hjT
  have hz : ∀ (a b : List (Tuple C)) (T : C.Term),
      a.map (fun τ => (vector τ.count (τ.x T), vector τ.count (τ.y T), vector τ.count (τ.z T))) =
        b.map (fun τ => (vector τ.count (τ.x T), vector τ.count (τ.y T), vector τ.count (τ.z T))) →
      a.map (·.mode) = b.map (·.mode) →
      a.map (fun τ => (τ.mode, vector τ.count (τ.z T))) = b.map (fun τ => (τ.mode, vector τ.count
          (τ.z T))) := by
    intro a b T h1 h2
    have h3 := congrArg (List.map fun p => p.2.2) h1
    simp only [List.map_map, Function.comp_def] at h3
    exact map_pair_eq a b (·.mode) (fun τ => vector τ.count (τ.z T)) h2 h3
  have e : ∀ l, filledHistory K i l T = filledHistory K j l T := fun l => by
    unfold filledHistory; simp [hiT, hjT]
  rw [e]
  exact filledHistory_congr K j _ _ T
    (hz _ _ T (tupleInputs_unknown_vectors K hx T hT i hiT j hjT hi hj) (hx.2.1 i j hi hj))

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With a positive count, the check of each honest operator is `startProg` (`check_startProg`). -/
theorem checkAt_startProg (K : Constants C E) (D : C.Coalition)
    (A : CheckAdversary (RoSpec hs C) C E) (fuel : ℕ) (st : A.State) (counts : List ℕ)
        (x : C.Party → List (Tuple C))
    (L tg : ℕ) (hx : ∀ i, i ∉ D.1 → (x i).map (·.count) = counts) (hpos : counts.sum ≠ 0) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) fuel st
        (RealNetworkSchedule.checkAt prims K L tg
        x) =
      hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) fuel st
        (fun i => (startProg prims K counts.sum (liftedPart (x i) (·.x)) (liftedPart (x i) (·.y))
          (liftedPart (x i) (·.z)) i).run' ⟨filledHistory K i (x i), L, tg⟩) := by
  refine executePhase_congr _ _ _ _ _ _ _ fun i hi => ?_
  unfold RealNetworkSchedule.checkAt
  rw [check_startProg prims K i (x i) (by rw [hx i hi]; exact hpos), hx i hi]

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- The error of the hybrid step of one check with no call after the check is at most
`batchCheckDigestError` with a larger cover of the salts. -/
theorem checkStepError_le_batchCheckDigestError (C : Committee) (step salts saltsBound count : ℕ)
    (h : salts ≤ saltsBound) :
    RealNetworkSchedule.checkStepError C step 0 salts count ≤ batchCheckDigestError C step
        saltsBound count := by
  unfold RealNetworkSchedule.checkStepError batchCheckDigestError
  simp only [add_zero]
  gcongr

/-- The sound bound of the check on drawn values with the known rows `knownE` and `knownB`, from a
cache with the covers `seen` and `salts`. The proof applies `checkSoundFrom` to the wrapper with
no tails. -/
theorem checkStepReal_sound (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition)
    (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (step : ℕ)
    (hstep : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit))
    (counts : List ℕ) (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State)
    (cache : hs.QueryCache) (seen : Finset ι) (keys : Finset Seed) (salts : Finset
        (List Bit))
    (seenBound saltsBound : ℕ) (hx : TupleInputs K counts D x) (hwrong : WrongTuple D x)
    (hagree : MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i)))
    (hc : SoundCache prims L cache seen keys) (rs : DigestSaltsCovered prims cache salts)
    (hseen : seen.card ≤ seenBound) (hsalts : salts.card ≤ saltsBound) :
    (Pr{let out ← (simulateQ (prims.localAnswer)
        (RealNetworkCheckWrapper.checkStepReal prims K D (RealNetworkCheckAdversary.checkAdversary net)
            knownE knownB counts L tg x st)).run'
          cache}[∃ i, i ∉ D.1 ∧ out.2 i = some ()]).toReal ≤
      batchCheckSoundError (E := E) C counts.sum step seenBound keys.card saltsBound := by
  have hpos := wrongTuple_sum_ne_zero K hx hwrong
  let W := RealNetworkCheckAdversary.checkAdversary net
  have hreal : RealNetworkCheckWrapper.checkStepReal prims K D (RealNetworkCheckAdversary.checkAdversary
      net) knownE knownB counts L tg x st =
      RealNetworkCheckWrapper.checkStepReal prims K D W knownE knownB counts L tg x st := by
    rfl
  rw [hreal]
  have hTV := RealNetworkNamedStep.checkStepNamed prims K D W knownE knownB step hstep counts L tg x
      st hx.1
    (tupleInputs_hiddenHist K hx) cache salts rs (fun r => pure (decide
        (∃ i, i ∉ D.1 ∧ r.2 i = some ()))) 0
    (fun _ => isQueryBoundP_pure _ _ _)
  have habs := (abs_prEvent_toReal_sub_le_measureTVDist _ _ (fun b : Bool => b = true)
    (measurable_from_top)).trans hTV
  rw [prEvent_bool, prEvent_bool] at habs
  simp only [decide_eq_true_eq] at habs
  have hacc := TailErasure.accept_eq prims K D W knownE knownB L tg counts x st hx.1 cache True
  simp only [and_true] at hacc
  rw [hacc] at habs
  have hsound := checkSoundFrom prims K counts D
    (TailErasure.checkStepErased prims K D W knownE knownB (RealNetworkSchedule.knownHist K D x)) x step
    (seenBound + checkRounds counts.sum * step) L tg ((st, ⟨RealNetworkSchedule.knownHist K D
        x, []⟩), 0) cache seen
    keys hx (TailErasure.checkStepErased_round_counted prims K D W knownE knownB _ step hstep)
    (TailErasure.checkStepErased_answer_counted prims K D W knownE knownB _ step hstep) hc
        (by omega) hagree hwrong
  rw [← checkAt_startProg prims K D _ _ _ counts x L tg hx.1 hpos] at hsound
  have hnonneg := add_nonneg
    (checkErrorOf_nonneg K (coins counts.sum) (halvings counts.sum)
        (seenBound + checkRounds counts.sum * step))
    (soundHashError_nonneg counts.sum (seenBound + checkRounds counts.sum * step + keys.card))
  have herased := ((ENNReal.toReal_le_toReal (prEvent_ne_top _) ENNReal.ofReal_ne_top).mpr
      hsound).trans_eq
    (ENNReal.toReal_ofReal hnonneg)
  have hdig := checkStepError_le_batchCheckDigestError C step salts.card saltsBound counts.sum
      hsalts
  have hgap := (abs_sub_le_iff.mp habs).1
  unfold batchCheckSoundError
  refine (sub_le_iff_le_add.mp hgap).trans ?_
  rw [add_comm]
  exact add_le_add herased hdig

/-- `BatchCheckSound` from the join in its output form `BatchCheckJoinOut`. The run moves to the
known rows and `checkStepReal`, the reads of the rows keep the covers, and `checkStepReal_sound`
gives the bound. -/
theorem batchCheckSound_of_join (prims : Primitives hs C) (K : Constants C E)
    (hjoin : ∀ D, BatchCheckJoinOut prims K D) :
    BatchCheckSound prims K := by
  intro D net step hstep keys prss counts x L tg st cache hidden seen expansionKeys salts split
    hx hwrong hcopies hagree hfresh hcache
  have hpos := wrongTuple_sum_ne_zero K hx hwrong
  rw [batchCheckAccept_drawn_out prims K D (hjoin D) net keys prss counts x L tg st cache hidden
      hpos hx.1 hagree hfresh]
  have hnonneg : 0 ≤ batchCheckSoundError (E := E) C counts.sum step seen.card expansionKeys.card
      salts.card :=
    add_nonneg (add_nonneg (checkErrorOf_nonneg K _ _ _) (soundHashError_nonneg _ _))
      (by unfold batchCheckDigestError; positivity)
  apply ENNReal.toReal_le_of_le_ofReal hnonneg
  unfold batchCheckDrawn
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨knownE, c1⟩ h1
  obtain ⟨⟨seen1, hc1, hseen1⟩, ⟨salts1, hs1, hsalts1⟩⟩ := onlyStreams_keeps prims
    (RealNetworkKnownRowsOnly.knownRowsE_only prims K D _ _ _ L counts.sum) hcache.1 hcache.2.1 _ h1
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨knownB, c2⟩ h2
  obtain ⟨⟨seen2, hc2, hseen2⟩, ⟨salts2, hs2, hsalts2⟩⟩ := onlyStreams_keeps prims
    (RealNetworkKnownRowsOnly.knownRowsB_only prims (E := E) D _ _ _ L counts.sum) hc1 hs1 _ h2
  rw [← StateT.run'_eq]
  exact (ENNReal.le_ofReal_iff_toReal_le (prEvent_ne_top _) hnonneg).mpr
    (checkStepReal_sound prims K D net step hstep knownE knownB counts x L tg st c2 seen2
        expansionKeys salts2
      seen.card salts.card hx hwrong hcopies hc2 hs2 (hseen2.trans hseen1) (hsalts2.trans hsalts1))

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

section Grows

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- A step of `streamWorld` only adds cells to the hash cache and to the cache of the hidden
streams. -/
theorem streamWorld_step_le (t : (WorldSpec (RoSpec hs C)).Domain)
    (s : hs.QueryCache × HiddenCache C)
    (z : (WorldSpec (RoSpec hs C)).Range t × (hs.QueryCache × HiddenCache C))
    (hz : z ∈ support ((streamWorld prims D t).run s)) : s ≤ z.2 := by
  by_cases ht : FreeHiddenStream D t
  · rcases t with ((u | q | x) | p) | (u | q | x) <;> simp only [FreeHiddenStream] at ht
    simp only [streamWorld, ht, ↓reduceIte, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact Prod.mk_le_mk.mpr ⟨le_rfl, QueryImpl.withCaching_cache_le _ _ _ _ hr⟩
  · rw [streamWorld_apply_of_not prims D t ht, onHash_run] at hz
    rw [support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact Prod.mk_le_mk.mpr ⟨grows_worldAnswer prims t s.1 r hr, le_rfl⟩

/-- A run in `streamWorld` only adds cells to the two caches. -/
theorem streamWorld_le {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (s : hs.QueryCache × HiddenCache C) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run s), s ≤ z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact (streamWorld_step_le prims D t s p hp).trans (ih p.1 p.2 z hz)

end Grows

section Evidence

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E)

/-- The trace facts of an accepted rest phase.
From each start state, each run of the rests in `streamWorld` with an honest accept gives
histories that extend `filledHistory`, the history and digest prims cells of each honest digest prims in the
end cache, and equal honest digests of each term. -/
def RestEvidence : Prop :=
  ∀ (D : C.Coalition) (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
      (keys : C.Party → Tsig.Keys C)
    (prss : C.Party → PrssKeys C) (x : C.Party → List (Tuple C)) (st : net.State)
    (outs : C.Party → Option ((E × E × E × Shares C E × Shares C E) × RunState C))
    (s : hs.QueryCache × HiddenCache C),
    ∀ z ∈ support ((simulateQ (streamWorld prims D) (hybridExecutePhase worldRoles D net
        (noFunctionality) 6 st
      fun i => (outs i).elim failure (batchCheckRest prims K keys prss x i))).run s),
      (∃ i, i ∉ D.1 ∧ z.1.2 i = some ()) →
      ∃ (hist : C.Party → C.Term → List Bit) (ds : C.Party → List Seed),
        (∀ a, a ∉ D.1 → ∀ T, ∃ rest, hist a T = filledHistory K a (x a) T ++ rest) ∧
        (∀ a, a ∉ D.1 → ∀ T, KnownTo D.1 T → a ∈ C.holders T → ∃ salt hv d,
          seedAt prims z.2.1 (.history (hist a T)) = some hv ∧
            seedAt prims z.2.1 (.digest salt hv) = some d ∧
          (ds a)[C.terms.idxOf T]? = some d) ∧
        ∀ T a b, a ∉ D.1 → b ∉ D.1 → a ∈ C.holders T → b ∈ C.holders T →
          (ds a)[C.terms.idxOf T]? = (ds b)[C.terms.idxOf T]?

omit [Fintype E] [DecidableEq E] in
/-- The trace facts of the rest phase give `SplitAcceptEvidence`.
`batchCheckRun_split` cuts the run before the salts, and the run of the rests from each end of
the heads gives the facts. -/
theorem splitAcceptEvidence_of_rest (h : RestEvidence prims K) : SplitAcceptEvidence prims K := by
  intro D net step hstep keys prss counts x L tg st cache hidden seen expansionKeys salts split
    hx hsplit hagree hfresh hcache z hz hacc
  rw [batchCheckRun_split prims K D net keys prss counts x L tg st (splitCopies_sum_ne_zero K hx hsplit)
      hx.1,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, -, hz⟩ := hz
  exact h D net keys prss x p.1.1 p.1.2 p.2 z hz hacc

end Evidence

section Start

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The draw of the salts and then `compareDigests`.
The draw makes local calls, then the digests are local calls, and then the operator waits in the
digest prims round.
After the round it aborts unless the digests agree. -/
theorem advance_salts_compareDigests {α : Type} (ctx : Context C) (f : Unit → RunM
    (RoSpec hs C) C E RealSpec α)
    (st : RunState C) :
    ∃ pre : OracleComp (LocalSpec hs C) (Shares C Bit),
      advance ((prssRandomness ctx (bitCodec prims.hash) 2 256 >>= fun salts => compareDigests prims.hash ctx salts.1 >>=
          f).run' st).run =
        pre >>= fun salts => liftComp (digestQuery prims ctx.self salts st.history)
            (LocalSpec hs C) >>= fun ds =>
          pure (.wait (digestOutbox ctx.self ds) (exchangeResume fun inbox =>
            require (DigestsAgree (E := E) ctx.self ds inbox) >>= fun _ =>
              (f ()).run' { st with label := st.label + 1 })) := by
  refine ⟨liftComp (C.terms.mapM fun T => if ctx.self ∈ C.holders T then
      (bitCodec prims.hash (E := E)).draw (.term T) (ctx.prss.term T) st.label 2 256 else pure fun _ => 0)
          (LocalSpec hs C) >>= fun r =>
    liftComp (C.parties.mapM fun j => if h : j = ctx.self then pure fun _ => 0
      else (bitCodec prims.hash (E := E)).draw (.pair (C.pairOf ctx.self j (Ne.symm h)))
          (ctx.prss.pair j) st.label 2 256) (LocalSpec hs C) >>=
      fun _ => pure fun T => r.getD (C.terms.idxOf T) fun _ => 0, ?_⟩
  simp only [prssRandomness, freshLabel, compareDigests, StateT.run'_eq, StateT.run_bind,
      StateT.run_modifyGet,
    StateT.run_lift, StateT.run_get, bind_assoc, pure_bind, map_bind, localStep_digests prims ctx.self]
  simp only [advance_localStep_bind, advance_oracleStep_bind, advance_exchange_bind, liftComp_self]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of a check starts with the draw of the salts and `compareDigests`. -/
theorem checkRestOf_salts [Field E] [Algebra Bit E] {κ : Type} {G : OracleSpec κ}
    (K : Constants C E)
    (ctx : Context C) (bb : CheckBuildingBlocks (RoSpec hs C) C E G)
        (v : E × E × E × Shares C E × Shares C E) :
    ∃ f : Unit → RunM (RoSpec hs C) C E G Unit,
      RealNetworkCheckWrapper.checkRestOf prims.hash K ctx bb v = bb.randBits 256 >>= fun salts =>
          compareDigests prims.hash ctx salts.1 >>= f := by
  unfold RealNetworkCheckWrapper.checkRestOf
  exact ⟨_, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of operator `i` in the batch check under its guard is the draw of the salts and then
`compareDigests`. -/
theorem advance_batchCheckRest [Field E] [Algebra Bit E] (K : Constants C E) (keys : C.Party → Tsig.Keys
    C)
    (prss : C.Party → PrssKeys C) (x : C.Party → List (Tuple C)) (i : C.Party)
    (r : (E × E × E × Shares C E × Shares C E) × RunState C) (h : HistoryExtends (filledHistory K i
        (x i)) r.2) :
    ∃ (pre : OracleComp (LocalSpec hs C) (Shares C Bit)) (f : Unit → RunM
        (RoSpec hs C) C E RealSpec Unit),
      advance (batchCheckRest prims K keys prss x i r).run =
        pre >>= fun salts => liftComp (digestQuery prims i salts r.2.history)
            (LocalSpec hs C) >>= fun ds =>
          pure (.wait (digestOutbox i ds) (exchangeResume fun inbox =>
            require (DigestsAgree (E := E) i ds inbox) >>= fun _ =>
              (f ()).run' { r.2 with label := r.2.label + 1 })) := by
  obtain ⟨f, hf⟩ := checkRestOf_salts prims K (batchCheckContext keys prss i)
    (realCheckBuildingBlocks prims.hash K (batchCheckContext keys prss i)) r.1
  obtain ⟨pre, hpre⟩ := advance_salts_compareDigests prims (batchCheckContext keys prss i) f r.2
  refine ⟨pre, f, ?_⟩
  simp only [batchCheckRest, h, ↓reduceIte, hf]
  exact hpre

end Start

section Cells

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- `streamWorld` is the sum of its counted part and its free part. -/
theorem streamWorld_add :
    streamWorld prims D = (fun t => streamWorld prims D (.inl t)) + fun t => streamWorld prims D
        (.inr t) := by
  funext t
  rcases t with t | t <;> rfl

/-- A free query of `H` outside the domain of `Th` in `streamWorld` leaves its answer in the hash
cache. -/
theorem streamWorld_hashQuery {q : ι} (hq : ¬ IsFixed prims q) (s : hs.QueryCache × HiddenCache C)
    (z : hs.Range q × (hs.QueryCache × HiddenCache C))
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (free (liftComp
        (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _)
        (LocalSpec hs C)))).run s)) :
    s ≤ z.2 ∧ z.2.1 q = some z.1 := by
  refine ⟨streamWorld_le prims D _ s z hz, ?_⟩
  rw [streamWorld_add, simulateQ_free, show liftComp
    (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) (LocalSpec hs C) =
    (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q))) : OracleComp
        (LocalSpec hs C) _) from rfl,
    simulateQ_query] at hz
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map] at hz
  obtain ⟨h, hc⟩ := s
  change z ∈ support ((onHash (prims.hashAnswer q)).run (h, hc)) at hz
  rw [onHash_run, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact hashAnswer_cached prims hq h w hw

/-- A free setup query in `streamWorld` leaves its seed in the hash cache. -/
theorem streamWorld_roSetup (q : SetupQuery C) (s : hs.QueryCache × HiddenCache C)
    (z : Seed × (hs.QueryCache × HiddenCache C))
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (free (liftComp (roSetup prims q)
        (LocalSpec hs C)))).run s)) :
    s ≤ z.2 ∧ seedAt prims z.2.1 q = some z.1 := by
  unfold roSetup at hz
  rw [liftComp_map, free, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨hle, hc⟩ := streamWorld_hashQuery prims D (q := prims.setupCell q)
    (by simp [IsFixed, prims.fixed_setupCell]) s w hw
  exact ⟨hle, by simp [seedAt, hc]⟩

/-- The digests of the terms `Ts` in `streamWorld`.
Each held term leaves its history cell and its digest prims cell in the prims.hash cache.
It is `support_digestQuery_list` of `Proofs/Check.lean` on the free copy in `streamWorld`. -/
theorem streamWorld_digestList (i : C.Party) (salts : Shares C Bit) (h : C.Term → List Bit) :
    ∀ (Ts : List C.Term) (s : hs.QueryCache × HiddenCache C) z,
      z ∈ support ((simulateQ (streamWorld prims D) (free (liftComp
          (Ts.mapM fun T => if i ∈ C.holders T then do
          roSetup prims (C := C) (.digest (vector 256 (salts T)) (← roSetup prims (.history
              (h T)))) else pure zeroSeed)
          (LocalSpec hs C)))).run s) →
      s ≤ z.2 ∧ ∃ hlen : z.1.length = Ts.length, ∀ m (hm : m < Ts.length),
        i ∈ C.holders Ts[m] → ∃ hh, seedAt prims z.2.1 (.history (h Ts[m])) = some hh ∧
          seedAt prims z.2.1 (.digest (vector 256 (salts Ts[m])) hh) = some (z.1[m]'(hlen ▸ hm)) := by
  intro Ts
  induction Ts with
  | nil =>
    intro s z hz
    simp only [List.mapM_nil, liftComp_pure, free_pure, simulateQ_pure, StateT.run_pure,
        support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, rfl, fun m hm => absurd hm (by simp)⟩
  | cons T Ts ih =>
    intro s z hz
    simp only [List.mapM_cons, liftComp_bind, free, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hz
    obtain ⟨⟨d, s₁⟩, h₁, ⟨ds, s₂⟩, h₂, hz⟩ := hz
    simp only [liftComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    have hT : s ≤ s₁ ∧ (i ∈ C.holders T → ∃ hh, seedAt prims s₁.1 (.history (h T)) = some hh ∧
        seedAt prims s₁.1 (.digest (vector 256 (salts T)) hh) = some d) := by
      split_ifs at h₁ with hiT
      · simp only [liftComp_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h₁
        obtain ⟨⟨hh, s₀⟩, h₀, h₁⟩ := h₁
        obtain ⟨hle₀, hc₀⟩ := streamWorld_roSetup prims D _ s _ h₀
        obtain ⟨hle₁, hc₁⟩ := streamWorld_roSetup prims D _ s₀ _ h₁
        exact ⟨hle₀.trans hle₁, fun _ => ⟨hh, seedAt_mono prims hle₁.1 hc₀, hc₁⟩⟩
      · simp only [liftComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at h₁
        cases h₁
        exact ⟨le_rfl, fun h => absurd h hiT⟩
    obtain ⟨hle₁, hd₁⟩ := hT
    obtain ⟨hle₂, hlen, hds⟩ := ih s₁ _ h₂
    refine ⟨hle₁.trans hle₂, by simp [hlen], fun m hm hiT => ?_⟩
    cases m with
    | zero =>
      obtain ⟨hh, e1, e2⟩ := hd₁ hiT
      exact ⟨hh, seedAt_mono prims hle₂.1 e1, seedAt_mono prims hle₂.1 e2⟩
    | succ m => exact hds m (by simpa using hm) hiT

/-- The history cell and the digest prims cell of each term that operator `i` holds are in the cache `s`,
and `d` is the digest prims at the place of the term in `ds`. -/
def DigestCells (s : hs.QueryCache) (i : C.Party) (h : C.Term → List Bit) (ds : List Seed) : Prop :=
  ∀ T, i ∈ C.holders T → ∃ salt hv d, seedAt prims s (.history (h T)) = some hv ∧
    seedAt prims s (.digest salt hv) = some d ∧
    ds[C.terms.idxOf T]? = some d

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem DigestCells.mono {s s' : hs.QueryCache} {i : C.Party} {h : C.Term → List Bit}
    {ds : List Seed}
    (hc : DigestCells prims s i h ds) (hle : s ≤ s') : DigestCells prims s' i h ds := fun T hT => by
  obtain ⟨salt, hv, d, e1, e2, e3⟩ := hc T hT
  exact ⟨salt, hv, d, seedAt_mono prims hle e1, seedAt_mono prims hle e2, e3⟩

/-- The digests of operator `i` in `streamWorld` leave their cells in the hash cache. -/
theorem streamWorld_digestQuery (i : C.Party) (salts : Shares C Bit) (h : C.Term → List Bit)
    (s : hs.QueryCache × HiddenCache C) z
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (free (liftComp (digestQuery prims i salts h)
      (LocalSpec hs C)))).run s)) :
    s ≤ z.2 ∧ DigestCells prims z.2.1 i h z.1 := by
  obtain ⟨hle, hlen, hds⟩ := streamWorld_digestList prims D i salts h C.terms s z hz
  refine ⟨hle, fun T hT => ?_⟩
  have hidx : C.terms[C.terms.idxOf T]'(idxOf_terms_lt T) = T := List.getElem_idxOf _
  obtain ⟨hv, e1, e2⟩ := hds _ (idxOf_terms_lt T) (by rw [hidx]; exact hT)
  rw [hidx] at e1 e2
  exact ⟨_, hv, _, e1, e2, List.getElem?_eq_getElem _⟩

end Cells

section RestStart

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) (D : C.Coalition)
  (K : Constants C E)

attribute [local instance] inhabitedField

/-- A start step of the rest of operator `i` with the cache `s`.
It is an abort, or it waits in the digest prims round with digests `ds` of a history that extends
`filledHistory`, whose cells are in `s`.
After the round it aborts on an abort frame and on digests that do not agree. -/
def RestStart (x : C.Party → List (Tuple C)) (i : C.Party) (step : Step
    (RoSpec hs C) C E RealSpec Unit)
    (s : hs.QueryCache) : Prop :=
  step = .done none ∨ ∃ (h : C.Term → List Bit) (ds : List Seed)
    (k : Mail C E → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option Unit)),
    (∀ T, ∃ rest, h T = filledHistory K i (x i) T ++ rest) ∧ DigestCells prims s i h ds ∧
    step = .wait (digestOutbox i ds) k ∧
    ∀ inbox, ((C.parties.any fun j => Msg.isAbort (inbox j)) = true ∨ ¬ DigestsAgree
        (E := E) i ds inbox) →
      k inbox = pure none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem RestStart.mono {x : C.Party → List (Tuple C)} {i : C.Party}
    {step : Step (RoSpec hs C) C E RealSpec Unit}
    {s s' : hs.QueryCache} (h : RestStart prims K x i step s) (hle : s ≤ s') : RestStart prims K x i step s' :=
        by
  rcases h with h | ⟨hh, ds, k, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨hh, ds, k, h1, h2.mono prims hle, h3, h4⟩

/-- The start step of the rest of each honest operator in `streamWorld`. -/
theorem restStart (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (x : C.Party → List
    (Tuple C))
    (i : C.Party) (o : Option ((E × E × E × Shares C E × Shares C E) × RunState C))
    (s : hs.QueryCache × HiddenCache C) z
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (free (advance (o.elim failure (batchCheckRest prims K keys prss x i)).run))).run s)) :
    s ≤ z.2 ∧ RestStart prims K x i z.1 z.2.1 := by
  refine ⟨streamWorld_le prims D _ s z hz, ?_⟩
  have habort : ∀ (p : PartyM (RoSpec hs C) C E RealSpec Unit), p = failure →
      z ∈ support ((simulateQ (streamWorld prims D) (free (advance p.run))).run s) → RestStart prims K x
          i z.1 z.2.1 := by
    rintro p rfl hz
    rw [advance_run_failure, free_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl rfl
  rcases o with _ | r
  · exact habort _ rfl hz
  by_cases hg : HistoryExtends (filledHistory K i (x i)) r.2
  swap
  · exact habort _ (by simp only [Option.elim, batchCheckRest, hg, ↓reduceIte]) hz
  obtain ⟨pre, f, hadv⟩ := advance_batchCheckRest prims K keys prss x i r hg
  simp only [Option.elim] at hz
  rw [hadv] at hz
  simp only [free, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p₁, -, p₂, h₂, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨-, hcells⟩ := streamWorld_digestQuery prims D i p₁.1 r.2.history p₁.2 p₂ h₂
  refine Or.inr ⟨r.2.history, p₂.1, _, hg, hcells, rfl, fun inbox hbad => ?_⟩
  unfold exchangeResume
  split_ifs with hab
  · rfl
  · rcases hbad with hbad | hbad
    · exact absurd hbad hab
    · simp only [require, hbad, ↓reduceIte]
      rfl

end RestStart

section Rounds

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C) (D : C.Coalition)

/-- Each step of a sequence in `streamWorld` has the property `P` of its own computation. -/
theorem streamWorld_sequenceFin {α : Type} {n : ℕ} (f : Fin n → OracleComp (WorldSpec
    (RoSpec hs C)) α)
    (P : Fin n → α → hs.QueryCache × HiddenCache C → Prop)
    (hf : ∀ j s, ∀ z ∈ support ((simulateQ (streamWorld prims D) (f j)).run s), P j z.1 z.2)
    (hP : ∀ j a s s', P j a s → s ≤ s' → P j a s') (s : hs.QueryCache × HiddenCache C) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) (OverPermutation.sequenceFin f)).run s),
      s ≤ z.2 ∧ ∀ j, P j (z.1 j) z.2 := by
  intro z hz
  rw [ThresholdLeanXmss.Dkg.simulateQ_sequenceFin] at hz
  obtain ⟨hle, -, hP'⟩ := support_sequenceFin_inv (fun _ => True) _ P
    (fun j s' _ z' hz' => ⟨streamWorld_le prims D _ s' z' hz', trivial, hf j s' z' hz'⟩) hP s
        trivial z hz
  exact ⟨hle, hP'⟩

/-- A step of the network keeps each output. -/
theorem stepRound_done {I O L R α : Type} (A : HybridAdversary (RoSpec hs C) C E L R)
    (F : Functionality (RoSpec hs C) C I O L R)
    (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E (CallSpec I O) α)
        (s : hs.QueryCache × HiddenCache C) z
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (hybridStepRound worldRoles D A F st
        steps)).run s))
    (i : C.Party) (o : Option α) (hi : steps i = .done o) : z.1.2.1 i = .done o := by
  unfold hybridStepRound at hz
  split_ifs at hz
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, -, q, hq, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact (streamWorld_sequenceFin prims D _ (fun j (a : Step (RoSpec hs C) C E
        (CallSpec I O) α) _ => ∀ o, steps j = .done o → a = .done o)
      (fun j s' z' hz' o' ho' => by
        simp only [ho', simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        rw [hz'])
      (fun _ _ _ _ h _ => h) _ q hq).2 i o hi
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨state, sent⟩, s₁⟩, -, q, hq, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact (streamWorld_sequenceFin prims D _ (fun j (a : Step (RoSpec hs C) C E
        (CallSpec I O) α) _ => ∀ o, steps j = .done o → a = .done o)
      (fun j s' z' hz' o' ho' => by
        simp only [ho', simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        rw [hz'])
      (fun _ _ _ _ h _ => h) _ q hq).2 i o hi

/-- The rounds of the network keep each output. -/
theorem executeRounds_done {I O L R α : Type} (A : HybridAdversary (RoSpec hs C) C E L R)
    (F : Functionality (RoSpec hs C) C I O L R) :
    ∀ (fuel : ℕ) (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E (CallSpec I O) α)
        (s : hs.QueryCache × HiddenCache C) z,
      z ∈ support ((simulateQ (streamWorld prims D) (hybridExecuteRounds worldRoles D A F fuel st
          steps)).run s) →
      ∀ i o, steps i = .done o → z.1.2 i = o
  | 0, st, steps, s, z, hz, i, o, hi => by
    simp only [hybridExecuteRounds, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    simp only [hi, Step.output]
  | fuel + 1, st, steps, s, z, hz, i, o, hi => by
    rw [hybridExecuteRounds] at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [hi, Step.output]
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨p, hp, hz⟩ := hz
      exact executeRounds_done A F fuel _ _ _ z hz i o (stepRound_done prims D A F st steps s p hp
          i o hi)

end Rounds

section Accept

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) (D : C.Coalition)
  (K : Constants C E)

attribute [local instance] inhabitedField

/-- An honest accept after the digest prims round.
Each honest operator waited in the round with its digests, the accepting operator saw no abort
frame, and the digests of the honest holders of each term agree. -/
theorem rounds_accept (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (x : C.Party → List
    (Tuple C)) (n : ℕ)
    (st : net.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec Unit) (c : hs.QueryCache)
    (hstart : ∀ j, j ∉ D.1 → RestStart prims K x j (steps j) c) (s : hs.QueryCache × HiddenCache C) z
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (hybridExecuteRounds worldRoles D net (noFunctionality) (n + 1) st steps)).run s))
    (i : C.Party) (hi : i ∉ D.1) (hacc : z.1.2 i = some ()) :
    ∃ (hist : C.Party → C.Term → List Bit) (ds : C.Party → List Seed),
      (∀ a, a ∉ D.1 → (∀ T, ∃ rest, hist a T = filledHistory K a (x a) T ++ rest) ∧ DigestCells prims c a
          (hist a) (ds a)) ∧
      ∀ T a b, a ∉ D.1 → b ∉ D.1 → a ∈ C.holders T → b ∈ C.holders T →
        (ds a)[C.terms.idxOf T]? = (ds b)[C.terms.idxOf T]? := by
  rw [hybridExecuteRounds] at hz
  split_ifs at hz with hall
  · exfalso
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rcases hstart i hi with h | ⟨_, _, _, _, _, h, _⟩ <;> simp [h, Step.output] at hacc
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  unfold hybridStepRound at hp
  split_ifs at hp with hcall
  · exfalso
    obtain ⟨j, hj, hc⟩ := hcall.1
    rcases hstart j hj with h | ⟨_, _, _, _, _, h, _⟩ <;> simp [h, Step.callInput] at hc
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨⟨⟨state, sent⟩, s₁⟩, -, q, hq, hp⟩ := hp
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨-, hq'⟩ := streamWorld_sequenceFin prims D _ (fun j (a : Step
      (RoSpec hs C) C E RealSpec Unit) _ =>
      (∀ o, steps j = .done o → a = .done o) ∧ ∀ ob k, steps j = .wait ob k →
        k (fun k' => if k' ∈ D.1 then sent k' j else (steps k').delivered j) = pure none → a =
            .done none)
    (fun j s' z' hz' => by
      refine ⟨fun o ho => ?_, fun ob k hk hnone => ?_⟩
      · simp only [ho, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
        rw [hz']
      · simp only [hk] at hz'
        split_ifs at hz'
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
          rw [hz']
        · simp only [worldRoles, hnone, advance_pure, free_pure, simulateQ_pure, StateT.run_pure,
            support_pure,
            Set.mem_singleton_iff] at hz'
          rw [hz'])
    (fun _ _ _ _ h _ => h) _ q hq
  have hout := executeRounds_done prims D net (noFunctionality) n state q.1 q.2 z hz
  have hi_ne : q.1 i ≠ .done none := fun h => by
    rw [hout i none h] at hacc
    cases hacc
  rcases hstart i hi with hdone | ⟨hhi, dsi, ki, hexti, hcellsi, hsi, hbadi⟩
  · exact absurd ((hq' i).1 none hdone) hi_ne
  have hab : (C.parties.any fun j => Msg.isAbort
      ((fun k' => if k' ∈ D.1 then sent k' i else (steps k').delivered i : Mail C E) j)) ≠ true :=
    fun h => hi_ne ((hq' i).2 _ _ hsi (hbadi _ (Or.inl h)))
  have hag : DigestsAgree (E := E) i dsi (fun k' => if k' ∈ D.1 then sent k' i else
      (steps k').delivered i) := by
    by_contra h
    exact hi_ne ((hq' i).2 _ _ hsi (hbadi _ (Or.inr h)))
  have hw : ∀ a, ∃ (h : C.Term → List Bit) (ds : List Seed), a ∉ D.1 →
      (∀ T, ∃ rest, h T = filledHistory K a (x a) T ++ rest) ∧ DigestCells prims c a h ds ∧
        ∃ k, steps a = .wait (digestOutbox a ds) k := by
    intro a
    by_cases ha : a ∈ D.1
    · exact ⟨fun _ => [], [], fun h => absurd ha h⟩
    rcases hstart a ha with hdone | ⟨hh, ds, k, hext, hcells, hs, -⟩
    · exfalso
      apply hab
      rw [List.any_eq_true]
      refine ⟨a, List.mem_finRange a, ?_⟩
      simp only [ha, ↓reduceIte, hdone, Step.delivered, Msg.isAbort]
    · exact ⟨hh, ds, fun _ => ⟨hext, hcells, k, hs⟩⟩
  choose hist ds hw using hw
  refine ⟨fun a => if a = i then hhi else hist a, fun a => if a = i then dsi else ds a, fun a ha =>
      ?_,
    fun T a b ha hb haT hbT => ?_⟩
  · by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      exact ⟨hexti, hcellsi⟩
    · simp only [hai, ↓reduceIte]
      exact ⟨(hw a ha).1, (hw a ha).2.1⟩
  have hsel : ∀ a, a ∉ D.1 → (if a = i then dsi else Msg.hashesOf
      ((fun k' => if k' ∈ D.1 then sent k' i else (steps k').delivered i : Mail C E) a)) =
        if a = i then dsi else ds a := fun a ha => by
    by_cases hai : a = i
    · simp only [hai, ↓reduceIte]
    · obtain ⟨k, hk⟩ := (hw a ha).2.2
      simp only [hai, ↓reduceIte, ha, hk, Step.delivered, digestOutbox, Ne.symm hai, Msg.hashesOf]
  have h := (hag T a haT b hbT).1
  rw [hsel a ha, hsel b hb] at h
  exact h

end Accept

section Rest

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C) (K : Constants C E)

attribute [local instance] inhabitedField

/-- The rest phase gives `RestEvidence`.
The start steps of the rests hold their digests and cells (`restStart`), and an honest accept
after the digest prims round gives the rest (`rounds_accept`). -/
theorem restEvidence : RestEvidence prims K := by
  intro D net keys prss x st outs s z hz ⟨i, hi, hacc⟩
  unfold hybridExecutePhase at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  unfold startSteps at hp
  obtain ⟨-, hstart⟩ := streamWorld_sequenceFin prims D _ (fun j (a : Step
      (RoSpec hs C) C E RealSpec Unit) s' =>
      j ∉ D.1 → RestStart prims K x j a s'.1)
    (fun j s' z' hz' hj => by
      simp only [hj, ↓reduceIte, worldRoles] at hz'
      exact (restStart prims D K keys prss x j (outs j) s' z' hz').2)
    (fun j a s₁ s₂ h hle hj => (h hj).mono prims K hle.1) s p hp
  obtain ⟨hist, ds, hcells, hsame⟩ := rounds_accept prims D K net x 5 st p.1 p.2.1
      (fun j hj => hstart j hj)
    p.2 z hz i hi hacc
  have hle := (streamWorld_le prims D _ p.2 z hz).1
  refine ⟨hist, ds, fun a ha => (hcells a ha).1, fun a ha T _ haT => ?_, hsame⟩
  obtain ⟨salt, hv, d, e1, e2, e3⟩ := (hcells a ha).2 T haT
  exact ⟨salt, hv, d, seedAt_mono prims hle e1, seedAt_mono prims hle e2, e3⟩

/-- The trace facts of an accepted check with split copies hold. -/
theorem splitAcceptEvidence : SplitAcceptEvidence prims K :=
  splitAcceptEvidence_of_rest prims K (restEvidence prims K)

end Rest

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable inhabitedField

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E]
  (prims : Primitives hs C) (K : Constants C E)

/-- The soundness of the batch check in the case where the honest copies of the tuples agree. -/
theorem batchCheckSound : BatchCheckSound prims K :=
  batchCheckSound_of_join prims K (batchCheckJoinOut prims K)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
