module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatch

/-!
# Proofs: the matches of a commitment on the traced run

Key generation caches the commitment of each key with its seed. The trace of a run agrees with
its cache. So the matches of a commitment on the traced run cost `q / 2^128`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)

variable {publicParam : PublicParam} {seed : UInt32 → Digest}

/-! ## Key generation caches each commitment -/

section KeyGen

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- A run of the random oracle only extends its cache. -/
theorem le_of_mem_support_randomOracle {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    {cache : XmssSecurity.HashSpec.QueryCache} {z : β × XmssSecurity.HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache)) :
    cache ≤ z.2 :=
  QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching _ oa hz

/-- **Entries computed in order keep a relation that later calls cannot break.** -/
theorem mem_support_ofFnInOrder_rel {β : Type} : ∀ (k : ℕ) (f : Fin k → OracleComp
    XmssSecurity.HashSpec β)
    (R : Fin k → β → XmssSecurity.HashSpec.QueryCache → Prop),
    (∀ i b c c', R i b c → c ≤ c' → R i b c') →
    (∀ i c z, z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle (f i)).run c) →
      R i z.1 z.2) →
    ∀ c z, z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (HashSig.ofFnInOrder k f)).run c) → ∀ i, R i z.1[i] z.2
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, f, R, hmono, hf, c, z, hz, i => by
      rw [HashSig.ofFnInOrder_succ] at hz
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨head, c₁⟩, hhead, ⟨tail, c₂⟩, htail, rfl⟩ := hz
      have hrest := mem_support_ofFnInOrder_rel k (fun j => f j.succ) (fun j => R j.succ)
        (fun j => hmono j.succ) (fun j => hf j.succ) c₁ (tail, c₂) htail
      cases i using Fin.cases with
      | zero =>
          refine hmono 0 _ _ _ ?_ (show c₁ ≤ c₂ from le_of_mem_support_randomOracle _ htail)
          simpa using hf 0 c _ hhead
      | succ j => simpa [Vector.getElem_cast, Vector.getElem_append] using hrest j

/-- A commitment caches its input with the answer whose first half it returns. -/
theorem mem_support_commitment (publicParam : PublicParam) (e : UInt32) (s : Digest)
    (cache : XmssSecurity.HashSpec.QueryCache) (z : Digest × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (commitment Unforgeability.H publicParam e s)).run cache)) :
    ∃ o, z.2 (commitmentInput publicParam e s) = some o ∧ z.1 = halfOf 0 (ofOutputLanes o) := by
  rw [commitment_eq] at hz
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨⟨o, c'⟩, ho, rfl⟩ := hz
  refine ⟨o, ?_, rfl⟩
  simp only [HashSig.oracleHash, HasQuery.query, simulateQ_spec_query] at ho
  have hcache := QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl ho
  dsimp only at hcache ⊢
  rw [hcache]
  exact QueryCache.cacheQuery_self _ _ _

/-- **Key generation has `P` of the key, keeps the key, and caches each commitment input with the
answer whose first half is the public commitment.** -/
theorem mem_support_keyGenFromIdeal (key : IdealKey) (cache : XmssSecurity.HashSpec.QueryCache)
    (z : (PublicKeyA × StateA) × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (keyGenFromIdeal Unforgeability.H key)).run cache)) :
    z.1.1.publicKey.publicParam = key.publicParam ∧ z.1.2.key = key ∧
      ∀ e : UInt32, ∃ o, z.2 (commitmentInput key.publicParam e (key.seed .bottom e)) = some o ∧
        z.1.1.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o)) := by
  simp only [keyGenFromIdeal, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨publicKey, secretKey⟩, c₁⟩, hkeys, ⟨ends, c₂⟩, -, ⟨commitments, c₃⟩, hcommit, rfl⟩ := hz
  have hparam : publicKey.publicParam = key.publicParam := by
    simp only [Internal.keyGenFrom, publicParamOf, IdealKey.prf, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hkeys
    obtain ⟨x, -, h⟩ := hkeys
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    rfl
  refine ⟨hparam, rfl, fun e => ?_⟩
  have hrel := mem_support_ofFnInOrder_rel UInt32.size _
    (fun i d c => ∃ o, c (commitmentInput publicKey.publicParam (UInt32.ofNat i.val)
      (key.seed .bottom (UInt32.ofNat i.val))) = some o ∧ d = halfOf 0 (ofOutputLanes o))
    (fun i d c c' ⟨o, ho, hd⟩ hle => ⟨o, hle ho, hd⟩)
    (fun i c z hz => mem_support_commitment _ _ _ c z hz) c₂ (commitments, c₃) hcommit
    ⟨e.toNat, e.toNat_lt_size⟩
  obtain ⟨o, ho, hd⟩ := hrel
  refine ⟨o, ?_, ?_⟩
  · have he : UInt32.ofNat e.toNat = e := UInt32.ofNat_toNat
    rw [he] at ho
    rwa [hparam] at ho
  · exact (Vector.getElem?_eq_getElem e.toNat_lt_size).trans (congrArg some hd)

end KeyGen

section Run

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## The trace agrees with the cache -/

/-- A lifted computation of the hash oracle runs in the random oracle model as in the random
oracle. -/
theorem run_romImpl_liftM {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    (cache : XmssSecurity.HashSpec.QueryCache) :
    (simulateQ XmssSecurity.HashSpec.romImpl
      (liftM oa : OracleComp (unifSpec + XmssSecurity.HashSpec) β)).run cache =
      (simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache := by
  rw [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_right]

/-- A run of the random oracle model only extends its cache. -/
theorem le_of_mem_support_romImpl {β : Type} (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) β)
    {cache : XmssSecurity.HashSpec.QueryCache} {z : β × XmssSecurity.HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.romImpl oa).run cache)) : cache ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching _ oa hz

/-- **Each hash call of the trace is in the final cache with its answer.** -/
theorem tracedImpl_hash_cached {α : Type}
    (oa : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (st : StateE) (cache : XmssSecurity.HashSpec.QueryCache)
    (z : ((α × StateE) × List Event) × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.romImpl
      ((simulateQ tracedImpl oa).run st).run).run cache)) :
    ∀ input output, Event.hash input output ∈ z.1.2 → z.2 input = some output := by
  induction oa using OracleComp.inductionOn generalizing st cache z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      intro _ _ h
      exact absurd h List.not_mem_nil
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        mem_support_bind_iff] at hz
      obtain ⟨⟨⟨⟨a, next⟩, first⟩, c₁⟩, hfirst, hz⟩ := hz
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨⟨y, c₂⟩, hy, rfl⟩ := hz
      have hrest := ih a next c₁ (y, c₂) hy
      have hfirst' : ∀ input output, Event.hash input output ∈ first → c₁ input = some output := by
        have hsource := mem_support_of_mem_support_simulateQ_run _ _ _ hfirst
        rcases t with (n | input) | request
        · simp [tracedImpl] at hsource
          obtain ⟨-, rfl⟩ := hsource
          intro _ _ h
          exact absurd h List.not_mem_nil
        · simp [tracedImpl] at hfirst
          obtain ⟨hro, -, rfl⟩ := hfirst
          have hcache : c₁ = cache.cacheQuery input a :=
            QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl (t := input) (z := (a, c₁))
              (by exact hro)
          intro x o hmem
          simp only [List.mem_singleton, Event.hash.injEq] at hmem
          obtain ⟨rfl, rfl⟩ := hmem
          rw [hcache]
          exact QueryCache.cacheQuery_self _ _ _
        · simp [tracedImpl] at hsource
          obtain ⟨-, rfl⟩ := hsource
          intro _ _ h
          simp at h
      intro input output hmem
      rcases List.mem_append.1 hmem with hmem | hmem
      · exact le_of_mem_support_romImpl _ hy (hfirst' input output hmem)
      · exact hrest input output hmem

/-! ## The calls of the traced run -/

/-- A lifted computation of the hash oracle keeps a bound at the points of `p`. -/
theorem isQueryBoundP_liftM_otherCommitment {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    (h : IsQueryBoundP oa (IsOtherCommitment publicParam seed) 0) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + XmssSecurity.HashSpec) β)
      (IsOtherCommitmentQuery publicParam seed) 0 := by
  rw [← liftComp_eq_liftM]
  exact IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) h

/-- **The traced run makes at most the own hash calls of the adversary at commitment inputs with
another seed.** -/
theorem isQueryBoundP_tracedImpl {α : Type}
    (oa : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (q : ℕ) (hq : IsQueryBoundP oa (SufCma.IsAdversaryHash XmssSecurity.HashSpec
        RequestA AnswerA) q)
    (st : StateE) :
    IsQueryBoundP ((simulateQ tracedImpl oa).run st).run
      (IsOtherCommitmentQuery publicParam seed) q := by
  classical
  have hp : ∀ publicParam' address payload,
      ¬ IsOtherCommitment publicParam seed
        (Hash.Keccak.lanesBytes (thInput publicParam' address payload)) :=
    fun publicParam' address payload h => by
      obtain ⟨e, s, -, h⟩ := h
      exact commitmentInput_ne_thInput publicParam publicParam' e s address payload h.symm
  rw [isQueryBoundP_iff_isChargeBound] at hq ⊢
  refine isChargeBound_run_simulateQ tracedImpl (fun t s => ?_) hq st
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | input) | request
  · simp [tracedImpl, SufCma.IsAdversaryHash, SignatureAlg.IsHashQuery, IsOtherCommitmentQuery]
  · simp [tracedImpl, SufCma.IsAdversaryHash, SignatureAlg.IsHashQuery]
  · simp only [tracedImpl, StateT.run_mk, WriterT.run_mk, isQueryBoundP_map_iff,
      SufCma.IsAdversaryHash, SignatureAlg.IsHashQuery, ite_false]
    exact isQueryBoundP_liftM_otherCommitment _
      (isQueryBoundP_answerEager (IsOtherCommitment publicParam seed) hp s request)

/-- The facts of key generation that a match of a commitment needs. -/
def KeyGenFacts (key : IdealKey) (z : (PublicKeyA × StateA) × XmssSecurity.HashSpec.QueryCache) :
    Prop :=
  z.1.1.publicKey.publicParam = key.publicParam ∧ z.1.2.key = key ∧
    ∀ e : UInt32, ∃ o, z.2 (commitmentInput key.publicParam e (key.seed .bottom e)) = some o ∧
      z.1.1.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes o))

/-- **A key generation with these facts and no call at another seed bounds the matches.** -/
theorem prEvent_commitmentMatch_le_of_keyGen {α : Type} (key : IdealKey)
    (keyGen : OracleComp XmssSecurity.HashSpec (PublicKeyA × StateA))
    (hfacts : ∀ cache z, z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
        keyGen).run cache) →
      KeyGenFacts key z)
    (hcalls : IsQueryBoundP keyGen (IsOtherCommitment key.publicParam (key.seed .bottom)) 0)
    (q : ℕ)
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (hq : ∀ publicKey, IsQueryBoundP (main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) :
    Pr{let x ← (simulateQ XmssSecurity.HashSpec.romImpl (do
        let a ← (liftM keyGen : OracleComp (unifSpec + XmssSecurity.HashSpec) _)
        let r ← ((simulateQ tracedImpl (main a.1)).run
          { toStateA := a.2, found := fun _ => none }).run
        pure (a.2.key, a.1, r.1.1, r.2))).run ∅}[CommitmentMatch x.1.1 x.1.2.1 x.1.2.2.2] ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  have hbindRun : ∀ {σ γ δ : Type}
      (impl : QueryImpl (unifSpec + XmssSecurity.HashSpec) (StateT σ ProbComp))
      (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) γ)
      (f : γ → OracleComp (unifSpec + XmssSecurity.HashSpec) δ) (cache : σ),
      (simulateQ impl (oa >>= f)).run cache =
        (simulateQ impl oa).run cache >>= fun z => (simulateQ impl (f z.1)).run z.2 := by
    intros
    simp
  refine (prEvent_mono_of_support _ _ (fun z => CacheMatch key.publicParam (key.seed .bottom) z.2)
    ?_).trans ((prEvent_cacheMatch_le (publicParam := key.publicParam) (seed := key.seed .bottom)
      _ q ?_ ∅ ?_).trans ?_)
  · intro z hz hmatch
    rw [hbindRun] at hz
    obtain ⟨⟨keys, c₁⟩, hkeys, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    rw [hbindRun] at hz
    obtain ⟨⟨run, c₂⟩, hrun, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rw [run_romImpl_liftM] at hkeys
    obtain ⟨hparam, hkey, hcommitments⟩ := hfacts ∅ _ hkeys
    have hcached := tracedImpl_hash_cached _ _ _ _ hrun
    have hle := le_of_mem_support_romImpl _ hrun
    obtain ⟨before, input, output, after, htrace, e, s, hs, rfl, hcommit⟩ := hmatch
    dsimp only at hkey hparam hcommit htrace hcached
    rw [hkey] at hs
    obtain ⟨o', ho', hcommit'⟩ := hcommitments e
    rw [hcommit'] at hcommit
    refine ⟨e, s, output, o', hs, ?_, hle ho', (Option.some.inj hcommit).symm⟩
    rw [← hparam]
    exact hcached _ _ (by rw [htrace]; simp)
  · exact (isQueryBoundP_bind (n := 0) (m := q) (isQueryBoundP_liftM_otherCommitment _ hcalls)
      fun keys _ => isQueryBoundP_bind (n := q) (m := 0) (isQueryBoundP_tracedImpl (main _) q
        (hq _) _) fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
  · rintro ⟨_, _, _, _, _, h, -⟩
    simp at h
  · simp [waiting]

/-! ## The bound of the matches of a commitment -/

/-- **Matches of a commitment cost `q / 2^128`.** -/
theorem commitmentMatchBound : CommitmentMatchBound := by
  intro α q main hq
  unfold tracedRun SufCma.runIn
  simp only [SufCma.randomOracleModel, pure_bind, keyGenE, schemeA, map_bind, bind_assoc]
  have hbind : ∀ {σ γ δ : Type}
      (impl : QueryImpl (unifSpec + XmssSecurity.HashSpec) (StateT σ ProbComp))
      (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) γ)
      (f : γ → OracleComp (unifSpec + XmssSecurity.HashSpec) δ) (cache : σ),
      (simulateQ impl (oa >>= f)).run' cache =
        (simulateQ impl oa).run cache >>= fun z => (simulateQ impl (f z.1)).run' z.2 := by
    intros
    simp [StateT.run'_eq]
  erw [hbind]
  rw [OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  refine prEvent_bind_le_of_forall_le (m := ProbComp) _ _ _ fun key => ?_
  rw [StateT.run'_eq, prEvent_map, bind_map_left]
  dsimp only
  have hp : ∀ publicParam' address payload, ¬ IsOtherCommitment key.publicParam
      (key.seed .bottom) (Hash.Keccak.lanesBytes (thInput publicParam' address payload)) :=
    fun publicParam' address payload h => by
      obtain ⟨e, s, -, h⟩ := h
      exact commitmentInput_ne_thInput _ publicParam' e s address payload h.symm
  have hcommit : ∀ publicParam' e, ¬ IsOtherCommitment key.publicParam (key.seed .bottom)
      (commitmentInput publicParam' e (key.seed .bottom e)) := by
    rintro publicParam' e ⟨e', s, hs, h⟩
    obtain ⟨rfl, rfl⟩ := commitmentInput_inj h
    exact hs rfl
  exact prEvent_commitmentMatch_le_of_keyGen key _ (mem_support_keyGenFromIdeal key)
    (isQueryBoundP_keyGenFromIdeal _ hp key hcommit) q main hq

/-- **The lane of the seeds costs `(2q + 2) / 2^128` once hidden guesses cost `q / 2^128`.** -/
theorem seedLaneBound_of_hiddenGuessBound (hhidden : HiddenGuessBound) : SeedLaneBound :=
  seedLaneBound_of hhidden commitmentMatchBound

end Run

end LeanXmssStaged
