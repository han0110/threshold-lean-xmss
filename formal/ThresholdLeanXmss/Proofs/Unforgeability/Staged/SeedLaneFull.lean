module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun
public import EthLib.Cryptography.Proofs.HashSig.ProgrammedTable

/-!
# Proofs: the full programmed run of the lane of the seeds

The full programmed run programs the bottom bases and the top bases.
Key generation can plant uniform commitments.
`SeedTransport` states the remaining comparison for a winning signature with no seed guess.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (Lanes4 lanesBytes)

/-! ## Programmed top bases -/

/-- One full answer for the top base of each bottom tree.

A run draws the words once. So a failed grind, a `sign` before `tree`, a repetition and an eviction
all read the same word. -/
abbrev TopWords := Fin (2 ^ LAYER_HEIGHT) → HashOutput

instance : SampleableType TopWords := SampleableType.ofFintype TopWords

/-- The input of the top base of tree `b` with its top seed, for some suffix. -/
def IsTopBaseInput (key : IdealKey) (b : Fin (2 ^ LAYER_HEIGHT)) (input : Array UInt64) : Prop :=
  ∃ suffix : Array UInt64, input = thInput key.publicParam (.rnd .top (UInt32.ofNat b.val))
    ((key.seed .top (UInt32.ofNat b.val)).toArray ++ suffix)

open Classical in
/-- The hash of the signer with programmed top bases.

At the top base of tree `b` with its top seed, the answer is `words b`, written into the cache.
The signer hashes the top base of `b` only with the root of `b` as its suffix.
Every other input goes to the random oracle. -/
def hashWithTopWords (key : IdealKey) (words : TopWords) (input : Array UInt64) :
    StateT XmssSecurity.HashSpec.QueryCache ProbComp Lanes4 :=
  if h : ∃ b, IsTopBaseInput key b input then do
    modify fun cache => cache.cacheQuery (lanesBytes input) (words (Classical.choose h))
    pure (ofOutputLanes (words (Classical.choose h)))
  else romHash input

/-- The oracles of the adversary with the eager handler, programmed bottom bases and programmed
top bases. -/
def fullProgrammedImpl (words : TopWords) :
    QueryImpl ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA)
      (StateT StateE (WriterT (QueryLog (SufCma.SigningSpec RequestA AnswerA))
        (StateT XmssSecurity.HashSpec.QueryCache ProbComp)))
  | .inl t => StateT.lift (WriterT.mk ((fun u => (u, [])) <$> XmssSecurity.HashSpec.romImpl t))
  | .inr request => StateT.mk fun st => WriterT.mk
      ((fun result => (result, [⟨request, result.1⟩])) <$>
        answerEagerWith (hashWithTopWords st.key words) programmedSearch st request)

/-- The run of `gameRun schemeEager` with programmed bottom and top bases.

The top words are drawn once, before key generation. -/
def fullProgrammedRun {α β : Type}
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (post : PublicKeyA → α × QueryLog (SufCma.SigningSpec RequestA AnswerA) →
      OracleComp (unifSpec + XmssSecurity.HashSpec) β) :
    ProbComp β := do
  let words ← $ᵗ TopWords
  let ((publicKey, st), cache) ← (simulateQ XmssSecurity.HashSpec.romImpl keyGenE).run ∅
  let (((output, _), log), cache) ←
    (((simulateQ (fullProgrammedImpl words) (main publicKey)).run st).run).run cache
  (simulateQ XmssSecurity.HashSpec.romImpl (post publicKey (output, log))).run' cache

/-! ## Planted commitments -/

/-- Key generation up to the commitments. It gives the key pair and the chain ends of the top
keys. -/
def keyGenBeforeCommitments (key : IdealKey) :
    OracleComp XmssSecurity.HashSpec (PublicKey × SecretKey × Vector (Vector Digest V)
        (2 ^ LAYER_HEIGHT)) := do
  let (publicKey, secretKey) ← Internal.keyGenFrom Unforgeability.H
      (key.prf Unforgeability.H) ⟨0, 0, 0, 0⟩
  let ends ← ofFnInOrder (2 ^ LAYER_HEIGHT) fun b =>
    chainEnds Unforgeability.H publicKey.publicParam (key.prf Unforgeability.H) .top
        (UInt32.ofNat b.val)
  pure (publicKey, secretKey, ends)

/-- The commitment input of each bottom key. -/
def commitmentInputs (publicParam : PublicParam) (key : IdealKey) : Fin UInt32.size → HashInput :=
  fun e => commitmentInput publicParam (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val))

/-- Key generation with planted commitments, with its final cache.

Each commitment is the first half of a uniform full answer. The cache keeps the full answer at the
commitment input, so the hidden half stays consistent with later calls. -/
def plantedKeyGen : ProbComp ((PublicKeyA × StateE) × XmssSecurity.HashSpec.QueryCache) := do
  let key ← sampleIdealKey
  let ((publicKey, secretKey, ends), cache) ←
    (simulateQ XmssSecurity.HashSpec.romImpl
      (liftM (keyGenBeforeCommitments key) : OracleComp (unifSpec + XmssSecurity.HashSpec) _)).run ∅
  let words ← $ᵗ (Fin UInt32.size → HashOutput)
  pure ((⟨publicKey, ends, Vector.ofFn fun e => halfOf 0 (ofOutputLanes (words e))⟩,
      ⟨⟨key, secretKey, fun _ => none⟩, fun _ => none⟩),
    HashSig.cacheFin cache (commitmentInputs publicKey.publicParam key) words)

/-- **Key generation in the random oracle is key generation with planted commitments.**

The commitment inputs are distinct, and no earlier call of key generation reads one. -/
def PlantedCommitments : Prop :=
  (simulateQ XmssSecurity.HashSpec.romImpl keyGenE).run ∅ =ᵈ plantedKeyGen

/-! ## The transport target -/

/-- The check of the forgery, with the forgery in the output. -/
def checkWithForgery (publicKey : PublicKeyA)
    (y : SufCma.Forgery Message AnswerA × QueryLog (SufCma.SigningSpec RequestA AnswerA)) :
    OracleComp (unifSpec + XmssSecurity.HashSpec) (SufCma.Forgery Message AnswerA × Bool) :=
  (fun won => (y.1, won)) <$> SufCma.checkForgery schemeEager publicKey y

/-- **A winning signature with no guess of a seed transports to the full programmed run.**

With it, the bound of a signature win adds `Pr[SeedLaneEvent]` once, and not also
`Pr[SeedGuess]`. -/
def SeedTransport : Prop :=
  ∀ adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA,
    Pr{let r ← laneRun adversary}[r.2.2.2.2 = true ∧
        (∃ s, r.2.2.2.1.signature = .signature s) ∧ ¬ SeedGuess r.1 r.2.1 r.2.2.1] ≤
      Pr{let b ← fullProgrammedRun adversary.main checkWithForgery}[b.2 = true ∧
        ∃ s, b.1.signature = .signature s]

/-! ## Planted commitments at fresh inputs -/

section Planted

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- Distinct bottom keys have distinct commitment inputs. -/
theorem commitmentInputs_injective (publicParam : PublicParam) (key : IdealKey) :
    Function.Injective (commitmentInputs publicParam key) := by
  intro i j h
  obtain ⟨he, -⟩ := commitmentInput_inj h
  have := congrArg UInt32.toNat he
  rw [UInt32.toNat_ofNat_of_lt' i.isLt, UInt32.toNat_ofNat_of_lt' j.isLt] at this
  exact Fin.ext this

/-- **At fresh inputs, the commitments of key generation are planted uniform words.** -/
theorem run_commitments_fresh (publicParam : PublicParam) (key : IdealKey)
    (cache : XmssSecurity.HashSpec.QueryCache)
    (hfresh : ∀ e, cache (commitmentInputs publicParam key e) = none) :
    (simulateQ XmssSecurity.HashSpec.randomOracle (HashSig.ofFnInOrder UInt32.size fun e =>
        commitment Unforgeability.H publicParam (UInt32.ofNat e.val)
          (key.seed .bottom (UInt32.ofNat e.val)))).run cache =ᵈ
      (fun words : Fin UInt32.size → HashOutput =>
        (Vector.ofFn fun e => halfOf 0 (ofOutputLanes (words e)),
          HashSig.cacheFin cache (commitmentInputs publicParam key) words)) <$>
        ($ᵗ (Fin UInt32.size → HashOutput)) := by
  simp only [commitment_eq]
  rw [HashSig.ofFnInOrder_eq_sequenceFin, simulateQ_map, StateT.run_map]
  change _ <$> (simulateQ XmssSecurity.HashSpec.randomOracle (HashSig.sequenceFin fun e =>
    (liftM (XmssSecurity.HashSpec.query (commitmentInputs publicParam key e)) :
      OracleComp XmssSecurity.HashSpec HashOutput))).run cache =ᵈ _
  rw [HashSig.run_sequenceFin_fresh _ (commitmentInputs_injective publicParam key) cache hfresh]
  simp only [bind_pure_comp, Functor.map_map]
  exact (HashSig.evalDist_sequenceFin_uniform (R := HashOutput) UInt32.size).map _

/-- A run of the random oracle with no call at a point of `p` caches no point of `p`. -/
theorem cache_eq_none_of_mem_support_randomOracle {β : Type} (p : HashInput → Prop)
    [DecidablePred p] (oa : OracleComp XmssSecurity.HashSpec β) (h : IsQueryBoundP oa p 0)
    (cache : XmssSecurity.HashSpec.QueryCache) (hcache : ∀ x, p x → cache x = none)
    (z : β × XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle oa).run cache)) :
    ∀ x, p x → z.2 x = none := by
  induction oa using OracleComp.inductionOn generalizing cache z with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hcache
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      obtain ⟨ht, hk⟩ := h
      have ht : ¬ p t := by simpa using ht
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨u, c'⟩, hu, hz⟩ := hz
      have hc' : c' = cache.cacheQuery t u :=
        QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl (t := t) (z := (u, c')) hu
      refine ih u (by simpa [ht] using hk u) c' (fun x hx => ?_) z hz
      have hne : x ≠ t := fun hxt => ht (hxt ▸ hx)
      rw [hc', QueryCache.cacheQuery_of_ne _ _ hne]
      exact hcache x hx

/-- Key generation before the commitments calls no commitment input. -/
theorem cache_keyGenBeforeCommitments (key : IdealKey)
    (z : (PublicKey × SecretKey × Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) ×
      XmssSecurity.HashSpec.QueryCache)
    (hz : z ∈ support ((simulateQ XmssSecurity.HashSpec.randomOracle
      (keyGenBeforeCommitments key)).run ∅)) (e : Fin UInt32.size) :
    z.2 (commitmentInputs z.1.1.publicParam key e) = none := by
  classical
  let p : HashInput → Prop := fun x => ∃ publicParam e s, x = commitmentInput publicParam e s
  have hp : ∀ publicParam address payload,
      ¬ p (Hash.Keccak.lanesBytes (thInput publicParam address payload)) := by
    rintro publicParam address payload ⟨publicParam', e, s, h⟩
    exact commitmentInput_ne_thInput publicParam' publicParam e s address payload h.symm
  have hcalls : IsQueryBoundP (keyGenBeforeCommitments key) p 0 :=
    isQueryBoundP_bind_zero _ _ (isQueryBoundP_keyGenFrom p hp key _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        isQueryBoundP_chainEnds p hp key _ _ _) fun _ => isQueryBoundP_pure _ _ _
  exact cache_eq_none_of_mem_support_randomOracle p _ hcalls ∅ (fun _ _ => rfl) z hz _
    ⟨_, _, _, rfl⟩

/-- Key generation is key generation before the commitments, then the commitments. -/
theorem keyGenFromIdeal_eq (key : IdealKey) :
    keyGenFromIdeal Unforgeability.H key = keyGenBeforeCommitments key >>= fun r =>
      (fun commitments => ((⟨r.1, r.2.2, commitments⟩ : PublicKeyA),
        (⟨key, r.2.1, fun _ => none⟩ : StateA))) <$>
        HashSig.ofFnInOrder UInt32.size fun e => commitment Unforgeability.H r.1.publicParam
          (UInt32.ofNat e.val) (key.seed .bottom (UInt32.ofNat e.val)) := by
  simp only [keyGenFromIdeal, keyGenBeforeCommitments, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  rfl

/-- **Key generation in the random oracle is key generation with planted commitments.** -/
theorem plantedCommitments : PlantedCommitments := by
  unfold PlantedCommitments plantedKeyGen keyGenE
  simp only [schemeA, simulateQ_map, StateT.run_map, simulateQ_bind, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
  refine EvalDistEq.bind_right _ fun key => ?_
  rw [run_romImpl_liftM, run_romImpl_liftM, keyGenFromIdeal_eq]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hfresh := cache_keyGenBeforeCommitments key z hz
  rw [simulateQ_map, StateT.run_map]
  refine (((run_commitments_fresh _ key _ hfresh).map _).map _).trans (EvalDistEq.of_eq ?_)
  simp only [Functor.map_map, bind_pure_comp]

end Planted

end LeanXmssStaged
