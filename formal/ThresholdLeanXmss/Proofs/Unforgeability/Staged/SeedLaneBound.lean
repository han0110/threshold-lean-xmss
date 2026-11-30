module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLane

/-!
# Proofs: the bound of the lane of the seeds from two bounds on the guesses

A forged opening is one more hash call of the adversary, at the commitment input that the verifier
reads. So the lane of an adversary with `q` own hash calls costs the guesses of an adversary with
`q + 1` own hash calls.

The reduction assumes the hidden-guess bound and the commitment-match bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

/-! ## The two kinds of guesses -/

/-- A hash call of the adversary at a point of a seed that it did not see.

The point is the commitment or the bottom base of key `e` with its seed, before `e` was opened.
It can also be the top base of key `b` with its top seed, before bottom tree `b` was given. -/
def HiddenGuess (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) : Prop :=
  ∃ before input output after, trace = before ++ Event.hash input output :: after ∧
    ((∃ e : UInt32, input = commitmentInput publicKey.publicKey.publicParam e (key.seed .bottom e) ∧
        ¬ Opened before e) ∨
      (∃ (e : UInt32) (suffix : Array UInt64),
        input = baseInput key.publicParam .bottom e (key.seed .bottom e) suffix ∧ ¬
            Opened before e) ∨
      (∃ (b : Fin (2 ^ LAYER_HEIGHT)) (suffix : Array UInt64),
        input = baseInput publicKey.publicKey.publicParam .top (UInt32.ofNat b.val)
          (key.seed .top (UInt32.ofNat b.val)) suffix ∧ ¬ TreeGiven before b))

/-- A hash call of the adversary at the commitment input of key `e` with another seed, whose
answer is the public commitment of `e`. -/
def CommitmentMatch (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) : Prop :=
  ∃ before input output after, trace = before ++ Event.hash input output :: after ∧
    ∃ (e : UInt32) (seed : Digest), seed ≠ key.seed .bottom e ∧
      input = commitmentInput publicKey.publicKey.publicParam e seed ∧
      publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output))

/-- A guess of a seed is a hidden guess or a match of a commitment. -/
theorem seedGuess_iff (key : IdealKey) (publicKey : PublicKeyA) (trace : List Event) :
    SeedGuess key publicKey trace ↔
      HiddenGuess key publicKey trace ∨ CommitmentMatch key publicKey trace := by
  constructor
  · rintro ⟨before, input, output, after, htrace, h | h | h | h⟩
    · exact .inl ⟨before, input, output, after, htrace, .inl h⟩
    · exact .inr ⟨before, input, output, after, htrace, h⟩
    · exact .inl ⟨before, input, output, after, htrace, .inr (.inl h)⟩
    · exact .inl ⟨before, input, output, after, htrace, .inr (.inr h)⟩
  · rintro (⟨before, input, output, after, htrace, h | h | h⟩ |
      ⟨before, input, output, after, htrace, h⟩)
    · exact ⟨before, input, output, after, htrace, .inl h⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inr (.inl h))⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inr (.inr h))⟩
    · exact ⟨before, input, output, after, htrace, .inr (.inl h)⟩

/-- A guess stays a guess when the trace goes on. -/
theorem SeedGuess.append {key : IdealKey} {publicKey : PublicKeyA} {trace : List Event}
    (h : SeedGuess key publicKey trace) (rest : List Event) :
    SeedGuess key publicKey (trace ++ rest) := by
  obtain ⟨before, input, output, after, rfl, h⟩ := h
  exact ⟨before, input, output, after ++ rest, by simp, h⟩

/-! ## One hash input tests one seed -/

/-- The first lane of the address of a commitment is `e + 2^32 hi_0(0) + 2^56 (7 + 32)`. -/
theorem toNat_commitmentAddress_lo (e : UInt32) :
    (commitmentAddress e).lo.toNat =
      e.toNat + 2 ^ 32 * (layerHi .bottom 0).val + 2 ^ 56 * (7 + 32 * 1) := by
  have hlo : e.toNat < 2 ^ 32 := e.toNat_lt_size
  have hhi := (layerHi .bottom 0).isLt
  simp only [commitmentAddress, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
    UInt32.toNat_toUInt64]
  generalize e.toNat = a at *
  generalize (layerHi .bottom 0).val = b at *
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  simp only [show UInt64.toNat 32 = 32 from rfl, show UInt64.toNat 56 = 56 from rfl,
    Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [Nat.or_comm a, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- No address of leanXMSS has the encoding of a commitment address, since its `mu` is 1. -/
theorem encode_ne_commitmentAddress (address : Address) (e : UInt32) :
    address.encode ≠ commitmentAddress e := by
  intro h
  have hlo := congrArg (fun x => x.lo.toNat) h
  simp only [Address.toNat_encode_lo, toNat_commitmentAddress_lo] at hlo
  have := address.lo.toNat_lt_size
  have := address.hi.isLt
  have := e.toNat_lt_size
  have := (layerHi .bottom 0).isLt
  have := address.tau.isLt
  have := address.mu.isLt
  simp only [UInt32.size] at *
  have htau : address.tau.val + 32 * address.mu.val = 7 + 32 * 1 := by omega
  cases address <;> simp [Address.tau, Address.mu] at htau
  omega

/-- A commitment input is no input of a tweakable hash of leanXMSS. -/
theorem commitmentInput_ne_thInput (publicParam publicParam' : PublicParam) (e : UInt32)
    (seed : Digest) (address : Address) (payload : Array UInt64) :
    commitmentInput publicParam e seed ≠ lanesBytes (thInput publicParam' address payload) := by
  intro h
  have h' : #[publicParam.lo, publicParam.hi, (commitmentAddress e).lo, (commitmentAddress e).hi] ++
      #[seed.lo, seed.hi, 0, 0] =
      #[publicParam'.lo, publicParam'.hi, address.encode.lo, address.encode.hi] ++ payload := by
    simpa [commitmentInput, thInput] using Hash.Keccak.lanesBytes_injective h
  obtain ⟨hprefix, -⟩ := Array.append_inj h' rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  refine encode_ne_commitmentAddress address e ?_
  cases hA : address.encode
  cases hC : commitmentAddress e
  rw [hA, hC] at hprefix
  simp_all

/-- A commitment input fixes its key and its seed. -/
theorem commitmentInput_inj {publicParam publicParam' : PublicParam} {e e' : UInt32}
    {seed seed' : Digest}
    (h : commitmentInput publicParam e seed = commitmentInput publicParam' e' seed') :
    e = e' ∧ seed = seed' := by
  have h := Hash.Keccak.lanesBytes_injective h
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq] at h
  obtain ⟨-, -, he, -, hlo, hhi, -⟩ := h
  refine ⟨?_, by cases seed; cases seed'; simp_all⟩
  have he := congrArg UInt64.toNat he
  simp only [toNat_commitmentAddress_lo] at he
  exact UInt32.toNat_inj.mp (by omega)

/-- A base input fixes its layer, its key and its seed. -/
theorem baseInput_inj {publicParam publicParam' : PublicParam} {layer layer' : Layer}
    {e e' : UInt32} {seed seed' : Digest} {suffix suffix' : Array UInt64}
    (h : baseInput publicParam layer e seed suffix = baseInput publicParam' layer' e'
        seed' suffix') :
    layer = layer' ∧ e = e' ∧ seed = seed' := by
  obtain ⟨-, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
  cases haddress
  refine ⟨rfl, rfl, ?_⟩
  cases seed
  cases seed'
  simp only [Hash.Keccak.Lanes2.toArray] at hpayload
  obtain ⟨hprefix, -⟩ := Array.append_inj hpayload rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  simp only [hprefix]

/-! ## The eager signer opens with the seed of the key -/

/-- `tree` keeps the ideal key. -/
theorem answerA_tree_key (st : StateA) (b : Fin (2 ^ LAYER_HEIGHT))
    (result : Option AnswerA × StateA)
    (h : result ∈ support (answerA Unforgeability.H st (.tree b) :
      OracleComp XmssSecurity.HashSpec _)) : result.2.key = st.key := by
  simp only [answerA, mem_support_bind_iff] at h
  obtain ⟨⟨tree, secretKey⟩, -, h⟩ := h
  split at h
  · rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  · obtain ⟨ends, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
    rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl

/-- A binding keeps the ideal key. -/
theorem bindWith_key (st : StateE) (leafIndex : LeafIndex) (message : Message) (next : StateE)
    (h : next ∈ support (st.bindWith (search Unforgeability.H) leafIndex message :
      OracleComp XmssSecurity.HashSpec _)) : next.key = st.key := by
  simp only [StateE.bindWith] at h
  split at h
  · rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  · obtain ⟨found, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
    rw [support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl

/-- **The eager signer keeps the ideal key, and an opening gives the seed of its leaf index.** -/
theorem answerEager_support (st : StateE) (request : RequestA) (result : Option AnswerA × StateE)
    (h : result ∈ support (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _)) :
    result.2.key = st.key ∧ ∀ e m answer, request = .opening e m → result.1 = some answer →
      answer = .opening e (st.key.seed .bottom e) := by
  cases request with
  | tree b =>
      simp only [answerEager, answerEagerWith, mem_support_bind_iff] at h
      obtain ⟨⟨answer, next⟩, hnext, h⟩ := h
      rw [support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨answerA_tree_key st.toStateA b _ hnext, fun _ _ _ h => nomatch h⟩
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ _ h => nomatch h⟩
      · obtain ⟨next, hnext, h⟩ := (mem_support_bind_iff _ _ _).1 h
        rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        refine ⟨bindWith_key st leafIndex message next hnext, fun e m answer hreq hanswer => ?_⟩
        cases hreq
        cases hanswer
        rfl
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h <;>
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith] at h
      split at h
      · rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun _ _ _ h => nomatch h⟩
      · obtain ⟨next, hnext, h⟩ := (mem_support_bind_iff _ _ _).1 h
        obtain ⟨⟨signed, secretKey⟩, -, h⟩ := (mem_support_bind_iff _ _ _).1 h
        rw [support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨bindWith_key st leafIndex message next hnext, fun _ _ _ h => nomatch h⟩

/-- Every opening of a trace gives the seed of its leaf index under `key`. -/
def OpensWith (key : IdealKey) (trace : List Event) : Prop :=
  ∀ e m answer, Event.request (.opening e m) (some answer) ∈ trace →
    answer = .opening e (key.seed .bottom e)

/-- **The traced run keeps the ideal key, and each opening of its trace gives the seed.** -/
theorem tracedImpl_support {α : Type}
    (oa : OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (st : StateE) (z : (α × StateE) × List Event)
    (hz : z ∈ support ((simulateQ tracedImpl oa).run st).run) :
    z.1.2.key = st.key ∧ OpensWith st.key z.2 := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
        mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨⟨⟨a, next⟩, first⟩, hfirst, z', hz', rfl⟩ := hz
      obtain ⟨hkey', hopens'⟩ := ih a next z' hz'
      have hstep : next.key = st.key ∧ OpensWith st.key first := by
        rcases t with (n | input) | request
        · simp [tracedImpl] at hfirst
          obtain ⟨rfl, rfl⟩ := hfirst
          exact ⟨rfl, fun _ _ _ h => nomatch h⟩
        · simp [tracedImpl] at hfirst
          obtain ⟨rfl, rfl⟩ := hfirst
          exact ⟨rfl, fun _ _ _ h => by simp at h⟩
        · simp [tracedImpl] at hfirst
          obtain ⟨hsign, rfl⟩ := hfirst
          have hmem : (a, next) ∈ support (answerEager Unforgeability.H st request :
              OracleComp XmssSecurity.HashSpec _) := by
            have h : (a, next) ∈ support (schemeEager.sign st request) := hsign
            simpa only [schemeEager, ← liftComp_eq_liftM, support_liftComp] using h
          obtain ⟨hkey, hopen⟩ := answerEager_support st request _ hmem
          refine ⟨hkey, fun e m answer h => ?_⟩
          simp only [List.mem_singleton, Event.request.injEq] at h
          exact hopen e m answer h.1.symm h.2.symm
      simp only [Prod.map, id]
      refine ⟨hkey'.trans hstep.1, fun e m answer hmem => ?_⟩
      rcases List.mem_append.1 hmem with hmem | hmem
      · exact hstep.2 e m answer hmem
      · rw [← hstep.1]
        exact hopens' e m answer hmem

/-! ## The forged opening as one more hash call -/

/-- The hash call at the commitment input of a forged opening. -/
def openingCall (publicKey : PublicKeyA) (forgery : SufCma.Forgery Message AnswerA) :
    OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA)
      (SufCma.Forgery Message AnswerA) :=
  match forgery.signature with
  | .opening e seed =>
      (fun _ => forgery) <$>
        (((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA).query
          (.inl (.inr (commitmentInput publicKey.publicKey.publicParam e seed))) :
            OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) _)
  | _ => pure forgery

/-- The adversary, then a hash call at the commitment input of its forged opening. -/
def withOpeningCall
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA)
    (publicKey : PublicKeyA) :
    OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA)
      (SufCma.Forgery Message AnswerA) :=
  adversary.main publicKey >>= openingCall publicKey

/-- The extended adversary makes one more own hash call. -/
theorem withOpeningCall_bound
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA)
    (publicKey : PublicKeyA) (q : ℕ)
    (h : IsQueryBoundP (adversary.main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) :
    IsQueryBoundP (withOpeningCall adversary publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) (q + 1) := by
  refine isQueryBoundP_bind h fun forgery _ => ?_
  unfold openingCall
  split
  · rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · simp

/-- A request of a trace is in the log of its requests. -/
theorem mem_requests_of_mem {trace : List Event} {request : RequestA} {answer : Option AnswerA}
    (h : Event.request request answer ∈ trace) : ⟨request, answer⟩ ∈ Event.requests trace := by
  induction trace with
  | nil => exact absurd h List.not_mem_nil
  | cons step trace ih =>
      rcases List.mem_cons.1 h with heq | hmem
      · subst heq
        exact List.mem_cons_self
      · have := ih hmem
        cases step <;> simp only [Event.requests] <;> first
          | exact this
          | exact List.mem_cons_of_mem _ this

/-- The traced run of the extended adversary is the traced run of the adversary, then the call. -/
theorem run_tracedImpl_withOpeningCall
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA)
    (publicKey : PublicKeyA) (st : StateE) :
    ((simulateQ tracedImpl (withOpeningCall adversary publicKey)).run st).run =
      ((simulateQ tracedImpl (adversary.main publicKey)).run st).run >>= fun z =>
        Prod.map id (z.2 ++ ·) <$>
          ((simulateQ tracedImpl (openingCall publicKey z.1.1)).run z.1.2).run := by
  simp only [withOpeningCall, simulateQ_bind, StateT.run_bind, WriterT.run_bind']

/-- The check of a forged opening is one hash call at its commitment input. -/
theorem checkForgery_opening (publicKey : PublicKeyA) (forgery : SufCma.Forgery Message AnswerA)
    (log : QueryLog (SufCma.SigningSpec RequestA AnswerA)) (e : LeafIndex) (seed : Digest)
    (h : forgery.signature = .opening e seed) :
    SufCma.checkForgery schemeEager publicKey (forgery, log) =
      (fun output => decide (AdmissibleA log ∧ ¬ SufCma.Returned schemeEager log forgery) &&
        decide (forgery.message = ⟨0, 0, 0, 0⟩ ∧
          publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output)))) <$>
        (liftM ((unifSpec + XmssSecurity.HashSpec).query
          (.inr (commitmentInput publicKey.publicKey.publicParam e seed))) :
            OracleComp (unifSpec + XmssSecurity.HashSpec) HashOutput) := by
  simp only [SufCma.checkForgery, h, schemeEager, schemeA, verifyA, commitment_eq]
  simp [HashSig.oracleHash, map_eq_bind_pure_comp]
  rfl

/-- The traced call of a forged opening is one hash call at its commitment input. -/
theorem run_tracedImpl_openingCall (publicKey : PublicKeyA)
    (forgery : SufCma.Forgery Message AnswerA) (st : StateE) (e : LeafIndex) (seed : Digest)
    (h : forgery.signature = .opening e seed) :
    ((simulateQ tracedImpl (openingCall publicKey forgery)).run st).run =
      (fun output => ((forgery, st),
        [Event.hash (commitmentInput publicKey.publicKey.publicParam e seed) output])) <$>
        (liftM ((unifSpec + XmssSecurity.HashSpec).query
          (.inr (commitmentInput publicKey.publicKey.publicParam e seed))) :
            OracleComp (unifSpec + XmssSecurity.HashSpec) HashOutput) := by
  simp only [openingCall, h]
  simp [tracedImpl]

/-- A winning forged opening with no guess before it is a guess at its own commitment input. -/
theorem seedGuess_of_won_opening {key : IdealKey} {publicKey : PublicKeyA} {trace : List Event}
    (hopens : OpensWith key trace) {forgery : SufCma.Forgery Message AnswerA} {e : LeafIndex}
    {seed : Digest} (hsig : forgery.signature = .opening e seed) (output : HashOutput)
    (hwon : (decide (AdmissibleA (Event.requests trace) ∧
        ¬ SufCma.Returned schemeEager (Event.requests trace) forgery) &&
      decide (forgery.message = ⟨0, 0, 0, 0⟩ ∧
        publicKey.commitments[e.toNat]? = some (halfOf 0 (ofOutputLanes output)))) = true) :
    SeedGuess key publicKey
      (trace ++ [Event.hash (commitmentInput publicKey.publicKey.publicParam e seed) output]) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwon
  obtain ⟨⟨-, hfresh⟩, hmessage, hcommitment⟩ := hwon
  refine ⟨trace, _, output, [], rfl, ?_⟩
  by_cases hseed : seed = key.seed .bottom e
  · subst hseed
    refine .inl ⟨e, rfl, fun ⟨m, answer, hmem⟩ => hfresh ?_⟩
    refine ⟨⟨.opening e m, some answer⟩, mem_requests_of_mem hmem, hmessage.symm, ?_⟩
    rw [hopens e m answer hmem, hsig]
  · exact .inr (.inl ⟨e, seed, hseed, rfl, hcommitment⟩)

/-- **The lane of an adversary is at most the guesses of the adversary with one more call.** -/
theorem laneEvent_le_seedGuess
    (adversary : SufCma.Adversary XmssSecurity.HashSpec RequestA Message PublicKeyA AnswerA) :
    Pr{let run ← laneRun adversary}[SeedLaneEvent run] ≤
      Pr{let run ← tracedRun (withOpeningCall adversary)}[SeedGuess run.1 run.2.1 run.2.2.2] := by
  have hbind : ∀ {σ γ δ : Type}
      (impl : QueryImpl (unifSpec + XmssSecurity.HashSpec) (StateT σ ProbComp))
      (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) γ)
      (f : γ → OracleComp (unifSpec + XmssSecurity.HashSpec) δ) (cache : σ),
      (simulateQ impl (oa >>= f)).run' cache =
        (simulateQ impl oa).run cache >>= fun z => (simulateQ impl (f z.1)).run' z.2 := by
    intros
    simp [StateT.run'_eq]
  unfold laneRun tracedRun SufCma.runIn
  simp only [SufCma.randomOracleModel, pure_bind]
  have hbindRun : ∀ {σ γ δ : Type}
      (impl : QueryImpl (unifSpec + XmssSecurity.HashSpec) (StateT σ ProbComp))
      (oa : OracleComp (unifSpec + XmssSecurity.HashSpec) γ)
      (f : γ → OracleComp (unifSpec + XmssSecurity.HashSpec) δ) (cache : σ),
      (simulateQ impl (oa >>= f)).run cache =
        (simulateQ impl oa).run cache >>= fun z => (simulateQ impl (f z.1)).run z.2 := by
    intros
    simp
  erw [hbind, hbind]
  refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _ fun keys hkeys => ?_
  rw [run_tracedImpl_withOpeningCall]
  erw [hbind, hbind, hbindRun]
  simp only [bind_assoc]
  refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _ fun run hrun => ?_
  have hopens := (tracedImpl_support _ _ _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hrun)).2
  obtain ⟨⟨⟨forgery, st'⟩, trace⟩, cache⟩ := run
  obtain ⟨⟨publicKey, st⟩, cache₀⟩ := keys
  have hpure : ∀ {γ δ : Type} (a : γ) (b : δ) (P : γ → Prop) (Q : δ → Prop), (P a → Q b) →
      Pr{let x ← (pure a : ProbComp γ)}[P x] ≤ Pr{let x ← (pure b : ProbComp δ)}[Q x] := by
    intro γ δ a b P Q h
    classical
    by_cases ha : P a
    · simp [ha, h ha]
    · simp [ha]
  cases hsig : forgery.signature with
  | opening e seed =>
      rw [checkForgery_opening _ _ _ e seed hsig, run_tracedImpl_openingCall _ _ _ e seed hsig,
        bind_map_left, Functor.map_map]
      erw [hbind]
      rw [simulateQ_map, StateT.run_map, bind_map_left]
      refine prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) _ _ _ _ _ fun z _ => ?_
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      refine hpure _ _ _ _ fun hevent => ?_
      rcases hevent with hguess | ⟨hwon, -⟩
      · exact hguess.append _
      · exact seedGuess_of_won_opening hopens hsig z.1 hwon
  | _ =>
      have hcall : openingCall publicKey forgery = pure forgery := by simp [openingCall, hsig]
      rw [hcall]
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', map_pure, StateT.run'_eq]
      classical
      by_cases hguess : SeedGuess st.key publicKey trace
      · simp only [pure_bind, prEvent_pure]
        split_ifs with h
        · exact prEvent_le_one _
        · exact absurd (hguess.append _) h
      · refine le_of_eq_of_le ((prEvent_eq_zero_iff _ _).2 fun x hx => ?_) zero_le
        have hx' : ∃ won, (st.key, publicKey, trace, forgery, won) = x := by
          simp at hx
          rcases hx with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
        obtain ⟨won, rfl⟩ := hx'
        rintro (h | ⟨-, e, seed, h⟩)
        · exact hguess h
        · rw [hsig] at h
          exact nomatch h

/-! ## The bound of the lane from two bounds on the guesses -/

/-- **Hidden guesses cost `q / 2^128`.**

An adversary with at most `q` own hash calls hits a point of a seed that it did not see. -/
def HiddenGuessBound : Prop :=
  ∀ {α : Type} (q : ℕ)
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α),
    (∀ publicKey, IsQueryBoundP (main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
      Pr{let run ← tracedRun main}[HiddenGuess run.1 run.2.1 run.2.2.2] ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

/-- **Matches of a commitment cost `q / 2^128`.**

An adversary with at most `q` own hash calls finds another seed with the public commitment. -/
def CommitmentMatchBound : Prop :=
  ∀ {α : Type} (q : ℕ)
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α),
    (∀ publicKey, IsQueryBoundP (main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) →
      Pr{let run ← tracedRun main}[CommitmentMatch run.1 run.2.1 run.2.2.2] ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

/-- The two bounds give `2q / 2^128` for the guesses of a seed. -/
theorem seedGuess_le (hhidden : HiddenGuessBound) (hmatch : CommitmentMatchBound) {α : Type}
    (q : ℕ)
    (main : PublicKeyA →
      OracleComp ((unifSpec + XmssSecurity.HashSpec) + SufCma.SigningSpec RequestA AnswerA) α)
    (hq : ∀ publicKey, IsQueryBoundP (main publicKey)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) :
    Pr{let run ← tracedRun main}[SeedGuess run.1 run.2.1 run.2.2.2] ≤
      ((2 * q : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  simp only [seedGuess_iff]
  refine (prEvent_or_le _ _ _).trans ?_
  refine (add_le_add (hhidden q main hq) (hmatch q main hq)).trans_eq ?_
  push_cast
  ring

/-- **The two bounds on the guesses give the bound of the lane.** -/
theorem seedLaneBound_of (hhidden : HiddenGuessBound) (hmatch : CommitmentMatchBound) :
    SeedLaneBound := by
  intro q adversary hhash _
  refine (laneEvent_le_seedGuess adversary).trans ?_
  refine (seedGuess_le hhidden hmatch (q + 1) _
    fun publicKey => withOpeningCall_bound adversary publicKey q (hhash publicKey)).trans_eq ?_
  simp only [seedLaneConstant]
  ring_nf

end LeanXmssStaged
