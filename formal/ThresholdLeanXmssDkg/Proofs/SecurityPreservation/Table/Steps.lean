module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Coupling
public import ThresholdLeanXmssDkg.Proofs.Transport.Forger

/-!
# One operation of the forger against the typed world

`typedImage` sees the tables of the forger and the cache of the signing game as the log and the
caches of the typed world. Each operation of the forger and its counterpart in the world give the
same run under this image.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {C : Committee}

/-! ## The image of the typed world -/

/-- The log and the caches of the typed world from the tables of the forger and the cache `s` of
the signing game. -/
def typedImage (ts : TableState C) (s : HashSpec.QueryCache) :
    CallLog (DkgSpec C) × ((DkgSpec C).QueryCache × HiddenCache C) :=
  (ts.typedLog.map fun e => ⟨.inr e.1, e.2⟩,
    (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, ts.typed), ts.streams))

/-! ## The runs of the forger -/

section Forger

variable {fixed : HashSpec.QueryCache} {H : Tsig.Hash C (OracleComp SetupSpec)}
  {dealt : Dealt C (OracleComp SetupSpec)}

theorem run_simulateQ_tsigImpl_toForger {α : Type} (oa : OracleComp SetupSpec α)
    (st : TsigState C) :
    (simulateQ (tsigImpl H dealt) (simulateQ toForger oa)).run st = (fun a => (a, st)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    have hq : (simulateQ (tsigImpl H dealt) (toForger (C := C) t)).run st =
        (fun a => (a, st)) <$> (liftM (SetupSpec.query t) : OracleComp SetupSpec _) := by
      simp [toForger, tsigImpl]
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun u => ih u st

theorem semR_liftSetup {α : Type} (x : SetupM C α) (ts : TableState C) (st : TsigState C)
    (s : HashSpec.QueryCache) :
    semR fixed H dealt (liftSetup x) ts st s =
      (fun z => ((z.1, st), z.2)) <$> (simulateQ (localAnswer fixed) (x.run ts)).run s := by
  simp [semR, liftSetup, run_simulateQ_tsigImpl_toForger, simulateQ_map, StateT.run_map]

theorem semR_operatorCall (request : Tsig.Request C) (ts : TableState C) (st : TsigState C)
    (s : HashSpec.QueryCache) :
    semR fixed H dealt (operatorCall request) ts st s =
      (fun z => (((z.1.1, ts), z.1.2), z.2)) <$>
        (simulateQ (localAnswer fixed) ((tsigOracles H dealt request).run st)).run s := by
  simp [semR, operatorCall, tsigImpl, StateT.run_lift, simulateQ_map, StateT.run_map]

theorem liftSetup_simulateQ {κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (SetupM C))
    {α : Type} (oa : OracleComp spec α) :
    liftSetup (simulateQ impl oa) = simulateQ (fun t => liftSetup (impl t)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftSetup_pure]
  | query_bind t k ih => simp [liftSetup_bind, ih]

theorem liftSetup_modify (f : TableState C → TableState C) :
    liftSetup (modify f : SetupM C PUnit) = modify f := by
  refine StateT.ext fun s => ?_
  simp [liftSetup]

end Forger

/-! ## The signing oracles over a map of monads -/

section MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))

/-- The dealt keys over the image of a map of monads. -/
def Dealt.map (dealt : Dealt C m) : Dealt C m' where
  keys := dealt.keys
  publicParam := dealt.publicParam
  top := dealt.top
  value x := φ (dealt.value x)
  part i J x message := φ (dealt.part i J x message)
  bottom b := φ (dealt.bottom b)
  honest e message := φ (dealt.honest e message)

include map_pure map_bind

theorem dealtOf_map_monad (H : Tsig.Hash C m) (dealer : Tsig.Dealer C) :
    Dealt.map φ (dealtOf H dealer) = dealtOf (mapHash φ H) dealer := by
  simp only [Dealt.map, dealtOf, dealtWith,
    ThresholdLeanXmss.Reduction.MapMonad.F_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.eval_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.honestSignature_map_monad φ map_pure map_bind]

theorem bottomOnce_map_monad (dealt : Dealt C m) (b : Fin (2 ^ LAYER_HEIGHT)) (st : TsigState C) :
    φ ((bottomOnce dealt b).run st) = (bottomOnce (Dealt.map φ dealt) b).run st := by
  unfold bottomOnce
  cases h : st.trees b <;>
    simp [h, StateT.run_bind, map_pure, EthLib.Cryptography.HashSig.map_monad_map φ map_pure map_bind, Dealt.map]

theorem tsigOracles_map_monad (H : Tsig.Hash C m) (dealt : Dealt C m) (request : Tsig.Request C)
    (st : TsigState C) :
    φ ((tsigOracles H dealt request).run st) =
      (tsigOracles (mapHash φ H) (Dealt.map φ dealt) request).run st := by
  have hmap : ∀ {β γ : Type} (f : β → γ) (x : m β), φ (f <$> x) = f <$> φ x :=
    fun f x => EthLib.Cryptography.HashSig.map_monad_map φ map_pure map_bind f x
  cases request with
  | corrupt i =>
    show φ ((corruptOracle dealt i).run st) = (corruptOracle (Dealt.map φ dealt) i).run st
    unfold corruptOracle
    by_cases h : C.t - 1 < (insert i st.corrupt).card <;>
      simp [h, StateT.run_bind, StateT.run_set, map_pure, Dealt.map]
  | tree b =>
    show φ ((treeOracle dealt b).run st) = (treeOracle (Dealt.map φ dealt) b).run st
    unfold treeOracle
    simp only [StateT.run_bind, map_bind, bottomOnce_map_monad φ map_pure map_bind]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | tree, st'⟩
    · simp [map_pure]
    · simp [hmap, Dealt.map]
  | round1 i J e message =>
    show φ ((round1Oracle dealt i J e message).run st) =
      (round1Oracle (Dealt.map φ dealt) i J e message).run st
    unfold round1Oracle
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with h
    · simp [map_pure]
    · simp [StateT.run_bind, StateT.run_set, hmap, Dealt.map]
  | round2 i J e message parts =>
    show φ ((round2Oracle H dealt i J e message parts).run st) =
      (round2Oracle (mapHash φ H) (Dealt.map φ dealt) i J e message parts).run st
    unfold round2Oracle
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with h
    · simp [map_pure]
    · simp only [StateT.run_bind, map_bind, bottomOnce_map_monad φ map_pure map_bind]
      refine bind_congr fun r => ?_
      rcases r with ⟨_ | tree, st'⟩
      · simp [map_pure]
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          map_bind]
        refine bind_congr fun own => ?_
        rw [ThresholdLeanXmss.Reduction.MapMonad.signRound2With_map_monad φ map_pure map_bind]
        refine bind_congr fun values => ?_
        rcases values with _ | values
        · simp [map_pure]
        · simp [StateT.run_modify, map_pure]

end MapMonad

/-! ## The typed world -/

section Typed

variable (Th : HashInput → HashOutput) (aes : Aes) (D : C.Coalition)

/-- A computation on coins and the byte oracle, on the free copy of the typed world. -/
def freeBytes {α : Type} (oa : OracleComp SetupSpec α) :
    OracleComp (WorldSpec (RoSpec (DkgSpec C) C)) α :=
  free (liftStreams (liftTyped oa))

theorem freeBytes_pure {α : Type} (a : α) : freeBytes (C := C) (pure a) = pure a := by
  simp [freeBytes, free, liftStreams, liftTyped]

theorem freeBytes_bind {α β : Type} (x : OracleComp SetupSpec α) (f : α → OracleComp SetupSpec β) :
    freeBytes (C := C) (x >>= f) = freeBytes x >>= fun a => freeBytes (f a) := by
  simp [freeBytes, free, liftStreams, liftTyped, simulateQ_bind]

theorem worldHash_typed :
    worldHash (Primitives.typed (C := C) Th aes) = mapHash (fun oa => freeBytes oa) (Tsig.romHash C) :=
  rfl

theorem typedCache_inl (input : HashInput) : typedCache (C := C) Th (.inl input) = thCache Th input := by
  simp [typedCache, thCache, QueryCache.ofFn_apply]

theorem hashAnswer_typed_inl (input : HashInput) (s : HashSpec.QueryCache)
    (typed : (TypedSetupSpec C).QueryCache) :
    (Dkg.hashAnswer (typedCache (C := C) Th) (.inl input)).run
        (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, typed)) =
      (fun z => (z.1, QueryCache.addEquiv HashSpec (TypedSetupSpec C) (z.2, typed))) <$>
        (Dkg.hashAnswer (thCache Th) input).run s := by
  simp only [Dkg.hashAnswer, typedCache_inl]
  cases h : thCache Th input with
  | some u => simp
  | none =>
    simp only [randomOracle.run_eq, QueryCache.addEquiv_apply_inl]
    cases hs : s input with
    | some u => simp
    | none => simp [QueryCache.addEquiv_cacheQuery_inl]

theorem hashAnswer_typed_inr (q : SetupQuery C) (s : HashSpec.QueryCache)
    (typed : (TypedSetupSpec C).QueryCache) :
    (Dkg.hashAnswer (typedCache (C := C) Th) (.inr q)).run
        (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, typed)) =
      (fun z => (z.1, QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, z.2))) <$>
        ((TypedSetupSpec C).randomOracle q).run typed := by
  have h : typedCache (C := C) Th (.inr q) = none := by simp [typedCache, QueryCache.ofFn_apply]
  simp only [Dkg.hashAnswer, h]
  simp only [randomOracle.run_eq, QueryCache.addEquiv_apply_inr]
  cases hs : typed q with
  | some u => simp
  | none => simp [QueryCache.addEquiv_cacheQuery_inr]

/-- One call of coins or of the byte oracle on the free copy of the typed world reads and writes
only the byte part of the cache. -/
theorem streamWorld_freeBytes_query (t : SetupSpec.Domain) (s : HashSpec.QueryCache)
    (typed : (TypedSetupSpec C).QueryCache) (hidden : HiddenCache C) :
    (simulateQ (streamWorld (Primitives.typed (C := C) Th aes) D)
        (freeBytes (liftM (SetupSpec.query t)))).run
        (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, typed), hidden) =
      (fun z => (z.1, (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (z.2, typed), hidden))) <$>
        (localAnswer (thCache Th) t).run s := by
  rcases t with n | input
  · simp [freeBytes, free, liftStreams, liftTyped, streamWorld, onHash, Primitives.localAnswer,
      Dkg.localAnswer, unifFwdImpl]
  · simp [freeBytes, free, liftStreams, liftTyped, streamWorld, onHash, Primitives.localAnswer,
      Dkg.localAnswer, Primitives.hashAnswer, Primitives.typed]
    rw [hashAnswer_typed_inl, Functor.map_map]

/-- A computation on coins and the byte oracle on the free copy of the typed world runs as in the
lazy model from `thCache Th`, with no change of the typed part and of the hidden streams. -/
theorem streamWorld_freeBytes {α : Type} (oa : OracleComp SetupSpec α) (s : HashSpec.QueryCache)
    (typed : (TypedSetupSpec C).QueryCache) (hidden : HiddenCache C) :
    (simulateQ (streamWorld (Primitives.typed (C := C) Th aes) D) (freeBytes oa)).run
        (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, typed), hidden) =
      (fun z => (z.1, (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (z.2, typed), hidden))) <$>
        (simulateQ (localAnswer (thCache Th)) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp [freeBytes_pure]
  | query_bind t k ih =>
    rw [freeBytes_bind, simulateQ_bind, StateT.run_bind, streamWorld_freeBytes_query,
      simulateQ_query_bind, StateT.run_bind, bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2

end Typed

/-! ## The operations of the forger in the typed world -/

section Couple

variable {Th : HashInput → HashOutput} {aes : Aes} {D : C.Coalition}
  {dealt : Dealt C (OracleComp SetupSpec)}

variable (Th aes D dealt) in
/-- `Couple` in the typed world, with the signing game in the model of `thCache Th`. -/
abbrev TypedCouple {α : Type} (x : TableM C α) (y : WorldM (DkgSpec C) C α) : Prop :=
  Couple (Primitives.typed (C := C) Th aes) D (thCache Th) (Tsig.romHash C) dealt typedImage x y

theorem run_simulateQ_localAnswer_liftM {ι : Type} {hs : OracleSpec ι} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache) {α : Type} (p : ProbComp α)
    (s : hs.QueryCache) :
    (simulateQ (Dkg.localAnswer fixed) (liftM p : OracleComp (unifSpec + hs) α)).run s =
      (fun a => (a, s)) <$> p := by
  rw [Dkg.localAnswer, QueryImpl.simulateQ_add_liftM_left, unifFwdImpl.simulateQ_run]

/-- A call of `A` that is no stream query. -/
theorem couple_adversaryCall (t : (unifSpec + StreamWorld (DkgSpec C) C).Domain)
    (ht : ∀ x, t ≠ .inr (.inr x)) :
    TypedCouple Th aes D dealt (liftSetup ((typedWorld aes).streamCall true t))
      (worldAdversaryCall (Primitives.typed Th aes) t) := by
  intro ts st s
  rw [semR_liftSetup]
  rcases t with n | (input | q) | x
  · simp [semW, worldAdversaryCall, toWorld, worldRoles, counted, ofLocal, streamWorld, onHash,
      ForgerWorld.streamCall, typedWorld, typedCall, forwardCall, Primitives.localAnswer,
      Dkg.localAnswer, unifFwdImpl, image, typedImage, StateT.run_lift]
  · simp [semW, worldAdversaryCall, toWorld, worldRoles, counted, ofLocal, streamWorld, onHash,
      ForgerWorld.streamCall, typedWorld, typedCall, forwardCall, Primitives.localAnswer,
      Dkg.localAnswer, Primitives.hashAnswer, Primitives.typed, isSetupCell, image, typedImage,
      StateT.run_lift]
    rw [hashAnswer_typed_inl, Functor.map_map]
  · have eR : ((typedWorld (C := C) aes).streamCall true (.inr (.inl (.inr q)))).run ts =
        (liftM (((TypedSetupSpec C).randomOracle q).run ts.typed) : OracleComp SetupSpec _) >>=
          fun r => pure (r.1, { ts with typed := r.2, typedLog := ts.typedLog ++ [(q, r.1)] }) := by
      simp [ForgerWorld.streamCall, typedWorld, typedCall, StateT.run_bind]
    rw [eR, simulateQ_bind, StateT.run_bind, run_simulateQ_localAnswer_liftM, bind_map_left]
    simp [semW, worldAdversaryCall, toWorld, worldRoles, counted, ofLocal, streamWorld, onHash,
      Primitives.localAnswer, Primitives.hashAnswer, Primitives.typed, isSetupCell, image,
      typedImage, StateT.run_lift, StateT.run_bind]
    rw [hashAnswer_typed_inr, Functor.map_map]
    rfl
  · exact absurd rfl (ht x)

/-- A call of an emulated operator, with a stream query only under a hidden key. -/
theorem couple_honestCall (t : (unifSpec + StreamWorld (DkgSpec C) C).Domain)
    (ht : ∀ x, t = .inr (.inr x) → Hidden D x.1.1) :
    TypedCouple Th aes D dealt (liftSetup ((typedWorld aes).streamCall false t))
      (worldHonestCall t) := by
  intro ts st s
  rw [semR_liftSetup]
  rcases t with n | (input | q) | x
  · simp [semW, worldHonestCall, toWorld, worldRoles, free, streamWorld, onHash,
      ForgerWorld.streamCall, typedWorld, typedCall, forwardCall, Primitives.localAnswer,
      Dkg.localAnswer, unifFwdImpl, image, typedImage, StateT.run_lift]
  · simp [semW, worldHonestCall, toWorld, worldRoles, free, streamWorld, onHash,
      ForgerWorld.streamCall, typedWorld, typedCall, forwardCall, Primitives.localAnswer,
      Dkg.localAnswer, Primitives.hashAnswer, Primitives.typed, image, typedImage,
      StateT.run_lift]
    rw [hashAnswer_typed_inl, Functor.map_map]
  · have eR : ((typedWorld (C := C) aes).streamCall false (.inr (.inl (.inr q)))).run ts =
        (liftM (((TypedSetupSpec C).randomOracle q).run ts.typed) : OracleComp SetupSpec _) >>=
          fun r => pure (r.1, { ts with typed := r.2 }) := by
      simp [ForgerWorld.streamCall, typedWorld, typedCall, StateT.run_bind]
    rw [eR, simulateQ_bind, StateT.run_bind, run_simulateQ_localAnswer_liftM, bind_map_left]
    simp [semW, worldHonestCall, toWorld, worldRoles, free, streamWorld, onHash,
      Primitives.localAnswer, Primitives.hashAnswer, Primitives.typed, image, typedImage,
      StateT.run_lift, StateT.run_bind]
    rw [hashAnswer_typed_inr, Functor.map_map]
    rfl
  · have hx := ht x rfl
    simp [semW, worldHonestCall, toWorld, worldRoles, free, streamWorld, hx,
      ForgerWorld.streamCall, image, typedImage, StateT.run_lift, Functor.map_map, StateT.run_bind,
      run_simulateQ_localAnswer_liftM]

theorem seedEquiv_symm (value : Seed) : seedEquiv.symm value = outputOfLanes value := by
  rw [Equiv.symm_apply_eq, coe_seedEquiv, ofOutputLanes_outputOfLanes]

/-- A write of the cell of a derived key. -/
theorem couple_writeTyped (phase : Phase) (kind : KeyKind) (parts : List Seed) (value : Seed) :
    TypedCouple Th aes D dealt (modify fun s => writeTyped s phase kind parts value)
      (worldWrite (Primitives.typed Th aes) (.derive phase kind parts) value) := by
  intro ts st s
  have hc : typedCache (C := C) Th (.inr (.derive phase kind parts)) = none := by
    simp [typedCache, QueryCache.ofFn_apply]
  by_cases h : (ts.typed (.derive phase kind parts)).isSome
  · simp [semW, semR, worldWrite, toWorld, programSeed, program, counted, streamWorld, onHash,
      Primitives.programAnswer, Dkg.programAnswer, Primitives.typed, hc, h, writeTyped, image,
      typedImage, StateT.run_bind, StateT.run_lift]
  · simp [semW, semR, worldWrite, toWorld, programSeed, program, counted, streamWorld, onHash,
      Primitives.programAnswer, Dkg.programAnswer, Primitives.typed, hc, h, writeTyped, image,
      typedImage, StateT.run_bind, StateT.run_lift, QueryCache.addEquiv_cacheQuery_inr]
    exact congrArg _ (seedEquiv_symm value)

theorem couple_modify_id :
    TypedCouple Th aes D dealt (modify fun s => s) (pure PUnit.unit) := by
  intro ts st s
  simp [semW, semR, image]

theorem couple_modify_comp {f g : TableState C → TableState C}
    {y z : WorldM (DkgSpec C) C PUnit}
    (hf : TypedCouple Th aes D dealt (modify f) y) (hg : TypedCouple Th aes D dealt (modify g) z) :
    TypedCouple Th aes D dealt (modify (g ∘ f)) (y >>= fun _ => z) := by
  have e : (modify (g ∘ f) : TableM C PUnit) = modify f >>= fun _ => modify g := by
    refine StateT.ext fun s => ?_
    simp
  rw [e]
  exact hf.bind fun _ => hg

/-- The body of a loop that writes and goes on. -/
abbrev TypedStep (Th : HashInput → HashOutput) (aes : Aes) (D : C.Coalition)
    (dealt : Dealt C (OracleComp SetupSpec)) (f : TableState C → TableState C)
    (y : WorldM (DkgSpec C) C (ForInStep PUnit)) : Prop :=
  TypedCouple Th aes D dealt (modify f >>= fun _ => pure (ForInStep.yield PUnit.unit)) y

theorem typedStep_write (phase : Phase) (kind : KeyKind) (parts : List Seed) (value : Seed) :
    TypedStep Th aes D dealt (fun s => writeTyped s phase kind parts value)
      (do worldWrite (Primitives.typed Th aes) (.derive phase kind parts) value
          pure (ForInStep.yield PUnit.unit)) :=
  (couple_writeTyped phase kind parts value).bind fun _ => Couple.pure _

theorem typedStep_id : TypedStep Th aes D dealt (fun s => s) (pure (ForInStep.yield PUnit.unit)) := by
  intro ts st s
  simp [semW, semR, image]

theorem couple_modify_forIn {β : Type} {F : TableState C → β → TableState C}
    {body : β → PUnit → WorldM (DkgSpec C) C (ForInStep PUnit)}
    (h : ∀ a, TypedStep Th aes D dealt (fun s => F s a) (body a PUnit.unit)) :
    ∀ l : List β, TypedCouple Th aes D dealt (modify fun s => l.foldl F s)
      (forIn l PUnit.unit body)
  | [] => by simpa using couple_modify_id
  | a :: l => by
    have e : (modify fun s => (a :: l).foldl F s : TableM C PUnit) =
        (modify (fun s => F s a) >>= fun _ => pure (ForInStep.yield PUnit.unit)) >>= fun r =>
          match r with
          | .done b => pure b
          | .yield _ => modify fun s => l.foldl F s := by
      refine StateT.ext fun s => ?_
      simp
    rw [e, List.forIn_cons]
    refine (h a).bind fun r => ?_
    rcases r with ⟨⟩ | ⟨⟩
    · exact Couple.pure _
    · exact couple_modify_forIn h l

theorem couple_modify_foldl_foldl {β γ : Type} {W : TableState C → TableState C}
    {F : TableState C → β → TableState C} {G : TableState C → γ → TableState C}
    {y : WorldM (DkgSpec C) C PUnit} {BF : β → PUnit → WorldM (DkgSpec C) C (ForInStep PUnit)}
    {BG : γ → PUnit → WorldM (DkgSpec C) C (ForInStep PUnit)} (l₁ : List β) (l₂ : List γ)
    (hW : TypedCouple Th aes D dealt (modify W) y)
    (hF : ∀ a, TypedStep Th aes D dealt (fun s => F s a) (BF a PUnit.unit))
    (hG : ∀ b, TypedStep Th aes D dealt (fun s => G s b) (BG b PUnit.unit)) :
    TypedCouple Th aes D dealt (modify fun s => l₂.foldl G (l₁.foldl F (W s)))
      (do
        y
        forIn l₁ PUnit.unit BF
        forIn l₂ PUnit.unit BG
        pure PUnit.unit) := by
  have h₂ : TypedCouple Th aes D dealt (modify fun s => l₂.foldl G s)
      (forIn l₂ PUnit.unit BG >>= fun _ => pure PUnit.unit) := by
    simpa only [bind_pure_unit] using couple_modify_forIn hG l₂
  exact couple_modify_comp hW (couple_modify_comp (couple_modify_forIn hF l₁) h₂)

/-- The writes of the derived keys after the commit round. -/
theorem couple_programKeys (publicParam : PublicParam) (corrupt : C.Party → Option (Tsig.Keys C))
    (high : Seed) (view : C.Party → C.Party → Parts C) :
    TypedCouple Th aes D dealt (modify (programKeys (typedWorld aes) D publicParam corrupt high view))
      (programKeysW (Primitives.typed Th aes) D publicParam corrupt high view) := by
  unfold programKeysW programKeys
  simp only [typedWorld]
  refine couple_modify_foldl_foldl C.terms C.parties (couple_writeTyped _ _ _ _) (fun T => ?_)
    (fun j => ?_)
  · split
    next j heq =>
      simp only [heq]
      exact typedStep_write _ _ _ _
    next heq =>
      simp only [heq]
      exact typedStep_id
  · refine (couple_modify_forIn (fun i => ?_) _).bind fun _ => Couple.pure _
    by_cases hc : j ∈ D.1 ∧ i ∉ D.1
    · simp only [hc]
      exact typedStep_write _ _ _ _
    · simp only [hc]
      exact typedStep_id

theorem liftSetup_get : liftSetup (get : SetupM C (TableState C)) = get := by
  refine StateT.ext fun s => ?_
  simp [liftSetup]

/-- A read of the tables of the forger, of which the world sees the log. -/
theorem couple_get_bind {β : Type} {f : TableState C → TableM C β}
    {g : CallLog (DkgSpec C) → WorldM (DkgSpec C) C β}
    (h : ∀ ts, TypedCouple Th aes D dealt (f ts) (g (ts.typedLog.map fun e => ⟨.inr e.1, e.2⟩))) :
    TypedCouple Th aes D dealt (get >>= f) (get >>= g) := by
  intro ts st s
  have e₁ : semR (thCache Th) (Tsig.romHash C) dealt (get >>= f) ts st s =
      semR (thCache Th) (Tsig.romHash C) dealt (f ts) ts st s := by
    simp [semR, StateT.run_bind]
  have e₂ : semW (Primitives.typed Th aes) D (get >>= g) (typedImage ts s).1 st (typedImage ts s).2 =
      semW (Primitives.typed Th aes) D (g (typedImage ts s).1) (typedImage ts s).1 st
        (typedImage ts s).2 := by
    simp [semW, StateT.run_bind]
  rw [e₁, e₂]
  exact h ts ts st s

/-- The reveal that the world reads from its log is the reveal that the forger reads from its typed
log. -/
theorem extractReveal_typed {E : Type} (ts : TableState C) (phase : Phase)
    (sent : C.Party → C.Party → Option (Msg E)) (j i : C.Party) :
    extractReveal (Primitives.typed (C := C) Th aes) phase
        (ts.typedLog.map fun e => ⟨.inr e.1, e.2⟩) sent j i =
      extractTypedReveal ts phase (Msg.hashesOf (sent j i)) j i := by
  simp only [extractReveal, extractTypedReveal, List.findSome?_map]
  congr 2
  funext entry
  obtain ⟨q, y⟩ := entry
  simp only [Function.comp_apply]
  have he := setupEntry_setupCell (Primitives.typed (C := C) Th aes) q y
  erw [he]
  have hseed : ∀ v, seedEquiv v = HashSig.ofOutputLanes v := fun v => congrFun coe_seedEquiv v
  cases q <;> simp [Primitives.typed]
  erw [hseed y]
  simp only [@eq_comm _ (Msg.hashesOf (sent j i))]

theorem semW_lift {α : Type} (x : StateT (TsigState C) (OracleComp (WorldSpec (RoSpec (DkgSpec C) C))) α)
    (log : CallLog (DkgSpec C)) (st : TsigState C)
    (c : (DkgSpec C).QueryCache × HiddenCache C) :
    semW (Primitives.typed Th aes) D (StateT.lift x) log st c =
      (fun z => (((z.1.1, log), z.1.2), z.2)) <$>
        (simulateQ (streamWorld (Primitives.typed Th aes) D) (x.run st)).run c := by
  simp [semW, StateT.run_lift, simulateQ_map, StateT.run_map]

/-- A request to the signing oracles, on the dealt keys of one dealer in the signing game and in the
world. -/
theorem couple_operatorCall (dealer : Tsig.Dealer C) (request : Tsig.Request C) :
    TypedCouple Th aes D (dealtOf (Tsig.romHash C) dealer) (operatorCall request)
      (worldTsig (Primitives.typed Th aes) (dealtOf (worldHash (Primitives.typed Th aes)) dealer)
        request) := by
  intro ts st s
  have hdealt : dealtOf (worldHash (Primitives.typed (C := C) Th aes)) dealer =
      Dealt.map (fun oa => freeBytes oa) (dealtOf (Tsig.romHash C) dealer) := by
    rw [worldHash_typed, dealtOf_map_monad _ (fun b => freeBytes_pure b)
      (fun x f => freeBytes_bind x f)]
  rw [semR_operatorCall, hdealt, worldTsig, semW_lift, worldHash_typed,
    ← tsigOracles_map_monad _ (fun b => freeBytes_pure b) (fun x f => freeBytes_bind x f)]
  simp only [typedImage, streamWorld_freeBytes, Functor.map_map]
  rfl

end Couple

end ThresholdLeanXmssSecurity.DkgSecurityProof
