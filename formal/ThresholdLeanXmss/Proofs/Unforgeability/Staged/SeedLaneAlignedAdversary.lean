module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAlignedHash

/-!
# Proofs: the aligned states over the adversary program

Each call of the adversary keeps `Aligned`, or the simulator makes a correct guess before its
reveal. An induction over the adversary program gives `adversaryAligned : AdversaryAligned`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

theorem real_unif (st : StateE) (c : Cache) (n : ℕ) :
    (simulateQ XmssSecurity.HashSpec.romImpl
      (((tracedImpl (.inl (.inl n))).run st).run)).run c =
    (fun u => (((u, st), ([] : List Event)), c)) <$>
      (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rfl

theorem sim_unif (t : SeedTable) (s : SimState) (n : ℕ) :
    (simulateQ (eagerTraceImpl t) (((simImpl (.inl (.inl n))).run s).run)).run =
    (fun u => (((u, s), ([] : List Event)), ([] : ActionTrace SI))) <$>
      (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [simImpl]
  unfold uniformQuery
  erw [simulateQ_spec_query, eagerTraceImpl_run]
  simp [eagerImpl, traceFragment, Functor.map_map]

/-- One coin of the adversary. -/
theorem step_unif {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE} {c : Cache}
    {s : SimState} {ev : List Event} {a : ActionTrace SI} (hal : Aligned k pk t st c s ev a)
    (n : ℕ) :
    RelTriple ((simulateQ XmssSecurity.HashSpec.romImpl
        (((tracedImpl (.inl (.inl n))).run st).run)).run c)
      ((simulateQ (eagerTraceImpl t) (((simImpl (.inl (.inl n))).run s).run)).run)
      (StepPost k pk t ev a) := by
  rw [real_unif, sim_unif]
  exact relTriple_map_same _ _ _ _ fun u => .inr ⟨rfl, rfl, by simpa using hal⟩

theorem real_request (st : StateE) (c : Cache) (req : RequestA) :
    (simulateQ XmssSecurity.HashSpec.romImpl (((tracedImpl (.inr req)).run st).run)).run c =
    (fun p => ((p.1, [Event.request req p.1.1]), p.2)) <$>
      (simulateQ XmssSecurity.HashSpec.randomOracle
        (answerEager Unforgeability.H st req)).run c := by
  simp [tracedImpl, schemeEager]
  rw [run_romImpl_liftM]

theorem answerSim_eT (t : SeedTable) (req : RequestA) (s : SimState) :
    (simulateQ (eagerTraceImpl t) ((answerSim req).run s)).run =
      (simulateQ (eagerTraceImpl t) ((simulateQ signerImpl
          (answerEager Unforgeability.H s.signer req)).run s.hash)).run >>= fun z =>
        (fun v => (v.1, z.2 ++ v.2)) <$> (simulateQ (eagerTraceImpl t)
          ((restoreSeed req z.1.1.1).run { s with hash := z.1.2, signer := z.1.1.2 })).run := by
  simp [answerSim]
  rw [onHash_eT, bind_map_left]


/-- The index that a successful `opening` or `tree` reveals. -/
def revealIdx : RequestA → Option AnswerA → Option SI
  | .opening _ _, some (.opening e _) => some (seedIndex .bottom e)
  | .tree b, some (.tree _) => some (seedIndex .top (UInt32.ofNat b.val))
  | _, _ => none

theorem revealAt_eT (t : SeedTable) (i : SI) (s : SimState) :
    (simulateQ (eagerTraceImpl t) ((revealAt i).run s)).run =
    pure ((t i, { s with revealed := Function.update s.revealed i (some (t i)) }),
      [ObservedAction.chain (.reveal i (t i))]) := by
  simp only [revealAt, revealQuery, StateT.run_bind, StateT.run_lift, StateT.run_modify,
    bind_assoc, pure_bind]
  erw [eagerTrace_query_bind_run]
  rfl

theorem restoreSeed_eT (t : SeedTable) (k : IdealKey)
    (hseed : ∀ l e, k.seed l e = ofDigestLanes (t (seedIndex l e))) (req : RequestA)
    (raw : Option AnswerA) (s : SimState) :
    (simulateQ (eagerTraceImpl t) ((restoreSeed req raw).run s)).run =
    pure ((withSeeds k req raw, { s with revealed := ((revealIdx req raw).elim s.revealed
        fun i => Function.update s.revealed i (some (t i))) }),
      (revealIdx req raw).elim [] fun i => [ObservedAction.chain (.reveal i (t i))]) := by
  cases req <;> rcases raw with _ | (_ | _ | _ | _) <;> simp [restoreSeed, withSeeds, revealIdx]
  all_goals
    rw [revealAt_eT]
    simp [hseed]


theorem seedIndex_bottom_inj {e e' : UInt32} :
    seedIndex .bottom e = seedIndex .bottom e' ↔ e = e' := by
  simp [seedIndex, Layer.isTop, UInt32.toFin_inj]

theorem seedIndex_top_inj {b b' : Fin (2 ^ LAYER_HEIGHT)} :
    seedIndex .top (UInt32.ofNat b.val) = seedIndex .top (UInt32.ofNat b'.val) ↔ b = b' := by
  have hsize : 2 ^ LAYER_HEIGHT ≤ UInt32.size := by unfold LAYER_HEIGHT; decide
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ rfl⟩
  have h := congrArg UInt32.toNat (UInt32.toFin_inj.mp (Prod.mk.inj h).2)
  rwa [UInt32.toNat_ofNat_of_lt' (lt_of_lt_of_le b.isLt hsize),
    UInt32.toNat_ofNat_of_lt' (lt_of_lt_of_le b'.isLt hsize)] at h

theorem seedIndex_bottom_ne_top (e e' : UInt32) : seedIndex .bottom e ≠ seedIndex .top e' := by
  simp [seedIndex, Layer.isTop]

theorem opened_append (ev : List Event) (x : Event) (e : UInt32) :
    Opened (ev ++ [x]) e ↔ Opened ev e ∨ ∃ m answer, x = .request (.opening e m) (some answer) := by
  simp only [Opened, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨m, answer, h | h⟩
    exacts [.inl ⟨m, answer, h⟩, .inr ⟨m, answer, h.symm⟩]
  · rintro (⟨m, answer, h⟩ | ⟨m, answer, h⟩)
    exacts [⟨m, answer, .inl h⟩, ⟨m, answer, .inr h.symm⟩]

theorem treeGiven_append (ev : List Event) (x : Event) (b : Fin (2 ^ LAYER_HEIGHT)) :
    TreeGiven (ev ++ [x]) b ↔
      TreeGiven ev b ∨ ∃ data, x = .request (.tree b) (some (.tree data)) := by
  simp only [TreeGiven, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨data, h | h⟩
    exacts [.inl ⟨data, h⟩, .inr ⟨data, h.symm⟩]
  · rintro (⟨data, h⟩ | ⟨data, h⟩)
    exacts [⟨data, .inl h⟩, ⟨data, .inr h.symm⟩]

open Classical in
/-- A request keeps the alignment. A successful `opening` or `tree` reveals its index. -/
theorem aligned_request {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE}
    {c : Cache} {s : SimState} {ev : List Event} {a : ActionTrace SI}
    (hal : Aligned k pk t st c s ev a) (req : RequestA) (raw : Option AnswerA) (signer : StateE)
    (h' : SimHash) (hkey : signer.key = s.signer.key)
    (hraw : ∀ e m answer, req = .opening e m → raw = some answer → ∃ d, answer = .opening e d) :
    Aligned k pk t (signer.withKey k) (merged k pk.publicKey.publicParam (some s.words) h')
      { s with hash := h', signer := signer, revealed := ((revealIdx req raw).elim s.revealed
        fun i => Function.update s.revealed i (some (t i))) }
      (ev ++ [Event.request req (withSeeds k req raw)])
      (a ++ ((revealIdx req raw).elim [] fun i => [ObservedAction.chain (.reveal i (t i))])) := by
  obtain ⟨hpk, -, hstart, hparam, hseed, -, hrev, hopen, htree, hng⟩ := hal
  refine ⟨hpk, rfl, hkey ▸ hstart, hkey ▸ hparam, hseed, rfl, fun j => ?_, fun e => ?_,
    fun b => ?_, fun h => ?_⟩
  · rcases revealIdx req raw with _ | i
    · simpa using hrev j
    · show Function.update s.revealed i (some (t i)) j = _
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self, ite_eq_left ⟨t j, by simp⟩]
      · rw [Function.update_of_ne hji, hrev j]
        refine if_congr ⟨fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩, fun ⟨v, hv⟩ => ⟨v, ?_⟩⟩
          rfl rfl
        rcases List.mem_append.1 hv with hv | hv
        · exact hv
        · simp only [Option.elim, List.mem_singleton, ObservedAction.chain.injEq] at hv
          cases hv
          exact absurd rfl hji
  · rw [opened_append, ← hopen e]
    rcases req with b | ⟨l, m⟩ | ⟨l, m⟩ | ⟨l, m⟩ <;>
      rcases raw with _ | (d | ⟨e', d⟩ | ⟨r, cw⟩ | sig)
    case opening.some.opening =>
      obtain ⟨d', hd'⟩ := hraw l m _ rfl rfl
      cases hd'
      by_cases hel : e = l
      · subst hel
        simp [revealIdx, withSeeds]
      · simp [revealIdx, withSeeds, seedIndex_bottom_inj, hel, Ne.symm hel]
    all_goals first
      | (obtain ⟨_, h⟩ := hraw _ _ _ rfl rfl; cases h)
      | simp [revealIdx, withSeeds, seedIndex_bottom_ne_top]
  · rw [treeGiven_append, ← htree b]
    rcases req with b' | ⟨l, m⟩ | ⟨l, m⟩ | ⟨l, m⟩ <;>
      rcases raw with _ | (d | ⟨e', d⟩ | ⟨r, cw⟩ | sig)
    case tree.some.tree =>
      by_cases hbb : b = b'
      · subst hbb
        simp [revealIdx, withSeeds]
      · simp [revealIdx, withSeeds, seedIndex_top_inj, hbb, Ne.symm hbb]
    all_goals simp [revealIdx, withSeeds, fun e e' => (seedIndex_bottom_ne_top e e').symm]
  · rcases hiddenGuess_append h with h | ⟨x, r, he, -⟩
    · exact hng h
    · cases he


/-- **One request of the adversary.** -/
theorem step_request {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE} {c : Cache}
    {s : SimState} {ev : List Event} {a : ActionTrace SI} (hal : Aligned k pk t st c s ev a)
    (req : RequestA) :
    RelTriple ((simulateQ XmssSecurity.HashSpec.romImpl
        (((tracedImpl (.inr req)).run st).run)).run c)
      ((simulateQ (eagerTraceImpl t) (((simImpl (.inr req)).run s).run)).run)
      (StepPost k pk t ev a) := by
  obtain ⟨-, hst, hstart, hparam, hseed, hc, -⟩ := id hal
  set S := (simulateQ (eagerTraceImpl t) ((simulateQ signerImpl
    (answerEager Unforgeability.H s.signer req)).run s.hash)).run with hS
  have h2 := honestStepAligned k pk.publicKey.publicParam (some s.words) s.hash t
    (answerEager Unforgeability.H st req) (by rw [hst]; exact noStray_answerEager _ req)
  rw [hst, simulateQ_signerImpl_withKey _ _ hstart hparam, StateT.run_map, simulateQ_map,
    WriterT.run_map', Functor.map_map, ← hS] at h2
  simp only [Prod.map, id] at h2
  have hnil : ∀ z ∈ support S, z.2 = [] := by
    intro z hz
    have hmem := (Set.ext_iff.mp (support_eq_of_evalDistEq h2) _).2
      (by rw [support_map]; exact ⟨z, hz, rfl⟩)
    rw [support_map] at hmem
    obtain ⟨_, -, he⟩ := hmem
    exact (congrArg Prod.snd he).symm
  have hsig : ∀ z ∈ support S,
      z.1.1 ∈ support (answerEager Unforgeability.H s.signer req :
        OracleComp XmssSecurity.HashSpec _) := by
    intro z hz
    have h1 : z.1 ∈ support (simulateQ (eagerImpl t) ((simulateQ signerImpl
        (answerEager Unforgeability.H s.signer req)).run s.hash)) := by
      rw [← QueryImpl.fst_map_run_withTraceAppend (eagerImpl t) traceFragment, support_map]
      exact ⟨z, hz, rfl⟩
    exact mem_support_of_mem_support_simulateQ_run signerImpl _ _
      (support_simulateQ_subset _ _ h1)
  have hreal := h2.map Prod.fst
  simp only [Functor.map_map, id_map'] at hreal
  rw [real_request, simImpl_request_run, simulateQ_map, WriterT.run_map', answerSim_eT, ← hS,
    hc, hst]
  refine relTriple_of_evalDistEq_left (hreal.map _) ?_
  simp only [restoreSeed_eT t k hseed, map_pure, map_bind, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  refine relTriple_bind (relTriple_refl_of_mem_support S (R := fun z z' => z = z' ∧ z ∈ support S)
    fun z hz => ⟨rfl, hz⟩) ?_
  rintro z _ ⟨rfl, hz⟩
  obtain ⟨hkey, hopen⟩ := answerEager_support _ _ _ (hsig z hz)
  refine relTriple_pure_pure (.inr ⟨rfl, rfl, ?_⟩)
  have := aligned_request hal req z.1.1.1 z.1.1.2 z.1.2 hkey fun e m answer hr hs =>
    ⟨_, hopen e m answer hr hs⟩
  simpa [hnil z hz] using this


theorem realRun_query_bind {α : Type} (q : ASpec.Domain)
    (cont : ASpec.Range q → OracleComp ASpec α) (st : StateE) (c : Cache) :
    (simulateQ XmssSecurity.HashSpec.romImpl (((simulateQ tracedImpl
      ((liftM (OracleSpec.query q) : OracleComp ASpec (ASpec.Range q)) >>= cont)).run st).run)).run
        c =
    (simulateQ XmssSecurity.HashSpec.romImpl (((tracedImpl q).run st).run)).run c >>= fun z =>
      (fun w => (((w.1.1.1, w.1.1.2), z.1.2 ++ w.1.2), w.2)) <$>
        (simulateQ XmssSecurity.HashSpec.romImpl
          (((simulateQ tracedImpl (cont z.1.1.1)).run z.1.1.2).run)).run z.2 := by
  simp

theorem simRun_query_bind {α : Type} (t : SeedTable) (q : ASpec.Domain)
    (cont : ASpec.Range q → OracleComp ASpec α) (s : SimState) :
    (simulateQ (eagerTraceImpl t) (((simulateQ simImpl
      ((liftM (OracleSpec.query q) : OracleComp ASpec (ASpec.Range q)) >>= cont)).run s).run)).run =
    (simulateQ (eagerTraceImpl t) (((simImpl q).run s).run)).run >>= fun y =>
      (fun w => (((w.1.1.1, w.1.1.2), y.1.2 ++ w.1.2), y.2 ++ w.2)) <$>
        (simulateQ (eagerTraceImpl t)
          (((simulateQ simImpl (cont y.1.1.1)).run y.1.1.2).run)).run := by
  simp

/-- **The adversary keeps the alignment until a correct guess before its reveal.** -/
theorem adversaryAligned : AdversaryAligned := by
  intro α k pk t st c s ev a oa hal
  induction oa using OracleComp.inductionOn generalizing st c s ev a with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure']
      exact relTriple_pure_pure (.inr ⟨rfl, rfl, by simpa using hal.2.2.2.2.2.2.2.2.2⟩)
  | query_bind q cont ih =>
      rw [realRun_query_bind, simRun_query_bind]
      have hstep : RelTriple ((simulateQ XmssSecurity.HashSpec.romImpl
          (((tracedImpl q).run st).run)).run c)
          ((simulateQ (eagerTraceImpl t) (((simImpl q).run s).run)).run)
          (StepPost k pk t ev a) := by
        rcases q with (n | x) | req
        exacts [step_unif hal n, step_hash hal x, step_request hal req]
      refine relTriple_bind hstep fun z y hzy => ?_
      rcases hzy with hp | ⟨hans, hev, hal'⟩
      · exact relTriple_map (relTriple_post_const fun _ _ =>
          .inl (by simpa [List.append_assoc] using hp.append _))
      · rw [hans]
        refine relTriple_map (relTriple_post_mono (ih y.1.1.1 _ _ _ _ _ hal') ?_)
        rintro r w (hp | ⟨h1, h2, h3⟩)
        · exact .inl (by simpa [List.append_assoc] using hp)
        · exact .inr ⟨h1, by simp [hev, h2], by simpa [List.append_assoc] using h3⟩

end LeanXmssStaged

end
