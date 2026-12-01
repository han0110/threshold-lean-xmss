module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Split
public import ThresholdLeanXmssDkg.Proofs.Completeness.TreeFacts

/-!
# The step of `GhostCouple`

`ghostStep` proves `GhostStep`. Each call of the signing phase with the ghost calls of the dealer
and the same call with the answers of the dealer keep `GhostRel` with equal answers, or the left
side has the flag. The ghost build of a bottom tree is the build of the dealer, or it gives the
cached tree again with no change of the world.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_pure)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash bottomTree_map_monad)
open ThresholdLeanXmss.Reduction (signRound2With)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

section Step

attribute [local irreducible] MonadAttach.support

variable (D : C.Coalition) {σ : Type}

/-- The parts of `GhostRel` in terms of the right game state. -/
theorem ghostRel_cases {keys : C.Party → Option (Tsig.Keys C)} {top : Tsig.TopTree}
    {stT stF : TsigState C} {s sF : RealState C σ} {w wF : LogState hs C}
    (h : GhostRel prims keys D top (stT, s, w) (stF, sF, wF)) :
    ∃ l : SignLog C, s = { sF with log := l } ∧ w = wF ∧ l.bound = stF.bound ∧
      l.released = stF.released ∧ RefInv prims keys D sF w ∧ sF.flag = false ∧
      TopIs prims keys D top w.1.1 ∧
      (∀ b r, stF.trees b = some r → ∀ z ∈ support ((simulateQ (loggedWorld prims D)
        (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top
          b))).run w), z = (r, w)) ∧
      stF.corrupt = D.1 ∧
      ∀ r ∈ l.released, r.2.2 ∉ D.1 ∧ ((sF.operators r.2.2).bottom (Tsig.treeOf r.1)).isSome := by
  obtain ⟨hs, hw, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := h
  dsimp only at hs hw hb hr hinv hflag htop htrees hcor hrel
  refine ⟨s.log, hs, hw, hb, hr, ?_, ?_, htop, htrees, hcor, ?_⟩
  · rw [hs] at hinv
    exact hinv
  · rw [hs] at hflag
    exact hflag
  · intro r hr'
    have := hrel r hr'
    rw [hs] at this
    exact this

/-- `GhostRel` from its parts in terms of the right game state. -/
theorem ghostRel_of {keys : C.Party → Option (Tsig.Keys C)} {top : Tsig.TopTree}
    {stT stF : TsigState C} {sF : RealState C σ} {l : SignLog C} {w : LogState hs C}
    (hb : l.bound = stF.bound) (hr : l.released = stF.released) (hinv : RefInv prims keys D sF w)
    (hflag : sF.flag = false) (htop : TopIs prims keys D top w.1.1)
    (htrees : ∀ b r, stF.trees b = some r → ∀ z ∈ support ((simulateQ (loggedWorld prims D)
      (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top
        b))).run w), z = (r, w))
    (hcor : stF.corrupt = D.1)
    (hrel : ∀ r ∈ l.released, r.2.2 ∉ D.1 ∧ ((sF.operators r.2.2).bottom (Tsig.treeOf r.1)).isSome) :
    GhostRel prims keys D top (stT, { sF with log := l }, w) (stF, sF, w) :=
  ⟨rfl, rfl, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩

/-- A run of a bottom tree of the dealer that keeps the world keeps it from a larger world. -/
theorem bottomTree_replay {keys : C.Party → Option (Tsig.Keys C)} {top : Tsig.TopTree}
    {b : Fin (2 ^ LAYER_HEIGHT)} {r : Option Tsig.BottomTree} {w w' : LogState hs C}
    (h : ∀ z ∈ support ((simulateQ (loggedWorld prims D) (free (Tsig.bottomTree prims.hash.toHash
      (gameParam D keys) (gameSeeds D keys) top b))).run w), z = (r, w)) (hle : w.1.1 ≤ w'.1.1) :
    ∀ z ∈ support ((simulateQ (loggedWorld prims D) (free (Tsig.bottomTree prims.hash.toHash
      (gameParam D keys) (gameSeeds D keys) top b))).run w'), z = (r, w') := by
  intro z hz
  obtain ⟨z0, hz0⟩ := OracleComp.support_nonempty ((simulateQ (loggedWorld prims D)
    (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top b))).run w)
  have e0 := h z0 hz0
  have e1 := loggedFree_replay prims D _ (onlySign_bottomTree prims _ _ _ _) w z0 hz0 w'
    (by rw [e0]; exact hle) z hz
  rw [e1, e0]

/-- The relation stays when the world grows with no input of the table. -/
theorem ghostRel_world {keys : C.Party → Option (Tsig.Keys C)} {top : Tsig.TopTree}
    {stT stF : TsigState C} {sF : RealState C σ} {l : SignLog C} {w w' : LogState hs C}
    (h : GhostRel prims keys D top (stT, { sF with log := l }, w) (stF, sF, w))
    (hle : w.1.1 ≤ w'.1.1) (hmpc : NoMpc prims w'.1.1) :
    GhostRel prims keys D top (stT, { sF with log := l }, w') (stF, sF, w') := by
  obtain ⟨l', hl, -, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := ghostRel_cases prims D h
  have hl' : l = l' := congrArg RealState.log hl
  subst hl'
  exact ghostRel_of prims D hb hr (refInv_mono prims D hinv hle hmpc) hflag
    (fun hf hg ha => htop hf hg (Agrees.mono hle ha))
    (fun b r hb' => bottomTree_replay prims D (htrees b r hb') hle) hcor hrel

theorem runSig_inWorld {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (st : TsigState C) (s : RealState C σ) (w : LogState hs C) :
    runSig (StateT.lift (inWorld (loggedWorld prims D) oa) :
      StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α) (st, s, w) =
      (fun p => (p.1, (st, s, p.2))) <$> (simulateQ (loggedWorld prims D) oa).run w := by
  simp [runSig, inWorld, StateT.run_lift]

/-- A local computation of the honest operators keeps the state of the game. -/
theorem sharedLift_run {α : Type} (X : OracleComp (LocalSpec hs C) α) (s : RealState C σ)
    (w : LogState hs C) :
    ((sharedLift (loggedWorld prims D) X : SharedM C ProbComp (LogState hs C) σ α).run s).run w =
      (fun p => ((p.1, s), p.2)) <$> (simulateQ (loggedWorld prims D) (free X)).run w := by
  simp [sharedLift, inWorld, StateT.run_lift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_map' {α β : Type} (f : α → β) (oa : OracleComp (LocalSpec hs C) α) :
    free (f <$> oa) = f <$> free oa :=
  simulateQ_map _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem operatorSpec_round2 (i : C.Party) (J : C.Quorum) (e : LeafIndex) (message : Message)
    (parts : C.Party → Digest) :
    (Tsig.OperatorSpec C).Range (.round2 i J e message parts) = Option (Vector (Option Digest) V) :=
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem operatorSpec_tree (b : Fin (2 ^ LAYER_HEIGHT)) :
    (Tsig.OperatorSpec C).Range (.tree b) = Option (Tsig.BottomTree × Digest) := rfl

/-- Round 1 of the dealer as one computation. -/
theorem round1Oracle_run (dealt : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party)
    (J : C.Quorum) (e : LeafIndex) (message : Message) (st : TsigState C) :
    (round1Oracle dealt i J e message).run st =
      if i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound e).any (· ≠ message) then pure (none, st) else
        (fun p => (some p, { st with bound := Function.update st.bound e (some message) })) <$>
          dealt.part i J (.randomizer .bottom e) message := by
  unfold round1Oracle
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hc
  · rfl
  · simp [StateT.run_bind, StateT.run_set, StateT.run_map]

/-- `probEvent_bind_le_of_support` for an event that `simp` moved into the continuations. -/
theorem prEvent_bind_le_of_support' {α : Type} (oa : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support oa, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (oa >>= f) ≤ prEvent (oa >>= g) := by
  have := probEvent_bind_le_of_support oa f g (fun z => z) (fun z => z) (by simpa using h)
  simpa using this

/-- A bind whose first program has one outcome. -/
theorem prEvent_bind_le_of_eq {α : Type} (oa : ProbComp α) (f : α → ProbComp Prop) (a : α)
    (h : ∀ z ∈ support oa, z = a) (Y : ℝ≥0∞) (hY : prEvent (f a) ≤ Y) : prEvent (oa >>= f) ≤ Y := by
  have := prEvent_bind_le_of_forall_le_of_support oa f (fun z => z) (ε := Y) fun z hz => by
    rw [h z hz]; simpa using hY
  simpa using this

/-- A bind whose first program gives outcomes with a bound on their continuations. -/
theorem prEvent_bind_le_of_forall {α : Type} (oa : ProbComp α) (f : α → ProbComp Prop) (Y : ℝ≥0∞)
    (h : ∀ z ∈ support oa, prEvent (f z) ≤ Y) : prEvent (oa >>= f) ≤ Y := by
  have := prEvent_bind_le_of_forall_le_of_support oa f (fun z => z) (ε := Y) fun z hz => by
    simpa using h z hz
  simpa using this

/-- The relation of the step, with the escape of a flag on the left. -/
abbrev StepRel (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) {α : Type}
    (oT oF : α × (TsigState C × RealState C σ × LogState hs C)) : Prop :=
  oT.2.2.1.flag = true ∨ (oT.1 = oF.1 ∧ GhostRel prims keys D top oT.2 oF.2)

/-- A computation of the world on both sides. -/
theorem ghostStep_world (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    LeArrow (GhostRel prims keys D top (σ := σ))
      (runSig (StateT.lift (inWorld (loggedWorld prims D) oa) :
        StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α))
      (runSig (StateT.lift (inWorld (loggedWorld prims D) oa) :
        StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) α))
      (StepRel prims D keys top) := by
  rintro ⟨stT, s, w⟩ ⟨stF, sF, w'⟩ h
  obtain ⟨l, rfl, rfl, -, -, hinv, -⟩ := ghostRel_cases prims D h
  intro γ δ kT kF ET EF hk
  rw [runSig_inWorld, runSig_inWorld, bind_map_left, bind_map_left]
  exact probEvent_bind_le_of_support _ _ _ _ _ fun p hp => hk _ _ (Or.inr ⟨rfl,
    ghostRel_world prims D h (loggedWorld_cache_le prims D oa w p hp)
      (loggedWorld_noMpc prims D oa w hinv.2.1 p hp)⟩)

/-- The cell of the state of the adversary on both sides. -/
theorem ghostStep_cell (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (q : StateQuery σ) :
    LeArrow (GhostRel prims keys D top (σ := σ))
      (runSig (StateT.lift (match q with
        | .read => (·.adversary) <$> get
        | .write state => modify fun s => { s with adversary := state } :
          SharedM C ProbComp (LogState hs C) σ (StateSpec σ q)) :
        StateT (TsigState C) (SharedM C ProbComp (LogState hs C) σ) (StateSpec σ q)))
      (runSig (sigCell (C := C) (hs := hs) σ q)) (StepRel prims D keys top) := by
  rintro ⟨stT, s, w⟩ ⟨stF, sF, w'⟩ h
  obtain ⟨l, rfl, rfl, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := ghostRel_cases prims D h
  intro γ δ kT kF ET EF hk
  rcases q with _ | state
  · simp only [runSig, sigCell, StateT.run_lift, StateT.run_bind,
      StateT.run_pure]
    exact hk _ _ (Or.inr ⟨rfl, h⟩)
  · simp only [runSig, sigCell, 
      map_pure]
    exact hk _ _ (Or.inr ⟨rfl, ghostRel_of prims D (sF := { sF with adversary := state }) hb hr
      hinv hflag htop htrees hcor hrel⟩)

/-- A signing request of the first round on both sides. -/
theorem ghostStep_round1 (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (net : NetAdversary (RoSpec hs C) C E) (i : C.Party) (J : C.Quorum) (e : LeafIndex)
    (message : Message) :
    LeArrow (GhostRel prims keys D top (σ := net.State))
      (runSig (StateT.lift (ghostOracles prims K circuits settings runLimit D net (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys) top (.round1 i J e message))))
      (runSig (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none) (coupleDealer prims keys D top) (.round1 i J e message)))
      (StepRel prims D keys top) := by
  rintro ⟨stT, s, w⟩ ⟨stF, sF, w'⟩ h
  obtain ⟨l, rfl, rfl, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := ghostRel_cases prims D h
  intro γ δ kT kF ET EF hk
  simp only [runSig, ghostOracles, sharedOwnOracles, sharedDealerOracles, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_get, pure_bind, bind_assoc]
  have hkeys := hinv.1 i
  have triv : Pr{let x ← kT (none, stT, { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true, log := l }, w)}[ET x] ≤
      Pr{let x ← kF (none, stF, { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true }, w)}[EF x] :=
    hk _ _ (Or.inr ⟨rfl, ghostRel_of prims D (sF := { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true }) hb hr hinv hflag htop htrees hcor
      hrel⟩)
  rcases hk1 : (sF.operators i).keys with _ | k <;>
    rcases ht1 : (sF.operators i).top with _ | tp <;>
    rcases hb1 : (sF.operators i).bottom (Tsig.treeOf e) with _ | bt <;>
    simp only [heldAnswer, hk1, ht1, hb1, tsigOracles, sharedSignLift, StateT.run_mk,
      coupleDealer, dealtWith] <;>
    dsimp only [Tsig.OperatorSpec] at kT kF hk triv ⊢
  rotate_right
  · rename_i k tp bt
    have hkey : (keys i).getD noKeys = k := by rw [← hkeys, hk1]; rfl
    simp only [round1Oracle_run, hcor, ← hb, sharedLift_run, 
      
      StateT.run_pure, StateT.run_set, map_bind, bind_map_left, map_pure, pure_bind, bind_assoc,
      hkey]
    by_cases hcond : i ∈ D.1 ∨ i ∉ J.1 ∨ Option.any (fun x => decide (x ≠ message)) (l.bound e) = true
    · simp only [hcond, ite_true]
      erw [sharedLift_run]
      simp only [free_pure, simulateQ_pure, StateT.run_pure, pure_bind, 
        StateT.run_set]
      exact triv
    · simp only [hcond, ite_false]
      erw [sharedLift_run, free_map', simulateQ_map, StateT.run_map]
      simp only [free_bind, free_pure, simulateQ_bind,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, 
          bind_map_left, pure_bind, bind_assoc]
      refine prEvent_bind_le_of_support' _ _ _ fun p hp => ?_
      refine hk _ _ (Or.inr ⟨rfl, ?_⟩)
      exact ghostRel_world prims D (ghostRel_of prims D (stT := stT) (sF := { sF with
        closed := Function.update sF.closed (Tsig.treeOf e) true })
        (stF := { stF with corrupt := D.1, bound := Function.update l.bound e (some message) })
        (l := { l with bound := Function.update l.bound e (some message) }) rfl hr hinv hflag htop
        htrees rfl hrel) (loggedWorld_cache_le prims D _ w p hp)
        (loggedWorld_noMpc prims D _ w hinv.2.1 p hp)
  all_goals
    simp only [sharedLift_run, free_pure, simulateQ_pure, StateT.run_pure, 
      StateT.run_set, map_pure, pure_bind]
    exact triv

/-- With `H` fixed to `h`, a bottom tree of the dealer is its value with the fixed signing hash. -/
theorem simulateQ_fixedLocal_bottomTree (h : (t : ι) → hs.Range t) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ (fixedLocal prims h) (Tsig.bottomTree prims.hash.toHash publicParam seeds top b) =
      pure (Tsig.bottomTree (tsigAt prims h) publicParam seeds top b).run := by
  rw [bottomTree_map_monad (fun {β} oa => simulateQ (fixedLocal prims h) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    DkgCompletenessProof.mapHash_fixedLocal,
    ← bottomTree_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind,
    DkgCompletenessProof.tsigAt_eq]

/-- With the invariant, no flag and the top tree of the dealer, the dealer build of a bottom tree
that an honest operator holds gives that held tree. -/
theorem bottomTree_held {keys : C.Party → Option (Tsig.Keys C)} {s : RealState C σ}
    {w : LogState hs C} (hinv : RefInv prims keys D s w) (hflag : s.flag = false)
    {top : Tsig.TopTree} (htop : TopIs prims keys D top w.1.1) {k : C.Party}
    {b : Fin (2 ^ LAYER_HEIGHT)} {bt : Tsig.BottomTree} (hk : k ∉ D.1)
    (hbt : (s.operators k).bottom b = some bt) (hf : (t : ι) → hs.Range t) (hg : Good prims hf)
    (ha : Agrees hf w.1.1) :
    ∀ a ∈ support (simulateQ (fixedLocal prims hf) (Tsig.bottomTree prims.hash.toHash
      (gameParam D keys) (gameSeeds D keys) top b)), a = some bt := by
  have hout := hinv.2.2 hflag
  have hkeys : (fun i => (s.operators i).keys) = keys := funext hinv.1
  obtain ⟨t, htk, hD⟩ := (hout.2 k hk hf hg ha).2 b bt hbt
  obtain ⟨tree, leaves, h1, h2, -⟩ := (hout.2 k hk hf hg ha).1 t htk
  rw [hkeys] at hD h1
  unfold refOutput at hD h1
  rw [referenceTree_top, Option.some.injEq, TreeOutput.top.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [htop hf hg ha] at h2
  rw [referenceTree_bottom (tsigAt prims hf) (gameSeeds D keys) (gameParam D keys) top t
    (by rw [h2]) (by rw [h2]) b] at hD
  intro a ha'
  rw [simulateQ_fixedLocal_bottomTree, support_pure, Set.mem_singleton_iff] at ha'
  subst ha'
  rcases hr : (Tsig.bottomTree (tsigAt prims hf) (gameParam D keys) (gameSeeds D keys) top b).run
    with _ | r
  · rw [hr] at hD
    cases hD
  · rw [hr] at hD
    simp only [Option.map_some, Option.some.injEq, TreeOutput.bottom.injEq] at hD
    rw [hD]

/-- The rest of round 2 of the dealer after the bottom tree. -/
def round2Rest (dealt : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party) (J : C.Quorum)
    (e : LeafIndex) (message : Message) (parts : C.Party → Digest) (r : Option Tsig.BottomTree)
    (st : TsigState C) :
    OracleComp (LocalSpec hs C) (Option (Vector (Option Digest) V) × TsigState C) :=
  match r with
  | none => pure (none, st)
  | some tree => (fun v => match v with
      | none => (none, st)
      | some values => (some values, { st with released := st.released ++ [(e, message, i)] })) <$>
      (dealt.part i J (.randomizer .bottom e) message >>= fun own =>
        signRound2With prims.hash.toHash (fun x => dealt.part i J x message) dealt.publicParam J
          tree.commitments[Tsig.keyOf e] e message (Function.update parts i own))

/-- Round 2 of the dealer as one computation, when its checks pass. -/
theorem round2Oracle_run (dealt : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party)
    (J : C.Quorum) (e : LeafIndex) (message : Message) (parts : C.Party → Digest)
    (st : TsigState C) (hc : ¬ (i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message)) :
    (round2Oracle prims.hash.toHash dealt i J e message parts).run st =
      match st.trees (Tsig.treeOf e) with
      | some r => round2Rest prims D dealt i J e message parts r st
      | none => dealt.bottom (Tsig.treeOf e) >>= fun r =>
          round2Rest prims D dealt i J e message parts r
            { st with trees := Function.update st.trees (Tsig.treeOf e) (some r) } := by
  unfold round2Oracle bottomOnce
  simp only [StateT.run_bind, StateT.run_get, pure_bind, if_neg hc]
  rcases htr : st.trees (Tsig.treeOf e) with _ | r
  · simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
      StateT.run_modify, pure_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | tree
    · rfl
    · simp only [round2Rest, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_monadLift,
        bind_assoc, map_bind]
      refine bind_congr fun own => ?_
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun v => ?_
      rcases v with _ | values <;> simp [StateT.run_modify, StateT.run_pure]
  · simp only [StateT.run_pure, pure_bind]
    rcases r with _ | tree
    · rfl
    · simp only [round2Rest, pure_bind, StateT.run_bind, StateT.run_monadLift,
        bind_assoc, map_bind]
      refine bind_congr fun own => ?_
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun v => ?_
      rcases v with _ | values <;> simp [StateT.run_modify, StateT.run_pure]

/-- Round 2 of the dealer when its checks fail. -/
theorem round2Oracle_run_none (dealt : Dealt C (OracleComp (LocalSpec hs C))) (i : C.Party)
    (J : C.Quorum) (e : LeafIndex) (message : Message) (parts : C.Party → Digest)
    (st : TsigState C) (hc : i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message) :
    (round2Oracle prims.hash.toHash dealt i J e message parts).run st = pure (none, st) := by
  unfold round2Oracle
  simp only [StateT.run_bind, StateT.run_get, pure_bind, if_pos hc]
  rfl

/-- A signing request of the second round on both sides. -/
theorem ghostStep_round2 (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (net : NetAdversary (RoSpec hs C) C E) (i : C.Party) (J : C.Quorum) (e : LeafIndex)
    (message : Message) (parts : C.Party → Digest) :
    LeArrow (GhostRel prims keys D top (σ := net.State))
      (runSig (StateT.lift (ghostOracles prims K circuits settings runLimit D net (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys) top (.round2 i J e message parts))))
      (runSig (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none) (coupleDealer prims keys D top) (.round2 i J e message parts)))
      (StepRel prims D keys top) := by
  rintro ⟨stT, s, w⟩ ⟨stF, sF, w'⟩ h
  obtain ⟨l, rfl, rfl, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := ghostRel_cases prims D h
  intro γ δ kT kF ET EF hk
  simp only [runSig, ghostOracles, sharedOwnOracles, sharedDealerOracles, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_get, pure_bind, bind_assoc]
  have hkeys := hinv.1 i
  have triv : Pr{let x ← kT (none, stT, { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true, log := l }, w)}[ET x] ≤
      Pr{let x ← kF (none, stF, { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true }, w)}[EF x] :=
    hk _ _ (Or.inr ⟨rfl, ghostRel_of prims D (sF := { sF with
      closed := Function.update sF.closed (Tsig.treeOf e) true }) hb hr hinv hflag htop htrees hcor
      hrel⟩)
  rcases hk1 : (sF.operators i).keys with _ | k <;>
    rcases ht1 : (sF.operators i).top with _ | tp <;>
    rcases hb1 : (sF.operators i).bottom (Tsig.treeOf e) with _ | bt <;>
    simp only [heldAnswer, hk1, ht1, hb1, tsigOracles, sharedSignLift, StateT.run_mk,
      coupleDealer, dealtWith, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      false_and, and_false, true_and, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_modify,
      StateT.run_get, StateT.run_pure, bind_assoc] <;>
    dsimp only [Tsig.OperatorSpec] at kT kF hk triv ⊢
  rotate_right
  · have hkey : (keys i).getD noKeys = k := by rw [← hkeys, hk1]; rfl
    dsimp only [operatorSpec_round2] at kT kF hk ⊢
    by_cases hcond : i ∈ D.1 ∨ i ∉ J.1 ∨ l.bound e ≠ some message
    · have hcF : i ∈ stF.corrupt ∨ i ∉ J.1 ∨ stF.bound e ≠ some message := by rwa [hcor, ← hb]
      erw [round2Oracle_run_none prims _ i J e message parts stF hcF]
      simp only [hcond, not_true_eq_false, ↓reduceIte, StateT.run_bind, StateT.run_modify,
        StateT.run_get, pure_bind, bind_assoc, hk1, ht1, hb1]
      erw [sharedLift_run, sharedLift_run]
      simp only [free_pure, simulateQ_pure, StateT.run_pure, StateT.run_set, map_pure, pure_bind,
        bind_assoc]
      exact triv
    · have hiD : i ∉ D.1 := fun hi => hcond (Or.inl hi)
      have hcF : ¬ (i ∈ stF.corrupt ∨ i ∉ J.1 ∨ stF.bound e ≠ some message) := by
        rwa [hcor, ← hb]
      have hpar : k.publicParam = gameParam D keys :=
        parameter_eq_gameParameter D keys (by have := (hinv.2.2 hflag).1; rwa [show
          (fun j => (sF.operators j).keys) = keys from funext hinv.1] at this) i hiD k
          (by rw [← hkeys]; exact hk1)
      erw [round2Oracle_run prims D _ i J e message parts stF hcF]
      simp only [hcond, not_false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
        StateT.run_get, pure_bind, bind_assoc]
      rcases htr : stF.trees (Tsig.treeOf e) with _ | r0
      · simp only [htr]
        erw [sharedLift_run, sharedLift_run]
        simp only [map_bind, bind_map_left, bind_assoc, free_bind, simulateQ_bind, StateT.run_bind,
          Functor.map_map, pure_bind, StateT.run_pure, StateT.run_set]
        refine prEvent_bind_le_of_support' _ _ _ fun a ha => ?_
        obtain ⟨r, w1⟩ := a
        have hr1 : r = some bt := loggedFree_determined prims D _ (onlySign_bottomTree prims _ _ _ _)
          w hinv.2.1 _ (bottomTree_held prims D hinv hflag htop hiD hb1) _ ha
        subst hr1
        simp only [hk1, ht1, hb1, if_neg hcond, round2Rest, hkey, ← hpar, signRound2With_eval]
        erw [sharedLift_run, free_map', simulateQ_map, StateT.run_map]
        simp only [map_bind, bind_map_left, bind_assoc, free_bind, simulateQ_bind, StateT.run_bind,
          pure_bind, StateT.run_pure, free_pure, simulateQ_pure, map_pure]
        refine prEvent_bind_le_of_support' _ _ _ fun a2 ha2 => ?_
        refine prEvent_bind_le_of_support' _ _ _ fun a3 ha3 => ?_
        have hle1 := loggedWorld_cache_le prims D _ w _ ha
        have hle2 := loggedWorld_cache_le prims D _ w1 _ ha2
        have hle3 := loggedWorld_cache_le prims D _ a2.2 _ ha3
        have hmpc := loggedWorld_noMpc prims D _ a2.2 (loggedWorld_noMpc prims D _ w1
          (loggedWorld_noMpc prims D _ w hinv.2.1 _ ha) _ ha2) _ ha3
        have hle : w.1.1 ≤ a3.2.1.1 := le_trans hle1 (le_trans hle2 hle3)
        have final : ∀ (l' : SignLog C) (stF' : TsigState C), l'.bound = stF'.bound →
            l'.released = stF'.released → stF'.corrupt = D.1 →
            stF'.trees = Function.update stF.trees (Tsig.treeOf e) (some (some bt)) →
            (∀ r ∈ l'.released, r.2.2 ∉ D.1 ∧
              ((sF.operators r.2.2).bottom (Tsig.treeOf r.1)).isSome) →
            GhostRel prims keys D top (stT, { sF with
              closed := Function.update sF.closed (Tsig.treeOf e) true, log := l' }, a3.2)
              (stF', { sF with closed := Function.update sF.closed (Tsig.treeOf e) true },
                a3.2) := by
          intro l' stF' hb' hr' hc' ht' hrel'
          refine ghostRel_of prims D (sF := { sF with
            closed := Function.update sF.closed (Tsig.treeOf e) true }) hb' hr'
            (refInv_mono prims D hinv hle hmpc) hflag
            (fun hf hg ha' => htop hf hg (Agrees.mono hle ha')) (fun b r hbr z hz => ?_) hc' hrel'
          rw [ht'] at hbr
          by_cases hbe : b = Tsig.treeOf e
          · subst hbe
            rw [Function.update_self, Option.some.injEq] at hbr
            subst hbr
            exact loggedFree_replay prims D _ (onlySign_bottomTree prims _ _ _ _) w _ ha a3.2
              (le_trans hle2 hle3) z hz
          · rw [Function.update_of_ne hbe] at hbr
            exact bottomTree_replay prims D (htrees b r hbr) hle z hz
        obtain ⟨v, w3⟩ := a3
        rcases v with _ | values
        · exact hk _ _ (Or.inr ⟨rfl, final l _ hb hr hcor rfl hrel⟩)
        · refine hk _ _ (Or.inr ⟨rfl, final _ _ hb (by simp [hr]) hcor rfl fun x hx => ?_⟩)
          simp only [Option.isSome_some, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hrel x hx
          · exact ⟨hiD, by simp [hb1]⟩
      · have hr0 : r0 = some bt := by
          obtain ⟨z0, hz0⟩ := OracleComp.support_nonempty ((simulateQ (loggedWorld prims D)
            (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top
              (Tsig.treeOf e)))).run w)
          have := loggedFree_determined prims D _ (onlySign_bottomTree prims _ _ _ _) w hinv.2.1 _
            (bottomTree_held prims D hinv hflag htop hiD hb1) z0 hz0
          rw [htrees _ _ htr z0 hz0] at this
          exact this
        subst hr0
        simp only [htr]
        erw [sharedLift_run, sharedLift_run]
        simp only [map_bind, bind_map_left, bind_assoc, 
          Functor.map_map, pure_bind, StateT.run_pure, StateT.run_set]
        refine prEvent_bind_le_of_eq _ _ _ (htrees _ _ htr) _ ?_
        simp only [hk1, ht1, hb1, if_neg hcond, round2Rest, hkey, ← hpar, signRound2With_eval]
        erw [sharedLift_run, free_map', simulateQ_map, StateT.run_map]
        simp only [map_bind, bind_map_left, bind_assoc, free_bind, simulateQ_bind, StateT.run_bind,
          pure_bind, StateT.run_pure, free_pure, simulateQ_pure, map_pure]
        refine prEvent_bind_le_of_support' _ _ _ fun a2 ha2 => ?_
        refine prEvent_bind_le_of_support' _ _ _ fun a3 ha3 => ?_
        have hle2 := loggedWorld_cache_le prims D _ w _ ha2
        have hle3 := loggedWorld_cache_le prims D _ a2.2 _ ha3
        have hmpc := loggedWorld_noMpc prims D _ a2.2 (loggedWorld_noMpc prims D _ w hinv.2.1 _ ha2)
          _ ha3
        have hle : w.1.1 ≤ a3.2.1.1 := le_trans hle2 hle3
        have final : ∀ (l' : SignLog C) (stF' : TsigState C), l'.bound = stF'.bound →
            l'.released = stF'.released → stF'.corrupt = D.1 → stF'.trees = stF.trees →
            (∀ r ∈ l'.released, r.2.2 ∉ D.1 ∧
              ((sF.operators r.2.2).bottom (Tsig.treeOf r.1)).isSome) →
            GhostRel prims keys D top (stT, { sF with
              closed := Function.update sF.closed (Tsig.treeOf e) true, log := l' }, a3.2)
              (stF', { sF with closed := Function.update sF.closed (Tsig.treeOf e) true },
                a3.2) := by
          intro l' stF' hb' hr' hc' ht' hrel'
          refine ghostRel_of prims D (sF := { sF with
            closed := Function.update sF.closed (Tsig.treeOf e) true }) hb' hr'
            (refInv_mono prims D hinv hle hmpc) hflag
            (fun hf hg ha' => htop hf hg (Agrees.mono hle ha')) (fun b r hbr z hz => ?_) hc' hrel'
          rw [ht'] at hbr
          exact bottomTree_replay prims D (htrees b r hbr) hle z hz
        obtain ⟨v, w3⟩ := a3
        rcases v with _ | values
        · exact hk _ _ (Or.inr ⟨rfl, final l _ hb hr hcor rfl hrel⟩)
        · refine hk _ _ (Or.inr ⟨rfl, final _ _ hb (by simp [hr]) hcor rfl fun x hx => ?_⟩)
          simp only [Option.isSome_some, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hrel x hx
          · exact ⟨hiD, by simp [hb1]⟩
  all_goals
    simp only [sharedLift_run, free_pure, simulateQ_pure, StateT.run_pure, 
      StateT.run_set, map_pure, pure_bind]
    exact triv

/-- The outcome of a free computation is a value with `H` fixed to each good `h` that agrees with
the end cache. -/
theorem loggedFree_value {γ : Type} (oa : OracleComp (LocalSpec hs C) γ) (h : OnlySign prims oa)
    (w : LogState hs C) (z : γ × LogState hs C)
    (hz : z ∈ support ((simulateQ (loggedWorld prims D) (free oa)).run w))
    (hf : (t : ι) → hs.Range t) (hg : Good prims hf) (ha : Agrees hf z.2.1.1) :
    z.1 ∈ support (simulateQ (fixedLocal prims hf) oa) := by
  obtain ⟨y, hy, rfl⟩ := loggedFree_support prims D oa h w z hz
  exact (localRun_support oa w.1.1 y hy).2.2 hf hg ha

omit [Fintype E] [DecidableEq E] in
/-- Real runs of a bottom tree grow the world, keep the top trees and keep each held bottom tree. -/
theorem sharedRuns_bottom (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    ∀ (count : ℕ) (s : RealState C net.State) (w : LogState hs C),
      ∀ z ∈ support (((sharedRuns prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
          Mode.real D net publicParam seeds dealt emu (.bottom b) count).run s).run w),
        w.1.1 ≤ z.2.1.1 ∧ ∀ i, (z.1.2.operators i).top = (s.operators i).top ∧
          ∀ b' bt, (s.operators i).bottom b' = some bt → (z.1.2.operators i).bottom b' = some bt
  | 0, s, w, z, hz => by
    simp only [sharedRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun i => ⟨rfl, fun _ _ h => h⟩⟩
  | count + 1, s, w, z, hz => by
    simp only [sharedRuns, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hmay
    · rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [sharedRun_real, StateT.run_bind, StateT.run_get, pure_bind] at hy
      obtain ⟨r, hr, v, hv, hy2, hy1⟩ :=
        sharedRunWith_support prims K circuits settings D net _ (.bottom b) s w y hy
      obtain ⟨hle, hops⟩ := sharedRuns_bottom net publicParam seeds dealt emu b count y.1.2 y.2 z hz
      refine ⟨le_trans (le_trans (loggedWorld_cache_le prims D _ w r hr)
        (hy2 ▸ loggedWorld_cache_le prims D _ r.2 v hv)) hle, fun i => ⟨?_, fun b' bt hb' => ?_⟩⟩
      · rw [(hops i).1, hy1]
        rfl
      · refine (hops i).2 b' bt ?_
        rw [hy1]
        simp only [afterRun, OperatorState.keep]
        by_cases hbb : b' = b
        · subst hbb
          rw [Function.update_self, hb']
          rfl
        · rw [Function.update_of_ne hbb, hb']
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨le_rfl, fun i => ⟨rfl, fun _ _ h => h⟩⟩

/-- The rest of a tree request of the dealer after the bottom tree. -/
def treeRest (dealt : Dealt C (OracleComp (LocalSpec hs C))) (b : Fin (2 ^ LAYER_HEIGHT))
    (r : Option Tsig.BottomTree) (st : TsigState C) :
    OracleComp (LocalSpec hs C) (Option (Tsig.BottomTree × Digest) × TsigState C) :=
  match r with
  | none => pure (none, st)
  | some t => (fun ρ => (some (t, ρ), st)) <$> dealt.value (.randomizer .top (topKey b))

/-- A tree request of the dealer as one computation. -/
theorem treeOracle_run (dealt : Dealt C (OracleComp (LocalSpec hs C))) (b : Fin (2 ^ LAYER_HEIGHT))
    (st : TsigState C) :
    (treeOracle dealt b).run st =
      match st.trees b with
      | some r => treeRest dealt b r st
      | none => dealt.bottom b >>= fun r =>
          treeRest dealt b r { st with trees := Function.update st.trees b (some r) } := by
  unfold treeOracle bottomOnce
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases htr : st.trees b with _ | r
  · simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc,
      StateT.run_modify, pure_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | t
    · rfl
    · simp [treeRest, StateT.run_bind, StateT.run_monadLift, StateT.run_pure, map_eq_bind_pure_comp]
  · simp only [StateT.run_pure, pure_bind]
    rcases r with _ | t
    · rfl
    · simp [treeRest, StateT.run_bind, StateT.run_monadLift, StateT.run_pure, map_eq_bind_pure_comp]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A held bottom tree is the bottom tree of an honest holder. -/
theorem heldBottom_eq_some {operators : C.Party → OperatorState C} {b : Fin (2 ^ LAYER_HEIGHT)}
    {t : Tsig.BottomTree} (h : heldBottom D operators b = some t) :
    ∃ k, k ∉ D.1 ∧ (operators k).bottom b = some t := by
  unfold heldBottom at h
  rcases hk : C.parties.find? (fun i => i ∉ D.1 ∧ ((operators i).bottom b).isSome) with _ | k
  · rw [hk] at h
    cases h
  · have hk' := List.find?_some hk
    simp only [decide_eq_true_eq] at hk'
    rw [hk, Option.bind_some] at h
    exact ⟨k, hk'.1, h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mode_real_skip : Mode.real.skip = false := rfl

/-- A request of a bottom tree on both sides. -/
theorem ghostStep_tree (Th : HashInput → HashOutput) (keeps : RefRunKeeps prims K circuits settings Th)
    (batch : 0 < settings.batchSize) (compute : CircuitsCompute C circuits Th)
    (lanes : LanesAgree prims Th) (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) :
    LeArrow (GhostRel prims keys D top (σ := net.State))
      (runSig (StateT.lift (ghostOracles prims K circuits settings runLimit D net (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys) top (.tree b))))
      (runSig (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none) (coupleDealer prims keys D top) (.tree b)))
      (StepRel prims D keys top) := by
  rintro ⟨stT, s, w⟩ ⟨stF, sF, w'⟩ h
  obtain ⟨l, rfl, rfl, hb, hr, hinv, hflag, htop, htrees, hcor, hrel⟩ := ghostRel_cases prims D h
  intro γ δ kT kF ET EF hk
  simp only [runSig, ghostOracles, sharedOwnOracles, sharedDealerOracles, sharedSignLift]
  dsimp only [operatorSpec_tree, Tsig.OperatorSpec] at kT kF hk ⊢
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc,
    StateT.run_mk, mode_real_skip, true_or, ↓reduceIte, treeOracle_run]
  erw [sharedLift_run, sharedLift_run]
  rcases htr : stF.trees b with _ | r0
  · simp only [ghostTree, coupleDealer, dealtWith, free_bind, simulateQ_bind, StateT.run_bind,
      map_bind, bind_map_left, bind_assoc]
    refine prEvent_bind_le_of_support' _ _ _ fun a ha => ?_
    obtain ⟨r, w1⟩ := a
    have hle1 := loggedWorld_cache_le prims D _ w _ ha
    have hmpc1 := loggedWorld_noMpc prims D _ w hinv.2.1 _ ha
    dsimp only
    rcases r with _ | t
    · simp only [free_pure, simulateQ_pure, StateT.run_pure, pure_bind, treeRest]
      erw [sharedRuns_log]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun z hz => ?_
      have hinvz := sharedRuns_keeps prims K circuits settings runLimit Th keeps batch compute lanes
        keys D net _ _ _ _ (.bottom b) 1 sF w1 (refInv_mono prims D hinv hle1 hmpc1) z hz
      obtain ⟨hlez, hopz⟩ := sharedRuns_bottom prims K circuits settings runLimit D net _ _ _ _ b 1
        sF w1 z hz
      have hrelz : ∀ x ∈ l.released, x.2.2 ∉ D.1 ∧
          ((z.1.2.operators x.2.2).bottom (Tsig.treeOf x.1)).isSome := by
        intro x hx
        obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.1 (hrel x hx).2
        exact ⟨(hrel x hx).1, by rw [(hopz _).2 _ _ hbt]; rfl⟩
      have htopz : TopIs prims keys D top z.2.1.1 :=
        fun hf hg ha' => htop hf hg (Agrees.mono (le_trans hle1 hlez) ha')
      by_cases hflt : z.1.2.flag = true
      · rcases hh : heldBottom D z.1.2.operators b with _ | t
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inl hflt)
        · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          erw [sharedLift_run]
          simp only [bind_map_left]
          exact prEvent_bind_le_of_forall _ _ _ fun p _ => hk _ _ (Or.inl hflt)
      · have hflz : z.1.2.flag = false := by simpa using hflt
        have hheld : heldBottom D z.1.2.operators b = none := by
          rcases hh : heldBottom D z.1.2.operators b with _ | t
          · rfl
          exfalso
          obtain ⟨k, hkD, hkb⟩ := heldBottom_eq_some D hh
          obtain ⟨hf, hg, haf⟩ := exists_good_agrees prims hinvz.2.1
          have h1 := bottomTree_held prims D hinvz hflz htopz hkD hkb hf hg haf
          have h2 := loggedFree_value prims D _ (onlySign_bottomTree prims _ _ _ _) w _ ha hf hg
            (Agrees.mono hlez haf)
          exact absurd (h1 _ h2) (by simp)
        simp only [hheld, StateT.run_pure]
        refine hk _ _ (Or.inr ⟨rfl, ghostRel_of prims D (sF := z.1.2)
          (stF := { stF with trees := Function.update stF.trees b (some none) }) hb hr hinvz hflz
          htopz (fun b' r hb' z' hz' => ?_) hcor hrelz⟩)
        dsimp only at hb'
        by_cases hbe : b' = b
        · subst hbe
          rw [Function.update_self, Option.some.injEq] at hb'
          subst hb'
          exact loggedFree_replay prims D _ (onlySign_bottomTree prims _ _ _ _) w _ ha z.2 hlez z' hz'
        · rw [Function.update_of_ne hbe] at hb'
          exact bottomTree_replay prims D (htrees b' r hb') (le_trans hle1 hlez) z' hz'
    · simp only [treeRest, free_bind, free_pure, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, pure_bind, bind_assoc]
      erw [free_map', simulateQ_map, StateT.run_map]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun q hq => ?_
      obtain ⟨ρ, w2⟩ := q
      have hle2 := loggedWorld_cache_le prims D _ w1 _ hq
      have hmpc2 := loggedWorld_noMpc prims D _ w1 hmpc1 _ hq
      dsimp only
      erw [sharedRuns_log]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun z hz => ?_
      have hinvz := sharedRuns_keeps prims K circuits settings runLimit Th keeps batch compute lanes
        keys D net _ _ _ _ (.bottom b) 1 sF w2
        (refInv_mono prims D hinv (le_trans hle1 hle2) hmpc2) z hz
      obtain ⟨hlez, hopz⟩ := sharedRuns_bottom prims K circuits settings runLimit D net _ _ _ _ b 1
        sF w2 z hz
      have hrelz : ∀ x ∈ l.released, x.2.2 ∉ D.1 ∧
          ((z.1.2.operators x.2.2).bottom (Tsig.treeOf x.1)).isSome := by
        intro x hx
        obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.1 (hrel x hx).2
        exact ⟨(hrel x hx).1, by rw [(hopz _).2 _ _ hbt]; rfl⟩
      have hlez' : w.1.1 ≤ z.2.1.1 := le_trans hle1 (le_trans hle2 hlez)
      have htopz : TopIs prims keys D top z.2.1.1 :=
        fun hf hg ha' => htop hf hg (Agrees.mono hlez' ha')
      have rel : z.1.2.flag = false → GhostRel prims keys D top
          (stT, { z.1.2 with log := l }, z.2)
          ({ stF with trees := Function.update stF.trees b (some (some t)) }, z.1.2, z.2) := by
        intro hflz
        refine ghostRel_of prims D (sF := z.1.2) hb hr hinvz hflz htopz
          (fun b' r hb' z' hz' => ?_) hcor hrelz
        dsimp only at hb'
        by_cases hbe : b' = b
        · subst hbe
          rw [Function.update_self, Option.some.injEq] at hb'
          subst hb'
          exact loggedFree_replay prims D _ (onlySign_bottomTree prims _ _ _ _) w _ ha z.2
            (le_trans hle2 hlez) z' hz'
        · rw [Function.update_of_ne hbe] at hb'
          exact bottomTree_replay prims D (htrees b' r hb') hlez' z' hz'
      by_cases hflt : z.1.2.flag = true
      · rcases hh : heldBottom D z.1.2.operators b with _ | t'
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inl hflt)
        · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          erw [sharedLift_run]
          simp only [bind_map_left]
          exact prEvent_bind_le_of_forall _ _ _ fun p _ => hk _ _ (Or.inl hflt)
      · have hflz : z.1.2.flag = false := by simpa using hflt
        rcases hh : heldBottom D z.1.2.operators b with _ | t'
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inr ⟨rfl, rel hflz⟩)
        · have hkz : (fun i => (z.1.2.operators i).keys) = keys := funext hinvz.1
          simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, hkz]
          erw [sharedLift_run]
          simp only [bind_map_left]
          refine prEvent_bind_le_of_eq _ _ _ (loggedFree_replay prims D _
            (FirstCounts.onlySign_F prims _ _) w1 _ hq z.2 hlez) _ ?_
          exact hk _ _ (Or.inr ⟨rfl, rel hflz⟩)
  · obtain ⟨z0, hz0⟩ := OracleComp.support_nonempty ((simulateQ (loggedWorld prims D)
      (free (Tsig.bottomTree prims.hash.toHash (gameParam D keys) (gameSeeds D keys) top b))).run w)
    have ha := hz0
    rw [htrees _ _ htr z0 hz0] at ha
    simp only [ghostTree, coupleDealer, dealtWith, free_bind, simulateQ_bind, StateT.run_bind,
      map_bind, bind_map_left, bind_assoc]
    refine prEvent_bind_le_of_eq _ _ _ (htrees _ _ htr) _ ?_
    dsimp only
    rcases r0 with _ | t
    · simp only [free_pure, simulateQ_pure, StateT.run_pure, pure_bind, treeRest]
      erw [sharedRuns_log]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun z hz => ?_
      have hinvz := sharedRuns_keeps prims K circuits settings runLimit Th keeps batch compute lanes
        keys D net _ _ _ _ (.bottom b) 1 sF w hinv z hz
      obtain ⟨hlez, hopz⟩ := sharedRuns_bottom prims K circuits settings runLimit D net _ _ _ _ b 1
        sF w z hz
      have hrelz : ∀ x ∈ l.released, x.2.2 ∉ D.1 ∧
          ((z.1.2.operators x.2.2).bottom (Tsig.treeOf x.1)).isSome := by
        intro x hx
        obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.1 (hrel x hx).2
        exact ⟨(hrel x hx).1, by rw [(hopz _).2 _ _ hbt]; rfl⟩
      have htopz : TopIs prims keys D top z.2.1.1 :=
        fun hf hg ha' => htop hf hg (Agrees.mono hlez ha')
      by_cases hflt : z.1.2.flag = true
      · rcases hh : heldBottom D z.1.2.operators b with _ | t
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inl hflt)
        · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          erw [sharedLift_run]
          simp only [bind_map_left]
          exact prEvent_bind_le_of_forall _ _ _ fun p _ => hk _ _ (Or.inl hflt)
      · have hflz : z.1.2.flag = false := by simpa using hflt
        have hheld : heldBottom D z.1.2.operators b = none := by
          rcases hh : heldBottom D z.1.2.operators b with _ | t
          · rfl
          exfalso
          obtain ⟨k, hkD, hkb⟩ := heldBottom_eq_some D hh
          obtain ⟨hf, hg, haf⟩ := exists_good_agrees prims hinvz.2.1
          have h1 := bottomTree_held prims D hinvz hflz htopz hkD hkb hf hg haf
          have h2 := loggedFree_value prims D _ (onlySign_bottomTree prims _ _ _ _) w _ ha hf hg
            (Agrees.mono hlez haf)
          exact absurd (h1 _ h2) (by simp)
        simp only [hheld, StateT.run_pure]
        exact hk _ _ (Or.inr ⟨rfl, ghostRel_of prims D (sF := z.1.2) hb hr hinvz hflz htopz
          (fun b' r hb' => bottomTree_replay prims D (htrees b' r hb') hlez) hcor hrelz⟩)
    · simp only [treeRest, free_pure, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc,
        free_bind, simulateQ_bind, StateT.run_bind]
      erw [free_map', simulateQ_map, StateT.run_map]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun q hq => ?_
      obtain ⟨ρ, w2⟩ := q
      have hle2 := loggedWorld_cache_le prims D _ w _ hq
      have hmpc2 := loggedWorld_noMpc prims D _ w hinv.2.1 _ hq
      dsimp only
      erw [sharedRuns_log]
      simp only [bind_map_left]
      refine prEvent_bind_le_of_support' _ _ _ fun z hz => ?_
      have hinvz := sharedRuns_keeps prims K circuits settings runLimit Th keeps batch compute lanes
        keys D net _ _ _ _ (.bottom b) 1 sF w2 (refInv_mono prims D hinv hle2 hmpc2) z hz
      obtain ⟨hlez, hopz⟩ := sharedRuns_bottom prims K circuits settings runLimit D net _ _ _ _ b 1
        sF w2 z hz
      have hrelz : ∀ x ∈ l.released, x.2.2 ∉ D.1 ∧
          ((z.1.2.operators x.2.2).bottom (Tsig.treeOf x.1)).isSome := by
        intro x hx
        obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.1 (hrel x hx).2
        exact ⟨(hrel x hx).1, by rw [(hopz _).2 _ _ hbt]; rfl⟩
      have hlez' : w.1.1 ≤ z.2.1.1 := le_trans hle2 hlez
      have htopz : TopIs prims keys D top z.2.1.1 :=
        fun hf hg ha' => htop hf hg (Agrees.mono hlez' ha')
      have rel : z.1.2.flag = false → GhostRel prims keys D top
          (stT, { z.1.2 with log := l }, z.2) (stF, z.1.2, z.2) := fun hflz =>
        ghostRel_of prims D (sF := z.1.2) hb hr hinvz hflz htopz
          (fun b' r hb' => bottomTree_replay prims D (htrees b' r hb') hlez') hcor hrelz
      by_cases hflt : z.1.2.flag = true
      · rcases hh : heldBottom D z.1.2.operators b with _ | t'
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inl hflt)
        · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          erw [sharedLift_run]
          simp only [bind_map_left]
          exact prEvent_bind_le_of_forall _ _ _ fun p _ => hk _ _ (Or.inl hflt)
      · have hflz : z.1.2.flag = false := by simpa using hflt
        rcases hh : heldBottom D z.1.2.operators b with _ | t'
        · simp only [StateT.run_pure]
          exact hk _ _ (Or.inr ⟨rfl, rel hflz⟩)
        · have hkz : (fun i => (z.1.2.operators i).keys) = keys := funext hinvz.1
          simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, hkz]
          erw [sharedLift_run]
          simp only [bind_map_left]
          refine prEvent_bind_le_of_eq _ _ _ (loggedFree_replay prims D _
            (FirstCounts.onlySign_F prims _ _) w _ hq z.2 hlez) _ ?_
          exact hk _ _ (Or.inr ⟨rfl, rel hflz⟩)

/-- A corruption on both sides. -/
theorem ghostStep_corrupt (keys : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (net : NetAdversary (RoSpec hs C) C E) (i : C.Party) :
    LeArrow (GhostRel prims keys D top (σ := net.State))
      (runSig (StateT.lift (ghostOracles prims K circuits settings runLimit D net (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys) top (.corrupt i))))
      (runSig (sharedDealerOracles prims K circuits settings runLimit (loggedWorld prims D) Prod.fst
        Mode.real D net (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (fun _ => none) (coupleDealer prims keys D top) (.corrupt i)))
      (StepRel prims D keys top) := by
  rintro uT uF h γ δ kT kF ET EF hk
  simp only [runSig, ghostOracles, sharedOwnOracles, sharedDealerOracles, StateT.run_lift,
    StateT.run_pure, pure_bind, map_pure]
  exact hk _ _ (Or.inr ⟨rfl, h⟩)

end Step

/-- `GhostStep` holds for each call of the signing phase, with the ghosts and with the dealer. -/
theorem ghostStep (Th : HashInput → HashOutput) : GhostStep prims K circuits settings runLimit Th := by
  intro keeps batch compute lanes keys D A top t
  rcases t with t | q | q
  · exact ghostStep_world prims D keys top _
  · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · exact ghostStep_corrupt prims K circuits settings runLimit D keys top A.net i
    · exact ghostStep_tree prims K circuits settings runLimit D Th keeps batch compute lanes keys top
        A.net b
    · exact ghostStep_round1 prims K circuits settings runLimit D keys top A.net i J e message
    · exact ghostStep_round2 prims K circuits settings runLimit D keys top A.net i J e message parts
  · rcases q with _ | state
    · exact ghostStep_cell prims D keys top .read
    · exact ghostStep_cell prims D keys top (.write state)

end ThresholdLeanXmssSecurity.DkgSecurityProof
