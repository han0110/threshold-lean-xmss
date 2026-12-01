module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Erase
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Step
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.ClassFacts
public import ThresholdLeanXmssDkg.Proofs.World.InlineGame
public import ThresholdLeanXmss.Proofs.Bytes.Refinement
import EthLib.Cryptography.Proofs.Xmss.Ots

/-!
# The glue and the win test of `GhostCouple`

`ghostCouple_of_parts` proves `GhostCouple` from `GhostStep` and `GhostWin`. `ghostWin` proves
`GhostWin`. With `t` signers of a key, an honest operator released a chain part at that key, so it
holds the bottom tree of the key. With a fixed hash, the signature from that held tree is the honest
signature of the dealer, and a ghost call of the honest signature
before the test fixes the value of the test.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (OnlySign onlySign_iff onlySign_bind
  onlySign_pure onlyVal allQueries_onlyVal onlyHash mapHash_onlyHash lanesAgree_signLanes)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash bottomTree_map_monad topTree_map_monad
  honestSignature_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-! ## The win test of `GhostCouple` -/

section Win

attribute [local irreducible] MonadAttach.support

variable (D : C.Coalition) {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, the signature from a held tree is its value with the fixed signing
hash. -/
theorem simulateQ_fixedLocal_heldSignature (h : (t : ι) → hs.Range t) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (tree : Tsig.BottomTree) (leafIndex : LeafIndex) (message : Message) :
    simulateQ (fixedLocal prims h) (heldSignature prims.hash.toHash publicParam seeds tree leafIndex
      message) = pure (heldSignature (tsigAt prims h) publicParam seeds tree leafIndex message).run := by
  rw [heldSignature_map_monad (fun {β} oa => simulateQ (fixedLocal prims h) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    DkgCompletenessProof.mapHash_fixedLocal,
    ← heldSignature_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind,
    DkgCompletenessProof.tsigAt_eq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, the honest signature of the dealer is its value with the fixed signing
hash. -/
theorem simulateQ_fixedLocal_honestSignature (h : (t : ι) → hs.Range t) (dealer : Tsig.Dealer C)
    (leafIndex : LeafIndex) (message : Message) :
    simulateQ (fixedLocal prims h) (Tsig.honestSignature prims.hash.toHash dealer leafIndex message) =
      pure (Tsig.honestSignature (tsigAt prims h) dealer leafIndex message).run := by
  rw [honestSignature_map_monad (fun {β} oa => simulateQ (fixedLocal prims h) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    DkgCompletenessProof.mapHash_fixedLocal,
    ← honestSignature_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind,
    DkgCompletenessProof.tsigAt_eq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signature from a held tree calls `H` only off the setup cells. -/
theorem onlySign_heldSignature (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tsig.BottomTree) (leafIndex : LeafIndex) (message : Message) :
    OnlySign prims (heldSignature prims.hash.toHash publicParam seeds tree leafIndex message) := by
  have hL := lanesAgree_signLanes prims
  rw [onlySign_iff, ← heldSignature_withLanes hL, ← mapHash_onlyHash,
    ← heldSignature_map_monad (m := GameCount.Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

theorem monitorRun_bind {α β : Type} (oa : OracleComp (LocalSpec hs C) α)
    (f : α → OracleComp (LocalSpec hs C) β) :
    monitorRun prims D (oa >>= f) = monitorRun prims D oa >>= fun a => monitorRun prims D (f a) := by
  simp only [monitorRun, free_bind, simulateQ_bind]

theorem prEvent_sharedLift (X : OracleComp (LocalSpec hs C) Bool) (s : RealState C σ)
    (w : LogState hs C) (hflag : s.flag = false) :
    Pr{let z ← ((sharedLift (loggedWorld prims D) X : SharedM C ProbComp (LogState hs C) σ Bool).run
      s).run w}[z.1.1 = true ∧ z.1.2.flag = false] =
      Pr{let z ← (monitorRun prims D X).run w}[z.1 = true] := by
  rw [sharedLift_run]
  simp [monitorRun, hflag]

/-- A ghost free computation can be put in front of a free computation. -/
theorem obsW_ghost {γ α : Type} (g : OracleComp (LocalSpec hs C) γ) (hg : OnlySign prims g)
    (oa : OracleComp (LocalSpec hs C) α) :
    ObsW prims D (monitorRun prims D g >>= fun _ => monitorRun prims D oa) (monitorRun prims D oa) := by
  have hc : CommW prims D (monitorRun prims D oa) :=
    commW_world prims D _ (UsedHit.allQueries_of_noCall (Collision.noProgram_free _))
  have h := (obsW_monitor prims D g hg ()).bind_left prims D (f := fun _ => monitorRun prims D oa)
    fun _ => hc
  simpa using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A result with one value on each outcome wins at most as often as that value. -/
theorem prEvent_le_of_value {W : Type} (X : ProbComp (Bool × W)) (b : Bool) (w : W)
    (h : ∀ z ∈ support X, z.1 = b) :
    Pr{let z ← X}[z.1 = true] ≤ Pr{let z ← (pure (b, w) : ProbComp (Bool × W))}[z.1 = true] := by
  cases b
  · rw [prEvent_eq_zero_of_forall_mem_support X _ fun z hz => by simp [h z hz]]
    exact zero_le
  · simp only [prEvent_pure, ite_true]
    exact prEvent_le_one _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the coalition as the corrupt operators, `t` signers of a key include an honest release. -/
theorem exists_release {st : TsigState C} (hc : st.corrupt = D.1) {e : LeafIndex} {message : Message}
    (hcard : ¬ (signersAt st e message).card < C.t) :
    ∃ r ∈ st.released, r.1 = e ∧ r.2.1 = message ∧ r.2.2 ∉ D.1 := by
  by_contra h
  push Not at h
  apply hcard
  have hsub : signersAt st e message ⊆ D.1 := by
    intro x hx
    unfold signersAt at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rwa [hc] at hx
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨r, ⟨hr, he, hm⟩, rfl⟩ := hx
      exact h r hr he hm
  have := Finset.card_le_card hsub
  have := D.2
  have := C.one_le_t
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest holder of a bottom tree gives a held bottom tree. -/
theorem heldBottom_of_holder {operators : C.Party → OperatorState C} {b : Fin (2 ^ LAYER_HEIGHT)}
    {k : C.Party} (hk : k ∉ D.1) (hb : ((operators k).bottom b).isSome) :
    ∃ bt, heldBottom D operators b = some bt := by
  unfold heldBottom
  rcases hf : C.parties.find? (fun i => decide (i ∉ D.1 ∧ ((operators i).bottom b).isSome)) with
    _ | i
  · rw [List.find?_eq_none] at hf
    exact absurd (by simp [hk, hb]) (hf k (List.mem_finRange k))
  · have hi := List.find?_some hf
    simp only [decide_eq_true_eq] at hi
    rw [Option.bind_some]
    exact Option.isSome_iff_exists.1 hi.2

theorem ghostWin : GhostWin prims := by
  intro keys D σ top uT uF forgery hG
  obtain ⟨stT, sT, w⟩ := uT
  obtain ⟨stF, sF, wF⟩ := uF
  obtain ⟨huu, hw, -, hrel, hinv, hflag, htop, -, hcorD, hreleased⟩ := hG
  dsimp only at huu hw hrel hinv hflag htop hcorD hreleased ⊢
  subst hw
  have hflagF : sF.flag = false := by rw [huu] at hflag; exact hflag
  rw [prEvent_sharedLift prims D _ sT w hflag, prEvent_sharedLift prims D _ sF w hflagF]
  have hkeys : (fun i => (sT.operators i).keys) = keys := funext hinv.1
  have hsig : ∀ e message, signersHeld D sT.log e message = signersAt stF e message := by
    intro e message
    unfold signersHeld signersAt
    rw [hcorD, hrel]
  by_cases hc : (signersAt stF forgery.signature.leafIndex forgery.message).card < C.t
  · simp only [checkHeld, forgeryWins, hsig, hc, ite_true]
    exact le_rfl
  obtain ⟨r, hr, he, -, -⟩ := exists_release D hcorD hc
  obtain ⟨hrD, hrb⟩ := hreleased r (hrel ▸ hr)
  rw [he] at hrb
  obtain ⟨bt, hheld⟩ := heldBottom_of_holder D hrD hrb
  obtain ⟨k, hk, hbt⟩ := heldBottom_eq_some D hheld
  let dealer : Tsig.Dealer C := ⟨gameParam D keys, gameSeeds D keys, fun _ => zeroSeed, top⟩
  let honest := Tsig.honestSignature prims.hash.toHash dealer forgery.signature.leafIndex
    forgery.message
  let rest : Bool → OracleComp (LocalSpec hs C) Bool := fun v =>
    heldSignature prims.hash.toHash (gameParam D keys) (gameSeeds D keys) bt
      forgery.signature.leafIndex forgery.message >>= fun h =>
      pure (decide (h ≠ some forgery.signature)) >>= fun f => pure (v && f)
  let verify := verifyWith prims.hash.toHash.lanes ⟨top.root, gameParam D keys⟩ forgery.message
    forgery.signature
  have eL : monitorRun prims D (checkHeld prims.hash.toHash D sT ⟨top.root, gameParam D keys⟩
      forgery) = monitorRun prims D verify >>= fun v => monitorRun prims D (rest v) := by
    simp only [checkHeld, hsig, hc, ite_false, hheld, hkeys]
    rw [monitorRun_bind]
  have eR : monitorRun prims D (forgeryWins prims.hash.toHash (coupleDealer prims keys D top) stF
      forgery) = monitorRun prims D verify >>= fun v => monitorRun prims D honest >>= fun q =>
        monitorRun prims D (pure (v && decide (q ≠ some forgery.signature))) := by
    simp only [forgeryWins, hc, ite_false]
    rw [monitorRun_bind]
    refine bind_congr fun v => ?_
    rw [monitorRun_bind]
    refine bind_congr fun q => ?_
    simp [monitorRun]
  have hghost := ObsW.bind_right prims D (monitorRun prims D verify)
    fun v => obsW_ghost prims D honest (onlySign_honestSignature prims dealer _ _) (rest v)
  have e := (hghost.law prims D w).prEvent_eq (fun b => b = true)
  simp only [prEvent_map] at e
  rw [eL, eR, ← e]
  simp only [StateT.run_bind]
  refine probEvent_bind_le_of_support _ _ _ _ _ fun p hp => ?_
  refine probEvent_bind_le_of_support _ _ _ _ _ fun q hq => ?_
  have hmpcp : NoMpc prims p.2.1.1 := loggedWorld_noMpc prims D _ w hinv.2.1 p hp
  have hmpcq : NoMpc prims q.2.1.1 := loggedWorld_noMpc prims D _ p.2 hmpcp q hq
  have hle : w.1.1 ≤ q.2.1.1 := (loggedWorld_cache_le prims D _ w p hp).trans
    (loggedWorld_cache_le prims D _ p.2 q hq)
  have hval : ∀ z ∈ support ((monitorRun prims D (rest p.1)).run q.2),
      z.1 = (p.1 && decide (q.1 ≠ some forgery.signature)) := by
    intro z hz
    refine loggedFree_determined prims D (rest p.1) ?_ q.2 hmpcq _ (fun hf hg ha => ?_) z hz
    · exact onlySign_bind prims (onlySign_heldSignature prims _ _ _ _ _) fun _ =>
        onlySign_bind prims (onlySign_pure prims _) fun _ => onlySign_pure prims _
    have hbot := bottomTree_held prims D hinv hflag htop hk hbt hf hg (Agrees.mono hle ha)
    rw [simulateQ_fixedLocal_bottomTree, support_pure] at hbot
    have hq1 := loggedFree_value prims D honest (onlySign_honestSignature prims dealer _ _) p.2 q hq
      hf hg ha
    rw [simulateQ_fixedLocal_honestSignature, support_pure, Set.mem_singleton_iff] at hq1
    intro a ha'
    simp only [rest, simulateQ_bind, simulateQ_fixedLocal_heldSignature, simulateQ_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at ha'
    rw [ha', hq1]
    rw [heldSignature_eq_honestSignature (tsigAt prims hf) dealer bt _ _ (hbot _ (Set.mem_singleton _))]
  simp only [monitorRun, free_pure, simulateQ_pure, StateT.run_pure]
  exact prEvent_le_of_value _ _ _ hval

end Win

/-! ## The glue of `GhostCouple` -/

section Glue

attribute [local irreducible] MonadAttach.support

variable (D : C.Coalition) {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, the top tree of the dealer is its value with the fixed signing hash. -/
theorem simulateQ_fixedLocal_topTree (h : (t : ι) → hs.Range t) (publicParam : PublicParam)
    (seeds : C.Term → Seed) :
    simulateQ (fixedLocal prims h) (Tsig.topTree prims.hash.toHash publicParam seeds) =
      pure (Tsig.topTree (tsigAt prims h) publicParam seeds).run := by
  rw [topTree_map_monad (fun {β} oa => simulateQ (fixedLocal prims h) oa)
    (fun b => simulateQ_pure _ b) (fun x f => simulateQ_bind _ x f),
    DkgCompletenessProof.mapHash_fixedLocal,
    ← topTree_map_monad Tsig.idProb Tsig.idProb_pure Tsig.idProb_bind,
    DkgCompletenessProof.tsigAt_eq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem flagUp_simulateQ {κ : Type} {spec : OracleSpec κ}
    (H : QueryImpl spec (SharedM C ProbComp (LogState hs C) σ)) (hH : ∀ t, FlagUp (H t))
    {α : Type} (oa : OracleComp spec α) : FlagUp (simulateQ H oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using flagUp_pure a
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    exact FlagUp.bind (hH t) ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- From a state with the flag, a program that keeps the flag ends with no flag with
probability 0. -/
theorem prEvent_noFlag_eq_zero {α : Type} {x : SharedM C ProbComp (LogState hs C) σ α}
    (hx : FlagUp x) (s : RealState C σ) (w : LogState hs C) (hs : s.flag = true) (P : α → Prop) :
    Pr{let z ← (x.run s).run w}[P z.1.1 ∧ z.1.2.flag = false] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp [hx s w hs z hz]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem run_bind_liftImpl {κ : Type} {spec : OracleSpec κ}
    (H : QueryImpl spec (SharedM C ProbComp (LogState hs C) σ)) {α β : Type}
    (oa : OracleComp spec α) (f : α → SharedM C ProbComp (LogState hs C) σ β) (st : TsigState C)
    (s : RealState C σ) (w : LogState hs C) :
    ((simulateQ H oa >>= f).run s).run w =
      runSig (simulateQ (liftImpl H) oa) (st, s, w) >>= fun o =>
        ((f o.1).run o.2.2.1).run o.2.2.2 := by
  rw [runSig_simulateQ_liftImpl]
  simp [StateT.run_bind, bind_map_left]

omit [Fintype E] [DecidableEq E] in
/-- `GhostCouple` from the step of one call and the step of the win test. -/
theorem ghostCouple_of_parts (Th : HashInput → HashOutput)
    (step : GhostStep prims K circuits settings runLimit Th) (win : GhostWin prims) :
    GhostCouple prims K circuits settings runLimit Th := by
  intro keeps batch compute lanes keys D A s w hinv hlog
  rcases htop : topHolder D s with _ | out
  · have e : ((ghostSigning prims K circuits settings runLimit D A (gameParam D keys)
        (gameSeeds D keys) (fun i => (keys i).getD noKeys)).run s).run w = pure ((false, s), w) := by
      unfold ghostSigning
      simp only [StateT.run_bind, StateT.run_get, pure_bind, htop, StateT.run_pure]
    rw [e]
    simp
  rw [ghostSigning_run_some prims K circuits settings runLimit keys D A s w out htop,
    dealerSigning_run_some prims K circuits settings runLimit keys D A s w out htop]
  refine probEvent_bind_le_of_support _ _ _ _ _ fun p hp => ?_
  obtain ⟨hps, hpfree⟩ := sharedLift_run_support prims D _ s w p hp
  rw [hps]
  have hrest : FlagUp (simulateQ (ghostImpl prims K circuits settings runLimit D A (gameParam D keys)
      (gameSeeds D keys) (fun i => (keys i).getD noKeys) out.top) (A.forge out) >>= fun forgery =>
        get >>= fun s => sharedLift (loggedWorld prims D)
          (checkHeld prims.hash.toHash D s out.publicKey forgery)) :=
    FlagUp.bind (flagUp_simulateQ _ (flagUp_ghostImpl prims K circuits settings runLimit D A _ _ _ _)
      _) fun _ => flagUp_get_bind fun _ => flagUp_lift _
  by_cases hflag : s.flag = true
  · exact (prEvent_noFlag_eq_zero hrest s p.2 hflag (fun b => b = true)).le.trans zero_le
  have hflag' : s.flag = false := by simpa using hflag
  obtain ⟨i, keysT, held, hi, hk, hheld, hto, hpk⟩ := topHolder_some htop
  have hout := hinv.2.2 hflag'
  have hkeys : (fun i => (s.operators i).keys) = keys := funext hinv.1
  have hroot : ∀ hf, Good prims hf → Agrees hf w.1.1 →
      (Tsig.topTree (tsigAt prims hf) (gameParam D keys) (gameSeeds D keys)).run = out.top ∧
        held.root = out.top.root := by
    intro hf hg ha
    obtain ⟨tree, leaves, h1, h2, h3⟩ := (hout.2 i hi hf hg ha).1 held hheld
    rw [hkeys] at h1
    unfold refOutput at h1
    rw [referenceTree_top, Option.some.injEq, TreeOutput.top.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    rw [hto, Option.some.injEq] at h3
    exact ⟨h3.symm, by rw [h2, ← h3]⟩
  have htopw : TopIs prims keys D out.top w.1.1 := fun hf hg ha => (hroot hf hg ha).1
  obtain ⟨hf0, hg0, ha0⟩ := exists_good_agrees prims hinv.2.1
  have hp1 : p.1.1 = out.top := by
    refine loggedFree_determined prims D _ (onlySign_topTree prims _ _) w hinv.2.1 _
      (fun hf hg ha a ha' => ?_) (p.1.1, p.2) hpfree
    rw [simulateQ_fixedLocal_topTree, support_pure, Set.mem_singleton_iff] at ha'
    rw [ha', htopw hf hg ha]
  have hpar : keysT.publicParam = gameParam D keys :=
    parameter_eq_gameParameter D keys (hkeys ▸ hout.1) i hi keysT (by rw [← hinv.1 i]; exact hk)
  have hout_eq : out = ⟨⟨p.1.1.root, gameParam D keys⟩, p.1.1⟩ := by
    obtain ⟨pk, topo⟩ := out
    dsimp only at hpk hp1 ⊢
    rw [hpk, hpar, hp1, (hroot hf0 hg0 ha0).2]
  have hle : w.1.1 ≤ p.2.1.1 := loggedWorld_cache_le prims D _ w (p.1.1, p.2) hpfree
  have hmpc : NoMpc prims p.2.1.1 := loggedWorld_noMpc prims D _ w hinv.2.1 (p.1.1, p.2) hpfree
  rw [hp1] at hout_eq ⊢
  rw [hout_eq] at hrest ⊢
  rw [run_bind_liftImpl _ _ _ (tsigStart D.1), run_bind_runSig]
  refine leArrow_simulateQ (ghostHandlers prims K circuits settings runLimit keys D A out.top)
    (dealerHandlers prims K circuits settings runLimit keys D A (coupleDealer prims keys D out.top))
    (fun u => u.2.1.flag = true) (GhostRel prims keys D out.top)
    (fun t => step keeps batch compute lanes keys D A out.top t) (fun t u hu o ho => ?_) _ _ _
    (Or.inr ⟨rfl, rfl, by rw [hlog]; rfl, by rw [hlog]; rfl, refInv_mono prims D hinv hle hmpc,
      hflag', fun hf hg ha => htopw hf hg (Agrees.mono hle ha), fun b r h => by
        simp [tsigStart] at h, rfl, fun r h => by simp [hlog] at h⟩) _ _ _ _ _ _
    fun oT oF hrel => ?_
  · obtain ⟨z, hz, rfl⟩ := runSig_support _ u o ho
    exact flagUpT_lift (flagUp_ghostImpl prims K circuits settings runLimit D A _ _ _ _ t) u.1 u.2.1
      u.2.2 hu z hz
  · rcases hrel with hL | ⟨hans, hG⟩
    · exact (prEvent_noFlag_eq_zero (flagUp_get_bind fun _ => flagUp_lift _) _ _ hL
        (fun b => b = true)).le.trans zero_le
    · obtain ⟨oT1, uT⟩ := oT
      obtain ⟨oF1, uF⟩ := oF
      dsimp only at hans hG ⊢
      subst hans
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      exact win keys D A.net.State out.top uT uF oT1 hG

/-- `GhostCouple` from the step of one call. -/
theorem ghostCouple (Th : HashInput → HashOutput) : GhostCouple prims K circuits settings runLimit Th :=
  ghostCouple_of_parts prims K circuits settings runLimit Th (ghostStep prims K circuits settings
    runLimit Th) (ghostWin prims)

end Glue

/-- `SharedRefDealer` from a wrong output of one run. -/
theorem sharedRefDealer_of_wrong (Th : HashInput → HashOutput)
    (wrong : PassWrongCheck prims K circuits settings Th) :
    SharedRefDealer prims K circuits settings runLimit Th :=
  sharedRefDealer_of_couple prims K circuits settings runLimit Th
    (passCleanOutput_of prims K circuits settings Th wrong)
    (ghostCouple prims K circuits settings runLimit Th)

end ThresholdLeanXmssSecurity.DkgSecurityProof
