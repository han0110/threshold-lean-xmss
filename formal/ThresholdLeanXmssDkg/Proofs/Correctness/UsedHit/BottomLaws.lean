module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCut
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomCosts
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.BottomEnds

/-!
# The laws of the reduction of a bottom slot

The reduction of bottom slot `j` with the real challenger and the distinguisher after `post`
accepts with the probability of `UsedHit` in `bottomCutGameWith post`, the hybrid cut at the slot.
The two laws follow from the game side of each.
`walkCore` is `forgeWalk` with the pause as data, and it reduces the game side to the law of the
game after each pause.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

open SetupBudgets DigestBudgets FirstCounts


variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## No programming call -/

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_signingImpl (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain) :
    NoProg (signingImpl prims K circuits settings runLimit j D A t) := by
  rcases t with t | request | q
  · exact NoProg.lift (Collision.noProgram_adversary _)
  · exact noProg_fixedOracles prims K circuits settings runLimit j D A.net request
  · rcases q with _ | state
    · simp only [signingImpl, fixedForgeImpl]
      exact fun _ => noCall_pure _ _
    · exact NoProg.modify _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_pauseAt (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) :
    NoCall WorldProgramQuery (pauseAt prims K circuits settings runLimit j D A p) := by
  unfold pauseAt
  split_ifs
  all_goals try exact noCall_pure _ _
  · refine noCall_bind _ (Collision.noProgram_free _) fun fresh => ?_
    refine noCall_bind _ (Collision.noProgram_executePhase D A.net _ _ _) fun r => ?_
    obtain ⟨adversary, heads⟩ := r
    dsimp only
    split_ifs <;> exact noCall_pure _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_forgeWalk (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    NoProg (forgeWalk prims K circuits settings runLimit j D A out oa) := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    change NoProg (forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.pure forgery))
    simp only [forgeWalk]
    exact NoProg.get.bind fun s => (NoProg.lift (Collision.noProgram_free _)).bind fun _ =>
      NoProg.pure _
  | query_bind t next ih =>
    change NoProg (forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.liftBind t next))
    have hstep : NoProg (signingImpl prims K circuits settings runLimit j D A t >>= fun a =>
        forgeWalk prims K circuits settings runLimit j D A out (next a)) :=
      (noProg_signingImpl prims K circuits settings runLimit j D A t).bind ih
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      simp only [forgeWalk]
      refine NoProg.get.bind fun s => ?_
      split_ifs
      · exact NoProg.lift (noProg_pauseAt prims K circuits settings runLimit j D A _)
      · exact hstep
    · rcases t with u | (q | q)
      · simpa only [forgeWalk] using hstep
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · simpa only [forgeWalk] using hstep
        · exact absurd ⟨b, rfl⟩ ht
        · simpa only [forgeWalk] using hstep
        · simpa only [forgeWalk] using hstep
      · simpa only [forgeWalk] using hstep

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_bottomPrefix (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    NoCall WorldProgramQuery (bottomPrefix prims K circuits settings runLimit j D A) := by
  unfold bottomPrefix
  refine noCall_bind _ (Collision.noProgram_adversary _) fun st0 => ?_
  refine noCall_bind _ (Collision.noProgram_executePhase D A.net _ _ _) fun p => ?_
  obtain ⟨state, keys⟩ := p
  dsimp only
  refine noCall_bind _ (Collision.noProgram_voteRound D A.net _ _) fun v => ?_
  obtain ⟨state', ok⟩ := v
  dsimp only
  refine noCall_bind _ ?_ fun q => noCall_pure _ _
  refine ((noProg_fixedTreeRuns prims K circuits settings runLimit j D A.net _ _).bind fun _ =>
      NoProg.get.bind fun s => ?_) _
  split
  · exact NoProg.pure _
  · exact noProg_forgeWalk prims K circuits settings runLimit j D A _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_resumeAfter (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) (s : RealState C A.net.State) :
    NoCall WorldProgramQuery (resumeAfter prims K circuits settings runLimit j D A p s) := by
  unfold resumeAfter
  refine noCall_bind _ ?_ fun r => ?_
  · refine (NoProg.get.bind fun s' => ?_) s
    split
    · exact (NoProg.lift (Collision.noProgram_free _)).bind fun _ => NoProg.pure _
    · exact NoProg.pure _
  · obtain ⟨answer, s'⟩ := r
    refine noCall_bind _ (noProg_simulateQ _ (noProg_signingImpl prims K circuits settings runLimit
      (j + 1) D A) _ _) fun q => ?_
    obtain ⟨forgery, s''⟩ := q
    exact noCall_bind _ (Collision.noProgram_free _) fun _ => noCall_pure _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_finishResume (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State)
    (X : OracleComp (WorldSpec (RoSpec hs C)) (A.net.State × (C.Party → Option TreeOutput)))
    (hX : NoCall WorldProgramQuery X) :
    NoCall WorldProgramQuery (X >>= fun r => finishRun prims D A.net p r >>= fun s =>
      resumeAfter prims K circuits settings runLimit j D A p s) := by
  refine noCall_bind _ hX fun r => ?_
  unfold finishRun
  rw [bind_assoc]
  refine noCall_bind _ (noProgram_wrongOutput prims D _ _ _) fun _ => ?_
  rw [bind_assoc]
  exact noCall_bind _ (Collision.noProgram_voteRound D A.net _ _) fun _ => by
    rw [pure_bind]
    exact noProg_resumeAfter prims K circuits settings runLimit j D A p _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_bottomRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (place : BottomPlace hs C A.net.State) (out : C.Party → Option (Tsig.Keys C)) :
    NoCall WorldProgramQuery (bottomRest prims K circuits settings runLimit j D A place out) := by
  cases place with
  | finished => exact noCall_pure _ _
  | dead p =>
    simp only [bottomRest]
    exact noCall_bind _ (noProg_fixedTreeRun prims K circuits settings runLimit
        (j + 1) D A.net _ _) fun r =>
      noProg_resumeAfter prims K circuits settings runLimit j D A p _
  | live p adversary heads =>
    simp only [bottomRest]
    split_ifs
    · exact noProg_finishResume prims K circuits settings runLimit j D A p _
        (Collision.noProgram_executePhase D A.net _ _ _)
    · exact noProg_finishResume prims K circuits settings runLimit j D A p _
        (Collision.noProgram_executePhase D A.net _ _ _)
  | skip p adversary heads =>
    simp only [bottomRest]
    exact noProg_finishResume prims K circuits settings runLimit j D A p _
        (Collision.noProgram_executePhase D A.net _ _ _)

/-! ## The guard holds at each reachable place -/

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRuns_bounded (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C net.State), RunsBounded runLimit s →
      ∀ r ∈ support ((fixedTreeRuns prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net tree count).run s),
        RunsBounded runLimit r.2
  | 0, s, hs, r, hr => by
    simp only [fixedTreeRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact hs
  | count + 1, s, hs, r, hr => by
    simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split_ifs at hr with hm
    · rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨p, hp, hr⟩ := hr
      exact fixedTreeRuns_bounded j D net tree count p.2 (fixedTreeRun_bounded prims K circuits
        settings runLimit j D net tree s hs (FirstCounts.mayRun_lt runLimit hm) p hp) r hr
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact hs

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signingImpl_bounded (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (s : RealState C A.net.State) (hs : RunsBounded runLimit s) :
    ∀ r ∈ support ((signingImpl prims K circuits settings runLimit j D A t).run s),
      RunsBounded runLimit r.2 := by
  intro r hr
  by_cases ht : ∃ b, t = .inr (.inl (.tree b))
  · obtain ⟨b, rfl⟩ := ht
    have hr' := hr
    change (show Option (Tsig.BottomTree × Digest) × RealState C A.net.State from r) ∈
      support ((fixedTreeRequest prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D A.net b).run s) at hr'
    unfold fixedTreeRequest at hr'
    rw [StateT.run_bind, mem_support_bind_iff] at hr'
    obtain ⟨x, hx, hq⟩ := hr'
    rw [(requestRest_adds prims D b x.2).2 _ hq]
    exact fixedTreeRuns_bounded prims K circuits settings runLimit j D A.net _ 1 s hs x hx
  · intro t'
    rw [(signingImpl_quiet prims K circuits settings runLimit j D A t
        (fun b h => ht ⟨b, h⟩) s).2 r hr]
    exact hs t'

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pauseAt_guard (forge j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) (hp : PauseInRange prims runLimit forge j p) :
    ∀ place ∈ support (pauseAt prims K circuits settings runLimit j D A p),
      PlaceGuard prims runLimit forge j D place := by
  intro place hplace
  unfold pauseAt at hplace
  split at hplace
  · obtain rfl := OracleComp.eq_of_mem_support_pure _ hplace
    exact ⟨hp, by assumption⟩
  · split at hplace
    · obtain rfl := OracleComp.eq_of_mem_support_pure _ hplace
      exact hp
    · obtain ⟨fresh, _, hplace⟩ := OracleComp.mem_support_bind_peel _ _ hplace
      obtain ⟨⟨adversary, heads⟩, _, hplace⟩ := OracleComp.mem_support_bind_peel _ _ hplace
      dsimp only at hplace
      split at hplace <;> obtain rfl := OracleComp.eq_of_mem_support_pure _ hplace <;> exact hp

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem forgeWalk_guard (forge j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    ∀ n, n ≤ forge → IsQueryBoundP oa (LiftedForgeIn prims .prssSetup) n →
      ∀ (s : RealState C A.net.State), RunsBounded runLimit s →
      ∀ r ∈ support ((forgeWalk prims K circuits settings runLimit j D A out oa).run s),
        PlaceGuard prims runLimit forge j D r.1 := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    intro n _ _ s _ r hr
    change r ∈ support ((forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.pure forgery)).run s) at hr
    simp only [forgeWalk, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      StateT.run_pure, bind_assoc, mem_support_bind_iff, support_pure] at hr
    obtain ⟨_, _, rfl⟩ := hr
    trivial
  | query_bind t next ih =>
    intro n hn hb s hs r hr
    rw [isQueryBoundP_query_bind_iff] at hb
    obtain ⟨_, hnext⟩ := hb
    change r ∈ support ((forgeWalk prims K circuits settings runLimit j D A out
      (PFunctor.FreeM.liftBind t next)).run s) at hr
    have hstep : ∀ r ∈ support ((signingImpl prims K circuits settings runLimit j D A t >>=
        fun a => forgeWalk prims K circuits settings runLimit j D A out (next a)).run s),
        PlaceGuard prims runLimit forge j D r.1 := by
      intro r hr
      rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨q, hq, hr⟩ := hr
      exact ih q.1 _ (by split_ifs <;> omega) (hnext q.1) q.2
        (signingImpl_bounded prims K circuits settings runLimit j D A t s hs q hq) r hr
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      have hQ : ¬ LiftedForgeIn prims .prssSetup (σ := A.net.State)
          (.inr (.inl (.tree b))) := fun h => h
      simp only [hQ, ↓reduceIte] at hnext
      simp only [forgeWalk, StateT.run_bind, StateT.run_get, pure_bind] at hr
      split_ifs at hr with hc
      · simp only [StateT.run_lift, mem_support_bind_iff, support_pure] at hr
        obtain ⟨place, hplace, rfl⟩ := hr
        refine pauseAt_guard prims K circuits settings runLimit forge j D A _ ?_ place hplace
        exact ⟨hc.2, hs, FirstCounts.mayRun_lt runLimit hc.1, fun a => (hnext a).mono hn⟩
      · exact hstep r hr
    · rcases t with u | (q | q)
      · exact hstep r (by simpa only [forgeWalk] using hr)
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact hstep r (by simpa only [forgeWalk] using hr)
        · exact absurd ⟨b, rfl⟩ ht
        · exact hstep r (by simpa only [forgeWalk] using hr)
        · exact hstep r (by simpa only [forgeWalk] using hr)
      · exact hstep r (by simpa only [forgeWalk] using hr)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each place that the prefix reaches passes the guard. -/
theorem bottomPrefix_guard (forge j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge) :
    ∀ place ∈ support (bottomPrefix prims K circuits settings runLimit j D A),
      PlaceGuard prims runLimit forge j D place := by
  intro place hplace
  unfold bottomPrefix at hplace
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hplace
  obtain ⟨_, _, ⟨state, keys⟩, _, v, _, q, hq, rfl⟩ := hplace
  rw [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨x, hx, hq⟩ := hq
  have hb := fixedTreeRuns_bounded prims K circuits settings runLimit j D A.net .top runLimit _
    (fun _ => Nat.zero_le _) x hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq
  split at hq
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    rw [hq]
    trivial
  · exact forgeWalk_guard prims K circuits settings runLimit forge j D A _ _ forge le_rfl
      (hforge _) _ hb q hq

/-! ## The reduction side of the laws -/

/-- Hybrid `j` cut at bottom slot `j`, with the outputs of the setup of a live slot through `post`.
It runs the prefix, at a live place the setup of the slot as its own phase, and the game after
the slot. -/
def bottomCutGameWith (post : (C.Party → Option (Tsig.Keys C)) → ProbComp (C.Party → Option
    (Tsig.Keys C))) (j : ℕ)
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) : OracleComp (WorldSpec
        (RoSpec hs C)) Unit := do
  match ← bottomPrefix prims K circuits settings runLimit j D A with
  | .live p adversary heads => do
    let r ← executePhase worldRoles D A.net setupRounds adversary
      fun i => (setupKeys prims .prss i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
    let outputs ← free (liftComp (post r.2) (LocalSpec hs C))
    bottomRest prims K circuits settings runLimit j D A (.live p r.1 heads) outputs
  | place => bottomRest prims K circuits settings runLimit j D A place fun _ => none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem noProg_bottomCutGameWith (post : (C.Party → Option (Tsig.Keys C)) → ProbComp
    (C.Party → Option (Tsig.Keys C)))
    (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    NoCall WorldProgramQuery (bottomCutGameWith prims K circuits settings runLimit post j D A) := by
  unfold bottomCutGameWith
  refine noCall_bind _ (noProg_bottomPrefix prims K circuits settings runLimit j D A) fun place =>
      ?_
  cases place with
  | live p adversary heads =>
    exact noCall_bind _ (Collision.noProgram_executePhase D A.net _ _ _) fun r =>
      noCall_bind _ (Collision.noProgram_free _) fun outputs => noProg_bottomRest prims K circuits
          settings runLimit j D A _ _
  | finished => exact noProg_bottomRest prims K circuits settings runLimit j D A _ _
  | dead p => exact noProg_bottomRest prims K circuits settings runLimit j D A _ _
  | skip p adversary heads => exact noProg_bottomRest prims K circuits settings runLimit j D A _ _

theorem bind_map_congr_support {α β γ : Type} {m₁ : ProbComp α} {m₂ : ProbComp β} {φ : β → α}
    {f : α → ProbComp γ} {g : β → ProbComp γ} (h : m₁ = φ <$> m₂) (hfg : ∀ b ∈ support m₂, f
        (φ b) =ᵈ g b) :
    m₁ >>= f =ᵈ m₂ >>= g := by
  subst h
  rw [bind_map_left]
  exact EvalDistEq.bind_congr_of_support (spec := unifSpec) m₂ hfg

omit [Fintype E] [DecidableEq E] in
/-- An idle place of the reduction.
The phase of the challenger leaves the state of the reduction, and the distinguisher ignores the
outputs. -/
theorem bottomView_idle (post : (C.Party → Option (Tsig.Keys C)) → ProbComp (C.Party → Option
    (Tsig.Keys C)))
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (forge j : ℕ)
        (place : BottomPlace hs C A.net.State)
    (hplace : ∀ p a h, place ≠ .live p a h) (hg : PlaceGuard prims runLimit forge j D place)
        (priv : KeyJointState hs C)
    (h0 : hs.QueryCache) :
    ((simulateQ (prims.worldAnswer) (executePhase worldRoles D
        (bottomReduction prims K circuits settings runLimit j D A)
        setupRounds (priv, place) fun i => (setupKeys prims .prss i : PartyM
            (RoSpec hs C) C E RealSpec (Tsig.Keys C)))).run h0
        >>= fun a => (fun x => x.1) <$> (simulateQ (prims.localAnswer)
          (postZ post (bottomDistinguisher prims K circuits settings runLimit forge j D A)
              a.1)).run a.2) =ᵈ
      (fun p => decide (UsedHit prims D p.1.2)) <$> (simulateQ (prims.localAnswer)
        ((simulateQ (slotHandler prims D) (bottomRest prims K circuits settings runLimit j D A
            place fun
            _ => none)).run
          priv)).run h0 := by
  let R := bottomReduction prims K circuits settings runLimit j D A
  let st : R.State := (priv, place)
  let phase := executePhase worldRoles D R setupRounds st
    fun i => (setupKeys prims .prss i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  let Z0 : OracleComp (LocalSpec hs C) Bool := (fun x => decide (UsedHit prims D x.2)) <$>
    (simulateQ (slotHandler prims D) (bottomRest prims K circuits settings runLimit j D A place fun
        _ =>
        none)).run priv
  have hround : ∀ sent, R.round st sent = pure (st, fun _ _ => none) := by
    intro sent
    cases place with
    | live p a h => exact absurd rfl (hplace p a h)
    | _ => rfl
  have hidle := executePhase_idle D R st hround setupRounds fun i =>
      (setupKeys prims .prss i : PartyM
      (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  have hrest : ∀ out : C.Party → Option (Tsig.Keys C),
      bottomRest prims K circuits settings runLimit j D A place out =
        bottomRest prims K circuits settings runLimit j D A place fun _ => none := by
    intro out
    cases place with
    | live p a h => exact absurd rfl (hplace p a h)
    | _ => rfl
  have hdrop : ((simulateQ (prims.worldAnswer) phase).run h0 >>= fun a =>
      (fun x => x.1) <$> (simulateQ (prims.localAnswer)
        (postZ post (bottomDistinguisher prims K circuits settings runLimit forge j D A) a.1)).run
            a.2) =ᵈ
      (simulateQ (prims.worldAnswer) (phase >>= fun _ => worldRoles.adversary Z0)).run' h0 := by
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    refine EvalDistEq.bind_congr_of_support (spec := unifSpec) ((simulateQ
        (prims.worldAnswer) phase).run h0)
      fun a ha => ?_
    have ha' : a.1 ∈ support phase := support_simulateQ_run'_subset (prims.worldAnswer) _ h0 (by
      rw [StateT.run'_eq, support_map]
      exact ⟨a, ha, rfl⟩)
    have hst : a.1.1 = st := hidle a.1 ha'
    obtain ⟨⟨st', out⟩, h1⟩ := a
    dsimp only at hst
    subst hst
    rw [ThresholdLeanXmssSecurity.simulateQ_world_adversary']
    simp only [postZ, simulateQ_bind, simulateQ_local_sample_seedGensecurity, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, map_bind]
    have hZ : ∀ outputs, bottomDistinguisher prims K circuits settings runLimit forge j D A
        ((priv, place), outputs) =
        Z0 := by
      intro outputs
      unfold bottomDistinguisher
      rw [ite_eq_left hg, hrest]
    simp only [st, hZ]
    exact EvalDistEq.bind_const (post out) ((fun x => x.1) <$> (simulateQ
        (prims.localAnswer) Z0).run h1)
  refine hdrop.trans ?_
  refine (discardAnswer prims phase (worldRoles.adversary Z0) h0
    (Collision.noProgram_executePhase D _ setupRounds st _) (Collision.noProgram_adversary
        Z0)).trans ?_
  rw [ThresholdLeanXmssSecurity.simulateQ_world_adversary', StateT.run'_eq]
  simp only [Z0, simulateQ_map, StateT.run_map, Functor.map_map]
  exact EvalDistEq.rfl

omit [Fintype E] [DecidableEq E] in
/-- The reduction of bottom slot `j` with the real challenger and the distinguisher after `post`
accepts with the probability of `UsedHit` in the cut of hybrid `j` with `post`. -/
theorem bottomReductionViewWith (post : (C.Party → Option (Tsig.Keys C)) → ProbComp
    (C.Party → Option (Tsig.Keys C)))
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (forge j : ℕ)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge) :
    prims.accepts (distinguish (setupExec prims D (bottomReduction prims K circuits settings runLimit
        j D A))
        (postZ post (bottomDistinguisher prims K circuits settings runLimit forge j D A))) =
      usedHitProb prims D ((fun _ => true) <$> bottomCutGameWith prims K circuits settings runLimit
          post
          j D A) := by
  have hpart := partition_run prims D ((fun _ => true) <$> bottomCutGameWith prims K circuits
      settings
      runLimit post j D A)
    (allQueries_of_noCall (noCall_map _ _ (noProg_bottomCutGameWith prims K circuits settings
        runLimit
        post j D A)))
    ∅ keyJointInitial
  rw [mergeSetup_empty] at hpart
  unfold usedHitProb
  rw [hpart, accepts_eq_probOutput]
  have key : (simulateQ (prims.worldAnswer) (distinguish (setupExec prims D
      (bottomReduction prims K circuits settings runLimit j D A))
      (postZ post (bottomDistinguisher prims K circuits settings runLimit forge j D A)))).run' ∅ =ᵈ
      (fun z => decide (UsedHit prims D z.1.2)) <$> (simulateQ (prims.localAnswer)
        ((simulateQ (slotHandler prims D) ((fun _ => true) <$>
          bottomCutGameWith prims K circuits settings runLimit post j D A)).run
              keyJointInitial)).run
              ∅ := by
    have hstart : ∀ (h : hs.QueryCache),
        (simulateQ (prims.localAnswer) ((bottomReduction prims K circuits settings runLimit j D
            A).start)).run h =
          (fun p => (((p.1.2, p.1.1) : (bottomReduction prims K circuits settings runLimit j D
              A).State), p.2)) <$>
            (simulateQ (prims.localAnswer) ((simulateQ (slotHandler prims D)
              (bottomPrefix prims K circuits settings runLimit j D A)).run keyJointInitial)).run
                  h := by
      intro h
      change (simulateQ (prims.localAnswer) ((fun r => (r.2, r.1)) <$> (simulateQ
          (slotHandler prims D)
        (bottomPrefix prims K circuits settings runLimit j D A)).run keyJointInitial)).run h = _
      rw [simulateQ_map, StateT.run_map]
    simp only [distinguish, setupExec, realExecution, bind_assoc, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, ThresholdLeanXmssSecurity.simulateQ_world_adversary', bottomCutGameWith, simulateQ_map,
          StateT.run_map]
    refine bind_map_congr_support (hstart ∅) fun z hz => ?_
    obtain ⟨⟨place, priv⟩, h0⟩ := z
    have hg := bottomPrefix_guard prims K circuits settings runLimit forge j D A hforge place
      (mem_support_twoLevel prims D _ keyJointInitial ∅ ((place, priv), h0) hz)
    simp only [Functor.map_map]
    cases place with
    | live p adversary heads =>
      have hc := executePhase_coupling prims D A.net (bottomReduction prims K circuits settings
          runLimit j D A)
        (fun priv st => (priv, BottomPlace.live p st heads))
            (fun _ _ _ => rfl) setupRounds adversary
        (fun i => (setupKeys prims .prss i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
            (fun i => setupKeys_setup prims i) priv h0
      simp only
      rw [← hc, bind_map_left]
      simp only [simulateQ_bind, StateT.run_bind, map_bind]
      refine EvalDistEq.bind_congr EvalDistEq.rfl fun w => ?_
      rw [honest_run prims D _ (free_setup prims (liftComp_setup prims _)) _ _, simulateQ_world_sample]
      have hg' : PlaceGuard prims runLimit forge j D (BottomPlace.live p w.1.1.1 heads) := hg
      simp only [postZ, bottomDistinguisher, hg', ite_true, simulateQ_bind,
          simulateQ_local_sample_seedGensecurity,
        StateT.run_bind, StateT.run_lift, simulateQ_map, StateT.run_map, Functor.map_map,
            bind_assoc, pure_bind,
        map_bind, bind_map_left]
      exact EvalDistEq.rfl
    | finished =>
      exact bottomView_idle prims K circuits settings runLimit post D A forge j .finished
        (fun _ _ _ h => by simp at h) hg priv h0
    | dead p =>
      exact bottomView_idle prims K circuits settings runLimit post D A forge j (.dead p)
        (fun _ _ _ h => by simp at h) hg priv h0
    | skip p adversary heads =>
      exact bottomView_idle prims K circuits settings runLimit post D A forge j
          (.skip p adversary heads)
        (fun _ _ _ h => by simp at h) hg priv h0
  rw [key.prEvent_eq, prEvent_map, prEvent_map]
  simp only [decide_eq_true_eq, usedHit_mergeSetup]

/-- The game side of the real law of bottom slot `j`. -/
def BottomGameCut : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (forge : ℕ),
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
    fixedProb prims K circuits settings runLimit D A j =
      usedHitProb prims D ((fun _ => true) <$> bottomCutGameWith prims K circuits settings runLimit
        pure j D A.liftStreams)

/-- The game side of the fresh law of bottom slot `j`. -/
def BottomGameCutFresh : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (forge : ℕ),
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims .prssSetup) forge) →
    ∀ j, runLimit ≤ j → j < gameSetups runLimit →
    fixedProb prims K circuits settings runLimit D A (j + 1) =
      usedHitProb prims D ((fun _ => true) <$> bottomCutGameWith prims K circuits settings runLimit
        (freshPost D) j D A.liftStreams)

omit [Fintype E] [DecidableEq E] in
/-- `BottomLawReal` from its game side. -/
theorem bottomLawReal_of_cut (cut : BottomGameCut prims K circuits settings runLimit) :
    BottomLawReal prims K circuits settings runLimit := by
  intro D A forge hforge j hlo hhi
  rw [cut D A forge hforge j hlo hhi, ← bottomReductionViewWith prims K circuits settings runLimit
    pure D A.liftStreams forge j fun out =>
      isQueryBoundP_forge_liftStreams prims .prssSetup A out forge (hforge out), postZ_pure]

omit [Fintype E] [DecidableEq E] in
/-- `BottomLawFresh` from its game side. -/
theorem bottomLawFresh_of_cut (cut : BottomGameCutFresh prims K circuits settings runLimit) :
    BottomLawFresh prims K circuits settings runLimit := by
  intro D A forge hforge j hlo hhi
  rw [cut D A forge hforge j hlo hhi, seedGenHiddenZ_eq,
    bottomReductionViewWith prims K circuits settings runLimit (freshPost D) D A.liftStreams forge j
      fun out => isQueryBoundP_forge_liftStreams prims .prssSetup A out forge (hforge out)]

/-! ## The walk of `forge` with the pause as data -/

/-- `forgeWalk` without the end, with the oracles of hybrid `h`.
It gives the forgery at the end of `forge`, or the pause at the request of the run of slot `j`. -/
def walkCore (h j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput) :
    OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        Tsig.Forgery →
      WorldM hs C A.net.State (Tsig.Forgery ⊕ BottomPause hs C A.net.State)
  | .pure forgery => pure (.inl forgery)
  | .liftBind (Sum.inr (Sum.inl (.tree b))) next => do
      let s ← get
      if mayRun runLimit D s (.bottom b) ∧
          fixedSlot runLimit s.runs (.bottom b) + slotParity runLimit j = j then
        pure (.inr ⟨s, out, b, next⟩)
      else do
        let answer ← signingImpl prims K circuits settings runLimit h D A
          (Sum.inr (Sum.inl (.tree b)))
        walkCore h j D A out (next answer)
  | .liftBind t next => do
      let answer ← signingImpl prims K circuits settings runLimit h D A t
      walkCore h j D A out (next answer)

/-- The win test of `forge` on the public output `out`. -/
def winTest {σ : Type} (D : C.Coalition) (out : Tsig.PublicOutput) (forgery : Tsig.Forgery) :
    WorldM hs C σ Bool := do
  let s ← get
  StateT.lift (worldRoles.honest (checkHeld prims.hash.toHash D s out.publicKey forgery))

/-- The end of `forgeWalk` after `walkCore`. -/
def walkEnd (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput) :
    Tsig.Forgery ⊕ BottomPause hs C A.net.State →
      WorldM hs C A.net.State (BottomPlace hs C A.net.State)
  | .inl forgery => do
      let _ ← winTest prims D out forgery
      pure .finished
  | .inr p => StateT.lift (pauseAt prims K circuits settings runLimit j D A p)

/-- The rest of hybrid `j` after `walkCore`. -/
def walkRest (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput) :
    Tsig.Forgery ⊕ BottomPause hs C A.net.State → WorldM hs C A.net.State Bool
  | .inl forgery => winTest prims D out forgery
  | .inr p => do
      let answer ← signingImpl prims K circuits settings runLimit j D A
        (Sum.inr (Sum.inl (.tree p.b)))
      let forgery ← simulateQ (signingImpl prims K circuits settings runLimit j D A) (p.next answer)
      winTest prims D out forgery

theorem get_bind_const {σ α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (x : StateT σ m α) : (get : StateT σ m σ) >>= (fun _ => x) = x := by
  ext s
  simp

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `forgeWalk` is `walkCore` and then its end. -/
theorem forgeWalk_eq (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    forgeWalk prims K circuits settings runLimit j D A out oa =
      walkCore prims K circuits settings runLimit j j D A out oa >>=
        walkEnd prims K circuits settings runLimit j D A out := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    change forgeWalk prims K circuits settings runLimit j D A out
        (PFunctor.FreeM.pure forgery) =
      walkCore prims K circuits settings runLimit j j D A out
          (PFunctor.FreeM.pure forgery) >>= _
    simp only [forgeWalk, walkCore, pure_bind, walkEnd, winTest, bind_assoc]
  | query_bind t next ih =>
    change forgeWalk prims K circuits settings runLimit j D A out
        (PFunctor.FreeM.liftBind t next) =
      walkCore prims K circuits settings runLimit j j D A out
          (PFunctor.FreeM.liftBind t next) >>= _
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      simp only [forgeWalk, walkCore, bind_assoc]
      refine bind_congr fun s => ?_
      split_ifs
      · simp only [pure_bind, walkEnd]
      · simp only [bind_assoc, ih]
    · rcases t with u | (q | q)
      · simp only [forgeWalk, walkCore, bind_assoc, ih]
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · simp only [forgeWalk, walkCore, bind_assoc, ih]
        · exact absurd ⟨b, rfl⟩ ht
        · simp only [forgeWalk, walkCore, bind_assoc, ih]
        · simp only [forgeWalk, walkCore, bind_assoc, ih]
      · simp only [forgeWalk, walkCore, bind_assoc, ih]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing phase of hybrid `j` is `walkCore` and then the rest of hybrid `j`. -/
theorem simulateQ_signing_eq (h j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    simulateQ (signingImpl prims K circuits settings runLimit h D A) oa >>= winTest prims D out =
      walkCore prims K circuits settings runLimit h j D A out oa >>=
        walkRest prims K circuits settings runLimit h D A out := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    change simulateQ (signingImpl prims K circuits settings runLimit h D A) (pure forgery) >>= _ =
      walkCore prims K circuits settings runLimit h j D A out
          (PFunctor.FreeM.pure forgery) >>= _
    simp only [simulateQ_pure, pure_bind, walkCore, walkRest]
  | query_bind t next ih =>
    rw [simulateQ_query_bind, bind_assoc]
    change _ = walkCore prims K circuits settings runLimit h j D A out
        (PFunctor.FreeM.liftBind t next) >>= _
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      simp only [walkCore, bind_assoc]
      have e : ∀ s : RealState C A.net.State,
          ((if mayRun runLimit D s (.bottom b) ∧ fixedSlot runLimit s.runs
              (.bottom b) + slotParity runLimit j = j then
            (pure (Sum.inr ⟨s, out, b, next⟩) : WorldM hs C A.net.State
              (Tsig.Forgery ⊕ BottomPause hs C A.net.State))
          else signingImpl prims K circuits settings runLimit h D A (Sum.inr (Sum.inl
              (.tree b))) >>= fun answer =>
            walkCore prims K circuits settings runLimit h j D A out (next answer)) >>=
            walkRest prims K circuits settings runLimit h D A out) =
          (signingImpl prims K circuits settings runLimit h D A (Sum.inr (Sum.inl
              (.tree b))) >>= fun answer =>
            simulateQ (signingImpl prims K circuits settings runLimit h D A)
                (next answer) >>= winTest prims D out) := by
        intro s
        split_ifs
        · simp only [pure_bind, walkRest]
        · simp only [bind_assoc, ih]
      simp only [e]
      exact (get_bind_const _).symm
    · have hstep : (signingImpl prims K circuits settings runLimit h D A t >>= fun answer =>
          simulateQ (signingImpl prims K circuits settings runLimit h D A)
              (next answer) >>= winTest prims D out) =
          (signingImpl prims K circuits settings runLimit h D A t >>= fun answer =>
            walkCore prims K circuits settings runLimit h j D A out (next answer)) >>=
            walkRest prims K circuits settings runLimit h D A out := by
        simp only [bind_assoc, ih]
      rcases t with u | (q | q)
      · (simp only [walkCore]; exact hstep)
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · (simp only [walkCore]; exact hstep)
        · exact absurd ⟨b, rfl⟩ ht
        · (simp only [walkCore]; exact hstep)
        · (simp only [walkCore]; exact hstep)
      · (simp only [walkCore]; exact hstep)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The facts at a pause that `walkCore` reaches. -/
theorem walkCore_support (h j forge : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    ∀ n, n ≤ forge → IsQueryBoundP oa (LiftedForgeIn prims .prssSetup) n →
      ∀ (s : RealState C A.net.State), RunsBounded runLimit s →
      ∀ r ∈ support ((walkCore prims K circuits settings runLimit h j D A out oa).run s), ∀ p,
        r.1 = .inr p → PauseInRange prims runLimit forge j p ∧
          mayRun runLimit D p.state (.bottom p.b) ∧ p.state = r.2 ∧ p.out = out := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    intro n _ _ s _ r hr p hp
    change r ∈ support ((walkCore prims K circuits settings runLimit h j D A out
      (PFunctor.FreeM.pure forgery)).run s) at hr
    simp only [walkCore, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp at hp
  | query_bind t next ih =>
    intro n hn hb s hs r hr p hp
    rw [isQueryBoundP_query_bind_iff] at hb
    obtain ⟨_, hnext⟩ := hb
    change r ∈ support ((walkCore prims K circuits settings runLimit h j D A out
      (PFunctor.FreeM.liftBind t next)).run s) at hr
    have hstep : ∀ r ∈ support ((signingImpl prims K circuits settings runLimit h D A t >>=
        fun a => walkCore prims K circuits settings runLimit h j D A out (next a)).run s),
        r.1 = .inr p → PauseInRange prims runLimit forge j p ∧
          mayRun runLimit D p.state (.bottom p.b) ∧ p.state = r.2 ∧ p.out = out := by
      intro r hr hp
      rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨q, hq, hr⟩ := hr
      exact ih q.1 _ (by split_ifs <;> omega) (hnext q.1) q.2
        (signingImpl_bounded prims K circuits settings runLimit h D A t s hs q hq) r hr p hp
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      have hQ : ¬ LiftedForgeIn prims .prssSetup (σ := A.net.State)
          (.inr (.inl (.tree b))) := fun h => h
      simp only [hQ, ↓reduceIte] at hnext
      simp only [walkCore, StateT.run_bind, StateT.run_get, pure_bind] at hr
      split_ifs at hr with hc
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp only [Sum.inr.injEq] at hp
        subst hp
        exact ⟨⟨hc.2, hs, FirstCounts.mayRun_lt runLimit hc.1, fun a => (hnext a).mono hn⟩,
          hc.1, rfl, rfl⟩
      · exact hstep r hr hp
    · rcases t with u | (q | q)
      · exact hstep r (by simpa only [walkCore] using hr) hp
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact hstep r (by simpa only [walkCore] using hr) hp
        · exact absurd ⟨b, rfl⟩ ht
        · exact hstep r (by simpa only [walkCore] using hr) hp
        · exact hstep r (by simpa only [walkCore] using hr) hp
      · exact hstep r (by simpa only [walkCore] using hr) hp

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Before the run of slot `j` the runs have slots below `j`, so hybrids `j` and `h ≥ j` agree on a
request. -/
theorem fixedTreeRequest_congr_below (h j : ℕ) (hjh : j ≤ h) (hlo : runLimit ≤ j) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT))
        (s : RealState C net.State)
    (hk : mayRun runLimit D s (.bottom b) → bottomRuns s.runs < (j - runLimit) / 2) :
    (fixedTreeRequest prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D net b).run s =
      (fixedTreeRequest prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net b).run s := by
  unfold fixedTreeRequest
  rw [StateT.run_bind, StateT.run_bind]
  congr 1
  simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hm
  · have hlt := hk hm
    rw [StateT.run_bind, StateT.run_bind, fixedTreeRun_congr prims K circuits settings runLimit h j
        D net
        _ s fun c hc => ?_]
    have hc' : c < 2 := hc
    refine sampleSlot_eq_lt h j _ ?_ ?_ <;> rw [fixedSlot_bottom_eq] <;> omega
  · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of `forge` that is not a request of a tree has one answer in each hybrid. -/
theorem signingImpl_nontree (h h' : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (ht : ∀ b, t ≠ .inr (.inl (.tree b))) :
    signingImpl prims K circuits settings runLimit h D A t =
      signingImpl prims K circuits settings runLimit h' D A t := by
  rcases t with u | (q | q)
  · rfl
  · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
    · rfl
    · exact absurd rfl (ht b)
    · rfl
    · rfl
  · rcases q with _ | state <;> rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem fixedTreeRequest_state (j : ℕ) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) :
    ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net b).run s),
      ∃ x ∈ support ((fixedTreeRuns prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net (.bottom b) 1).run s),
        r.2 = x.2 := by
  unfold fixedTreeRequest
  rw [StateT.run_bind]
  intro r hr
  obtain ⟨x, hx, hy⟩ := OracleComp.mem_support_bind_peel _ _ hr
  exact ⟨x, hx, (requestRest_adds prims D b x.2).2 r hy⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem fixedTreeRuns_one (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) :
    (fixedTreeRuns prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net tree
        1).run s =
      if mayRun runLimit D s tree then (fixedTreeRun prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net tree).run s
      else pure ((), s) := by
  simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_pure]
    exact bind_pure _
  · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A request increments the bottom run count exactly when the guard permits a run. -/
private theorem fixedTreeRequest_bottomRuns (j : ℕ) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) :
    ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net b).run s),
      bottomRuns r.2.runs = if mayRun runLimit D s (.bottom b) then bottomRuns s.runs + 1 else
          bottomRuns s.runs := by
  intro r hr
  obtain ⟨x, hx, he⟩ := fixedTreeRequest_state prims K circuits settings runLimit j D net b s r hr
  rw [he]
  rw [fixedTreeRuns_one] at hx
  split_ifs at hx ⊢ with hm
  · rw [fixedTreeRun_runs prims K circuits settings runLimit j D net _ s x hx, bottomRuns_update]
  · obtain rfl := OracleComp.eq_of_mem_support_pure _ hx
    rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRequest_runs_le (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) (k : ℕ)
    (hk : mayRun runLimit D s (.bottom b) → bottomRuns s.runs < k) (hs : bottomRuns s.runs ≤ k) :
    ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net b).run s),
      bottomRuns r.2.runs ≤ k := by
  intro r hr
  rw [fixedTreeRequest_bottomRuns prims K circuits settings runLimit j D net b s r hr]
  split
  · exact hk (by assumption)
  · exact hs

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `walkCore` reads only slots below `j` before the pause, so the hybrid of its oracles does not
matter for `h ≥ j`. -/
theorem walkCore_congr (h j : ℕ) (hjh : j ≤ h) (hlo : runLimit ≤ j) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    ∀ (s : RealState C A.net.State), bottomRuns s.runs ≤ (j - runLimit) / 2 →
      (walkCore prims K circuits settings runLimit h j D A out oa).run s =
        (walkCore prims K circuits settings runLimit j j D A out oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure forgery => intro s _; rfl
  | query_bind t next ih =>
    intro s hs
    change (walkCore prims K circuits settings runLimit h j D A out
        (PFunctor.FreeM.liftBind t next)).run s =
      (walkCore prims K circuits settings runLimit j j D A out
          (PFunctor.FreeM.liftBind t next)).run s
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      simp only [walkCore, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs with hc
      · rfl
      · have hk : mayRun runLimit D s (.bottom b) → bottomRuns s.runs < (j - runLimit) / 2 := by
          intro hm
          have hne : fixedSlot runLimit s.runs (.bottom b) + slotParity runLimit j ≠ j := fun e =>
            hc ⟨hm, e⟩
          rw [fixedSlot_bottom_eq] at hne
          unfold slotParity at hne
          omega
        have e : (signingImpl prims K circuits settings runLimit h D A
            (.inr (.inl (.tree b)))).run s =
            (signingImpl prims K circuits settings runLimit j D A
              (.inr (.inl (.tree b)))).run s :=
          fixedTreeRequest_congr_below prims K circuits settings runLimit h j hjh hlo D A.net b s hk
        rw [StateT.run_bind, StateT.run_bind, e]
        refine bind_congr_of_forall_mem_support _ fun q hq => ih q.1 q.2 ?_
        exact fixedTreeRequest_runs_le prims K circuits settings runLimit j D A.net b s _ hk hs
          (show Option (Tsig.BottomTree × Digest) × RealState C A.net.State from q) hq
    · have hstep : (signingImpl prims K circuits settings runLimit h D A t >>= fun a =>
          walkCore prims K circuits settings runLimit h j D A out (next a)).run s =
          (signingImpl prims K circuits settings runLimit j D A t >>= fun a =>
          walkCore prims K circuits settings runLimit j j D A out (next a)).run s := by
        rw [StateT.run_bind, StateT.run_bind,
          signingImpl_nontree prims K circuits settings runLimit h j D A t fun b e => ht ⟨b, e⟩]
        refine bind_congr_of_forall_mem_support _ fun q hq => ih q.1 q.2 ?_
        rw [(signingImpl_quiet prims K circuits settings runLimit j D A t
            (fun b e => ht ⟨b, e⟩) s).2 q hq]
        exact hs
      rcases t with u | (q | q)
      · simpa only [walkCore] using hstep
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · simpa only [walkCore] using hstep
        · exact absurd ⟨b, rfl⟩ ht
        · simpa only [walkCore] using hstep
        · simpa only [walkCore] using hstep
      · simpa only [walkCore] using hstep

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The top runs have slots below `runLimit ≤ j`, so hybrids `j` and `h ≥ j` agree on them. -/
theorem fixedTreeRuns_top_congr_below (h j : ℕ) (hjh : j ≤ h) (hlo : runLimit ≤ j)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    ∀ (m : ℕ) (s : RealState C net.State),
      (fixedTreeRuns prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D net
          .top m).run s =
        (fixedTreeRuns prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net
          .top m).run s
  | 0, s => rfl
  | m + 1, s => by
    simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hm
    · have hlt := FirstCounts.mayRun_lt runLimit hm
      rw [StateT.run_bind, StateT.run_bind, fixedTreeRun_congr prims K circuits settings runLimit h
          j D net .top s
        fun c hc => sampleSlot_eq_lt h j _ (by simp only [fixedSlot, treeSetups] at hc ⊢; omega)
          (by simp only [fixedSlot, treeSetups] at hc ⊢; omega)]
      exact bind_congr fun p => fixedTreeRuns_top_congr_below h j hjh hlo D net m p.2
    · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signingImpl_runs_mono (h : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (s : RealState C A.net.State) :
    ∀ r ∈ support ((signingImpl prims K circuits settings runLimit h D A t).run s),
      bottomRuns s.runs ≤ bottomRuns r.2.runs := by
  intro r hr
  by_cases ht : ∃ b, t = .inr (.inl (.tree b))
  · obtain ⟨b, rfl⟩ := ht
    rw [fixedTreeRequest_bottomRuns prims K circuits settings runLimit h D A.net b s
      (show Option (Tsig.BottomTree × Digest) × RealState C A.net.State from r) hr]
    split <;> omega
  · rw [(signingImpl_quiet prims K circuits settings runLimit h D A t
      (fun b e => ht ⟨b, e⟩) s).2 r hr]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRequest_congr_above (j h : ℕ) (hjh : j ≤ h) (hh : h ≤ j + 1) (hlo : runLimit ≤ j)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (b : Fin (2 ^ LAYER_HEIGHT))
    (s : RealState C net.State) (hs : (j - runLimit) / 2 + 1 ≤ bottomRuns s.runs) :
    (fixedTreeRequest prims K circuits settings runLimit j (wrongOutput prims.hash.toHash D) D net
        b).run s =
      (fixedTreeRequest prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D net
        b).run s := by
  unfold fixedTreeRequest
  rw [StateT.run_bind, StateT.run_bind]
  congr 1
  simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · rw [StateT.run_bind, StateT.run_bind, fixedTreeRun_congr prims K circuits settings runLimit j h
      D net _ s fun c _ => sampleSlot_eq j h _ (by rw [fixedSlot_bottom_eq]; omega)
          (by rw [fixedSlot_bottom_eq]; omega)]
  · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signing_congr_above (j : ℕ) (hlo : runLimit ≤ j) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery)
    (s : RealState C A.net.State) (hs : (j - runLimit) / 2 + 1 ≤ bottomRuns s.runs) :
    (simulateQ (signingImpl prims K circuits settings runLimit j D A) oa).run s =
      (simulateQ (signingImpl prims K circuits settings runLimit (j + 1) D A) oa).run s := by
  refine simulateQ_run_congr_inv _ _ (fun s : RealState C A.net.State =>
      (j - runLimit) / 2 + 1 ≤ bottomRuns s.runs)
    (fun t s hs => ?_) (fun t s hs r hr => le_trans hs
      (signingImpl_runs_mono prims K circuits settings runLimit j D A t s r hr)) oa s hs
  by_cases ht : ∃ b, t = .inr (.inl (.tree b))
  · obtain ⟨b, rfl⟩ := ht
    exact fixedTreeRequest_congr_above prims K circuits settings runLimit j (j + 1) (Nat.le_succ j)
      le_rfl hlo D A.net b s hs
  · rw [signingImpl_nontree prims K circuits settings runLimit j (j + 1) D A t fun b e => ht ⟨b, e⟩]

/-- The game after the prefix of the cut, from the place. -/
def cutRest (post : (C.Party → Option (Tsig.Keys C)) → ProbComp (C.Party → Option (Tsig.Keys C)))
    (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    BottomPlace hs C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) Unit
  | .live p adversary heads => do
    let r ← executePhase worldRoles D A.net setupRounds adversary
      fun i => (setupKeys prims .prss i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
    let outputs ← free (liftComp (post r.2) (LocalSpec hs C))
    bottomRest prims K circuits settings runLimit j D A (.live p r.1 heads) outputs
  | place => bottomRest prims K circuits settings runLimit j D A place fun _ => none

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bottomCutGameWith_eq (post : (C.Party → Option (Tsig.Keys C)) → ProbComp
    (C.Party → Option (Tsig.Keys C))) (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    bottomCutGameWith prims K circuits settings runLimit post j D A =
      bottomPrefix prims K circuits settings runLimit j D A >>=
        cutRest prims K circuits settings runLimit post j D A := by
  unfold bottomCutGameWith
  refine bind_congr fun place => ?_
  cases place <;> rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing phase of hybrid `h` with the win test as `winTest`. -/
theorem fixedSigning_walk (h : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (s : RealState C A.net.State) :
    (fixedSigning prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D A).run s =
      (match topHolder D s with
        | none => pure false
        | some out => simulateQ (signingImpl prims K circuits settings runLimit h D A)
            (A.forge out) >>= winTest prims D out :
        WorldM hs C A.net.State Bool).run s := by
  unfold fixedSigning
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases topHolder D s with _ | out
  · rfl
  · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The game after the pause in hybrid `h`, as the run of the tree and `resumeAfter`. -/
theorem walkRest_pause (h j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (p : BottomPause hs C A.net.State) (hm : mayRun runLimit D p.state (.bottom p.b))
    (hsig : ∀ (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec
        A.net.State)) Tsig.Forgery) (s : RealState C A.net.State),
      (j - runLimit) / 2 + 1 ≤ bottomRuns s.runs →
      (simulateQ (signingImpl prims K circuits settings runLimit h D A) oa).run s =
        (simulateQ (signingImpl prims K circuits settings runLimit (j + 1) D A) oa).run s)
    (hk : bottomRuns p.state.runs = (j - runLimit) / 2) :
    (fun _ => ()) <$> (walkRest prims K circuits settings runLimit h D A p.out (.inr p)).run
        p.state =
      (fixedTreeRun prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D A.net
          (.bottom p.b)).run p.state >>= fun x =>
        resumeAfter prims K circuits settings runLimit j D A p x.2 := by
  have e : walkRest prims K circuits settings runLimit h D A p.out (.inr p) =
      fixedTreeRequest prims K circuits settings runLimit h (wrongOutput prims.hash.toHash D) D
          A.net p.b >>= fun answer =>
        simulateQ (signingImpl prims K circuits settings runLimit h D A)
            (p.next answer) >>= winTest prims D p.out := rfl
  rw [e]
  unfold fixedTreeRequest
  simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ite_true, bind_assoc,
    StateT.run_pure, map_bind]
  refine bind_congr_of_forall_mem_support _ fun x hx => ?_
  have hx' := fixedTreeRun_runs prims K circuits settings runLimit h D A.net _ p.state x hx
  unfold resumeAfter
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine bind_congr_of_forall_mem_support _ fun y hy => ?_
  obtain ⟨answer, s2⟩ := y
  have hs2 : s2 = x.2 := (requestRest_adds prims D p.b x.2).2 _ hy
  subst hs2
  rw [hsig _ _ (by rw [hx', bottomRuns_update, hk])]
  simp only [winTest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, 
    map_bind, map_pure]

/-! ## The honest keys through the walk -/

/-- The honest operators with keys hold one parameter. -/
def OneParameter {σ : Type} (D : C.Coalition) (s : RealState C σ) : Prop :=
  ∃ parameter : PublicParam, ∀ i, i ∉ D.1 → ∀ keys, (s.operators i).keys = some keys →
    keys.publicParam = parameter

theorem oneParameter_stateParameter {σ : Type} (D : C.Coalition) (s : RealState C σ)
    (h : OneParameter D s) :
    ∀ i, i ∉ D.1 → ∀ keys, (s.operators i).keys = some keys →
      keys.publicParam = stateParameter D s := by
  obtain ⟨parameter, hp⟩ := h
  intro i hi keys hk
  rw [hp i hi keys hk]
  unfold stateParameter gameParam
  split
  · rename_i i₀ h₀
    have h₁ := List.find?_some h₀
    simp only [decide_eq_true_eq] at h₁
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.1 h₁.2
    dsimp only
    rw [hk₀, Option.map_some, Option.getD_some, hp i₀ h₁.1 k₀ hk₀]
  · rename_i h₀
    have := List.find?_eq_none.1 h₀ i (by simp [Committee.parties])
    simp [hi, hk] at this

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRun_keys (h : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) :
    ∀ r ∈ support ((fixedTreeRun prims K circuits settings runLimit h
        (wrongOutput prims.hash.toHash D) D net tree).run s),
      ∀ i, (r.2.operators i).keys = (s.operators i).keys := by
  intro r hr i
  unfold fixedTreeRun at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hr
  cases tree <;> rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem fixedTreeRuns_keys (h : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) :
    ∀ (count : ℕ) (s : RealState C net.State),
      ∀ r ∈ support ((fixedTreeRuns prims K circuits settings runLimit h
          (wrongOutput prims.hash.toHash D) D net tree count).run s),
        ∀ i, (r.2.operators i).keys = (s.operators i).keys
  | 0, s, r, hr, i => by
    simp only [fixedTreeRuns, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | count + 1, s, r, hr, i => by
    simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split_ifs at hr
    · rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨x, hx, hr⟩ := hr
      rw [fixedTreeRuns_keys h D net tree count x.2 r hr i, fixedTreeRun_keys prims K circuits
        settings runLimit h D net tree s x hx i]
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signRequest_keys {σ : Type} (D : C.Coalition) (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) (s : RealState C σ) :
    ∀ r ∈ support ((signRequest worldRoles prims.hash D i leafIndex request :
        WorldM hs C σ _).run s),
      ∀ i', (r.2.operators i').keys = (s.operators i').keys := by
  intro r hr i'
  unfold signRequest at hr
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, support_pure] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signingImpl_keys (h : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (t : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (s : RealState C A.net.State) :
    ∀ r ∈ support ((signingImpl prims K circuits settings runLimit h D A t).run s),
      ∀ i, (r.2.operators i).keys = (s.operators i).keys := by
  intro r hr i
  rcases t with t | q | q
  · simp only [signingImpl, fixedForgeImpl, StateT.run_lift, mem_support_bind_iff, support_pure] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · rcases q with i' | b | ⟨i', J, e, message⟩ | ⟨i', J, e, message, parts⟩
    · simp only [signingImpl, fixedForgeImpl, fixedOracles] at hr
      rw [hr]
    · have hr' := hr
      change (show Option (Tsig.BottomTree × Digest) × RealState C A.net.State from r) ∈
        support ((fixedTreeRequest prims K circuits settings runLimit h
          (wrongOutput prims.hash.toHash D) D A.net b).run s) at hr'
      unfold fixedTreeRequest at hr'
      rw [StateT.run_bind, mem_support_bind_iff] at hr'
      obtain ⟨x, hx, hq⟩ := hr'
      rw [(requestRest_adds prims D b x.2).2 _ hq]
      exact fixedTreeRuns_keys prims K circuits settings runLimit h D A.net _ 1 s x hx i
    · exact signRequest_keys prims D i' e (.round1 i' J e message) s
        (show Tsig.OperatorSpec C (.round1 i' J e message) × RealState C A.net.State from r) hr i
    · exact signRequest_keys prims D i' e (.round2 i' J e message parts) s
        (show Tsig.OperatorSpec C (.round2 i' J e message parts) × RealState C A.net.State from r)
        hr i
  · rcases q with _ | state
    · simp only [signingImpl, fixedForgeImpl] at hr
      rw [hr]
    · simp only [signingImpl, fixedForgeImpl] at hr
      rw [hr]

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `walkCore` keeps the keys of the operators. -/
theorem walkCore_keys (h j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (out : Tsig.PublicOutput)
    (oa : OracleComp ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State))
      Tsig.Forgery) :
    ∀ (s : RealState C A.net.State),
      ∀ r ∈ support ((walkCore prims K circuits settings runLimit h j D A out oa).run s),
        ∀ i, (r.2.operators i).keys = (s.operators i).keys := by
  induction oa using OracleComp.inductionOn with
  | pure forgery =>
    intro s r hr i
    change r ∈ support ((walkCore prims K circuits settings runLimit h j D A out
      (PFunctor.FreeM.pure forgery)).run s) at hr
    simp only [walkCore, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | query_bind t next ih =>
    intro s r hr i
    change r ∈ support ((walkCore prims K circuits settings runLimit h j D A out
      (PFunctor.FreeM.liftBind t next)).run s) at hr
    have hstep : ∀ r ∈ support ((signingImpl prims K circuits settings runLimit h D A t >>=
        fun a => walkCore prims K circuits settings runLimit h j D A out (next a)).run s),
        (r.2.operators i).keys = (s.operators i).keys := by
      intro r hr
      rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨q, hq, hr⟩ := hr
      rw [ih q.1 q.2 r hr i, signingImpl_keys prims K circuits settings runLimit h D A t s q hq i]
    by_cases ht : ∃ b, t = .inr (.inl (.tree b))
    · obtain ⟨b, rfl⟩ := ht
      simp only [walkCore, StateT.run_bind, StateT.run_get, pure_bind] at hr
      split_ifs at hr
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
        rw [hr]
      · exact hstep r hr
    · rcases t with u | (q | q)
      · exact hstep r (by simpa only [walkCore] using hr)
      · rcases q with i' | b | ⟨i', J, e, message⟩ | ⟨i', J, e, message, parts⟩
        · exact hstep r (by simpa only [walkCore] using hr)
        · exact absurd ⟨b, rfl⟩ ht
        · exact hstep r (by simpa only [walkCore] using hr)
        · exact hstep r (by simpa only [walkCore] using hr)
      · exact hstep r (by simpa only [walkCore] using hr)

omit [Fintype E] [DecidableEq E] in
/-- A bind whose two continuations agree on the support of the first computation in
`jointKeyWorld`. -/
theorem JEq.bind_world {D : C.Coalition} {α β : Type} (X : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β}
    (hfg : ∀ w, ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false) X).run w),
      JEq prims D (f z.1) (g z.1)) :
    JEq prims D (X >>= f) (X >>= g) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact EvalDistEq.bind_congr_of_support (spec := unifSpec) _ fun z hz => hfg w z hz z.2

omit [Fintype E] [DecidableEq E] in
/-- Hybrid `h ∈ {j, j + 1}` against the cut at bottom slot `j`, from the law of the game after each
pause. -/
theorem fixedGame_bottomCut (h : ℕ) (post : (C.Party → Option (Tsig.Keys C)) → ProbComp
    (C.Party → Option (Tsig.Keys C)))
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (forge j : ℕ)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge)
    (hlo : runLimit ≤ j) (hjh : j ≤ h)
    (hseed : ∀ (state : A.net.State) w, ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false)
        (executePhase worldRoles D A.net setupRounds state fun i =>
          (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))).run w),
      ∃ parameter : PublicParam, ∀ i, i ∉ D.1 → ∀ keys, z.1.2 i = some keys →
        keys.publicParam = parameter)
    (hpause : ∀ p : BottomPause hs C A.net.State, PauseInRange prims runLimit forge j p →
      mayRun runLimit D p.state (.bottom p.b) → OneParameter D p.state →
      JEq prims D ((fun _ => ()) <$>
          ((walkRest prims K circuits settings runLimit h D A p.out (.inr p)).run p.state))
        (pauseAt prims K circuits settings runLimit j D A p >>=
          cutRest prims K circuits settings runLimit post j D A)) :
    JEq prims D ((fun _ => ()) <$> fixedGame prims K circuits settings runLimit h D A)
      (bottomCutGameWith prims K circuits settings runLimit post j D A) := by
  rw [bottomCutGameWith_eq]
  unfold fixedGame fixedRun bottomPrefix
  simp only [map_bind, bind_assoc]
  refine JEq.bind_support prims _ fun state0 _ => ?_
  refine JEq.bind_world prims _ fun w z hz => ?_
  have hone := hseed state0 w z hz
  obtain ⟨⟨state, keys⟩, w'⟩ := z
  dsimp only at hone ⊢
  refine JEq.bind_world prims _ fun w₂ v _ => ?_
  obtain ⟨⟨state, ok⟩, w₂'⟩ := v
  replace hone : OneParameter D (seedState D state keys ok) := by
    obtain ⟨parameter, hpar⟩ := hone
    refine ⟨parameter, fun i hi k hk => hpar i hi k ?_⟩
    cases ok <;> simp_all [seedState, committed]
  dsimp only
  rw [StateT.run_bind, StateT.run_bind, fixedTreeRuns_top_congr_below prims K circuits settings
    runLimit h j hjh hlo D A.net]
  simp only [bind_assoc]
  refine JEq.bind_support prims _ fun q hq => ?_
  have hb := fixedTreeRuns_bounded prims K circuits settings runLimit j D A.net .top runLimit _
    (fun _ => Nat.zero_le _) q hq
  have hkq := fixedTreeRuns_keys prims K circuits settings runLimit j D A.net .top runLimit _ q hq
  have h0 : bottomRuns q.2.runs = 0 := by
    rw [fixedTreeRuns_top_bottomRuns prims K circuits settings runLimit j D A.net runLimit _ q hq]
    simp [bottomRuns, seedState]
  rw [fixedSigning_walk prims K circuits settings runLimit h D A q.2]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hk : topHolder D q.2 with _ | out
  · apply JEq.of_eq
    simp [cutRest, bottomRest]
  · dsimp only
    rw [simulateQ_signing_eq prims K circuits settings runLimit h j D A out,
      forgeWalk_eq prims K circuits settings runLimit j D A out, StateT.run_bind, StateT.run_bind, walkCore_congr prims K circuits settings runLimit h j hjh
        hlo D A out _ _ (by rw [h0]; exact Nat.zero_le _)]
    simp only [bind_assoc, Functor.map_map]
    refine JEq.bind_support prims _ fun r hr => ?_
    have hsupp := walkCore_support prims K circuits settings runLimit j j forge D A out _ forge
      le_rfl (hforge _) q.2 hb r hr
    obtain ⟨x, s'⟩ := r
    cases x with
    | inl f =>
      apply JEq.of_eq
      simp [walkRest, walkEnd, cutRest, bottomRest]
    | inr p =>
      obtain ⟨hp, hm, hstate, hout⟩ := hsupp p rfl
      have hkr := walkCore_keys prims K circuits settings runLimit j j D A out _ q.2 _ hr
      have hone' : OneParameter D p.state := by
        obtain ⟨parameter, hpar⟩ := hone
        refine ⟨parameter, fun i hi k hk => hpar i hi k ?_⟩
        dsimp only at hstate
        rw [hstate, hkr i, hkq i] at hk
        exact hk
      dsimp only at hstate hout
      subst hstate hout
      refine JEq.trans prims (JEq.of_eq prims ?_) ((hpause p hp hm hone').trans prims
        (JEq.of_eq prims ?_))
      · simp only [map_pure]
        rw [map_eq_bind_pure_comp]
        rfl
      · simp only [walkEnd, StateT.run_lift]
        simp only [bind_assoc, pure_bind]

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
