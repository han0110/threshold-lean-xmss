module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoMid

/-!
# A fresh value at an unread cell, and the drop of free reads

A world program with no programming call has one law of the result and the log from a cache,
and from the cache with a fresh value at an empty cell that is no cell of `Th`.
`tailDrop` proves `TailDrop`.
Each call of the free program is a draw, a fixed answer, a cached answer or a fresh value at an
empty cell, and its answer is forgotten.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

section Shape

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
    (seed : C.Term → Seed)

/-- Each call of `compWorld` that is no programming call is a call of `hashAnswer` at one cell, with
the hidden cache and a new log fixed, or a call that reads and writes no cell of the hash cache. -/
theorem stepShape (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ DkgCorrectnessProof.WorldProgramQuery t) (h : HiddenCache C) (l : List ι) :
    (∃ (q' : ι) (f : hs.Range q' → (WorldSpec (RoSpec hs C)).Range t) (l' : List ι), ∀ c,
      (compWorld prims D parts seed t).run ((c, h), l) =
        (fun z => (f z.1, ((z.2, h), l'))) <$> (prims.hashAnswer q').run c) ∨
    (∃ m : ProbComp ((WorldSpec (RoSpec hs C)).Range t × (HiddenCache C × List ι)), ∀ c,
      (compWorld prims D parts seed t).run ((c, h), l) =
        (fun r => (r.1, ((c, r.2.1), r.2.2))) <$> m) := by
  rcases t with ((n | q | x) | p) | (n | q | x)
  · obtain ⟨p, hp⟩ : ∃ p, prims.localAnswer (.inl n) = StateT.lift p := ⟨_, rfl⟩
    refine Or.inr ⟨(fun a => (a, (h, l ++ []))) <$> p, fun c => ?_⟩
    change (loggedWorld prims D _).run _ = _
    simp only [loggedWorld, streamWorld, onHash, StateT.run_mk]
    change _ <$> (_ <$> (prims.localAnswer (.inl n)).run c) = _
    rw [hp, StateT.run_lift]
    simp [countedCells]
  · refine Or.inl ⟨q, id, l ++ [q], fun c => ?_⟩
    change (loggedWorld prims D _).run _ = _
    simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, countedCells, Functor.map_map]
    rfl
  · refine Or.inl ⟨prims.streamCell x.1.2, fun d => prims.aes.eval (prims.decode x.1.2 d) x.2,
      l ++ [], fun c => ?_⟩
    change (loggedWorld prims D _).run _ = _
    simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, countedCells, Functor.map_map]
    change _ <$> (prims.prgAnswer x).run c = _
    simp only [Primitives.prgAnswer, bind_pure_comp, Functor.map_map, StateT.run_map]
  · exact absurd trivial ht
  · obtain ⟨p, hp⟩ : ∃ p, prims.localAnswer (.inl n) = StateT.lift p := ⟨_, rfl⟩
    refine Or.inr ⟨(fun a => (a, (h, l ++ []))) <$> p, fun c => ?_⟩
    change (loggedWorld prims D _).run _ = _
    simp only [loggedWorld, streamWorld, onHash, StateT.run_mk]
    change _ <$> (_ <$> (prims.localAnswer (.inl n)).run c) = _
    rw [hp, StateT.run_lift]
    simp [countedCells]
  · rcases hT : hiddenTermOf prims D parts q with _ | T
    · refine Or.inl ⟨q, id, l ++ [], fun c => ?_⟩
      rw [compWorld_of_ne prims D parts seed _ fun q' e => by cases e; exact hT]
      simp only [loggedWorld, streamWorld, onHash, StateT.run_mk, countedCells, Functor.map_map]
      rfl
    · refine Or.inr ⟨pure (hiddenValue prims D parts seed hT, (h, l)), fun c => ?_⟩
      rw [compWorld_some prims D parts seed hT]
      simp only [StateT.run_pure, map_pure]
  · by_cases hx : Hidden D x.1.1
    · refine Or.inr ⟨(fun r => (r.1, (r.2, l ++ []))) <$>
        ((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle x).run h, fun c => ?_⟩
      change (loggedWorld prims D _).run _ = _
      simp only [loggedWorld, streamWorld, hx, ite_true, StateT.run_mk, countedCells,
          Functor.map_map]
    · refine Or.inl ⟨prims.streamCell x.1.2, fun d => prims.aes.eval (prims.decode x.1.2 d) x.2,
        l ++ [], fun c => ?_⟩
      change (loggedWorld prims D _).run _ = _
      simp only [loggedWorld, streamWorld, hx, ite_false, onHash, StateT.run_mk, countedCells,
        Functor.map_map]
      change _ <$> (prims.prgAnswer x).run c = _
      simp only [Primitives.prgAnswer, bind_pure_comp, Functor.map_map, StateT.run_map]

theorem hashAnswer_fresh (q : ι) (hq : ¬ IsFixed prims q) (c : hs.QueryCache) (hc : c q = none) :
    (prims.hashAnswer q).run c = (fun u => (u, c.cacheQuery q u)) <$> ($ᵗ hs.Range q) := by
  rw [hashAnswer_of_not_isFixed prims hq, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _
      hc]
  rfl

theorem hashAnswer_read (q : ι) (hq : ¬ IsFixed prims q) (c : hs.QueryCache) (hc : c q = none) :
    (prims.hashAnswer q).run c =
      $ᵗ hs.Range q >>= fun u => (prims.hashAnswer q).run (c.cacheQuery q u) := by
  rw [hashAnswer_fresh prims q hq c hc, map_eq_bind_pure_comp]
  refine bind_congr fun u => ?_
  rw [hashAnswer_of_not_isFixed prims hq, OracleSpec.randomOracle,
    QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _)]
  rfl

/-- A world program with no programming call has one law of the result and the log from a cache, and
from the cache with a fresh value at a cell that has no value and is no cell of `Th`. -/
theorem freshDrop {α : Type} (T : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hT : AllQueriesSatisfy T fun t => ¬ DkgCorrectnessProof.WorldProgramQuery t) :
    ∀ (c : hs.QueryCache) (h : HiddenCache C) (l : List ι) (q : ι), ¬ IsFixed prims q →
      c q = none →
      (fun z => (z.1, z.2.2)) <$> ($ᵗ hs.Range q >>= fun u =>
        (simulateQ (compWorld prims D parts seed) T).run ((c.cacheQuery q u, h), l)) =ᵈ
        (fun z => (z.1, z.2.2)) <$> (simulateQ (compWorld prims D parts seed) T).run
            ((c, h), l) := by
  induction T using OracleComp.inductionOn with
  | pure a =>
    intro c h l q _ _
    simp only [simulateQ_pure, StateT.run_pure, map_bind, map_pure]
    exact EvalDistEq.bind_const _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hT
    intro c h l q hq hc
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self, map_bind]
    rcases stepShape prims D parts seed t hT.1 h l with ⟨q', f, l', hstep⟩ | ⟨m, hstep⟩
    · simp only [hstep, bind_map_left]
      by_cases hqq : q' = q
      · subst hqq
        rw [hashAnswer_read prims q' hq c hc, bind_assoc]
      · have hframe : ∀ u, (prims.hashAnswer q').run (c.cacheQuery q u) =
            (fun z => (z.1, z.2.cacheQuery q u)) <$> (prims.hashAnswer q').run c := fun u =>
          DkgCorrectnessProof.UsedHit.hashAnswer_map prims q' (fun c => c.cacheQuery q u) c
            (QueryCache.cacheQuery_of_ne _ _ hqq) (fun v => cacheQuery_comm hqq v u c)
        simp only [hframe, bind_map_left]
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
        have hzq : z.2 q = none := by
          rw [hashAnswer_keep_other prims q' q (Ne.symm hqq) c z hz]
          exact hc
        have := ih (f z.1) (hT.2 _) z.2 h l' q hq hzq
        simpa only [map_bind, id_eq] using this
    · simp only [hstep, bind_map_left]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun r => ?_
      have := ih r.1 (hT.2 _) c r.2.1 r.2.2 q hq hc
      simpa only [map_bind, id_eq] using this

end Shape

section Drop

variable (prims : Primitives hs C)

/-- One local call in front of a world program with no programming call, with its answer forgotten,
can be dropped for the result and the log. -/
theorem oneDrop (D : C.Coalition) (parts : C.Party → Parts C) (seed : C.Term → Seed) {α : Type}
    (t : (LocalSpec hs C).Domain) (ht : NoStream t) (T : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hT : AllQueriesSatisfy T fun t => ¬ DkgCorrectnessProof.WorldProgramQuery t)
        (c : hs.QueryCache)
    (h : HiddenCache C) (l : List ι) :
    ((compLocal prims D parts seed t).run c >>= fun p =>
      (fun z => (z.1, z.2.2)) <$> (simulateQ (compWorld prims D parts seed) T).run ((p.2, h), l)) =ᵈ
      (fun z => (z.1, z.2.2)) <$> (simulateQ (compWorld prims D parts seed) T).run ((c, h), l) := by
  rcases t with n | q | x
  · obtain ⟨p, hp⟩ : ∃ p, prims.localAnswer (.inl n) = StateT.lift p := ⟨_, rfl⟩
    change ((prims.localAnswer (.inl n)).run c >>= _) =ᵈ _
    rw [hp, StateT.run_lift, bind_assoc]
    simp only [pure_bind]
    exact EvalDistEq.bind_const _ _
  · rcases hT0 : hiddenTermOf prims D parts q with _ | T0
    · have e : compLocal prims D parts seed (.inr (.inl q)) = prims.hashAnswer q := by
        rw [compLocal_none prims D parts seed hT0]
        rfl
      rw [e]
      by_cases hf : IsFixed prims q
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hf
        rw [hashAnswer_of_isFixed prims hu, StateT.run_pure, pure_bind]
      · rcases hc : c q with _ | v
        · rw [hashAnswer_fresh prims q hf c hc, bind_map_left]
          have := freshDrop prims D parts seed T hT c h l q hf hc
          simpa only [map_bind] using this
        · rw [hashAnswer_of_not_isFixed prims hf, OracleSpec.randomOracle,
            QueryImpl.withCaching_run_some _ hc, pure_bind]
    · rw [compLocal_some prims D parts seed hT0, StateT.run_pure, pure_bind]
  · exact absurd ht id

/-- `TailDrop` holds. -/
theorem tailDrop : TailDrop prims := by
  intro D parts seed α β X hX T hT s
  rw [simulateQ_bind, StateT.run_bind, compWorld_free_run prims D parts seed X hX s, bind_map_left]
  have hT' := allQ_of_noCall hT
  obtain ⟨⟨c, h⟩, l⟩ := s
  simp only [map_bind]
  induction X using OracleComp.inductionOn generalizing c with
  | pure b =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hX
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self, bind_assoc]
    refine (EvalDistEq.bind_right _ fun (p : (LocalSpec hs C).Range t × hs.QueryCache) =>
      ih p.1 (hX.2 p.1) p.2).trans ?_
    exact oneDrop prims D parts seed t hX.1 T hT' c h l

end Drop

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
