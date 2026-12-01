module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepWalk
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Merge

/-!
# The derive side

`deriveSide` proves `DeriveSide`. The suffix of `pairRun` is the suffix of `partsRef` with each
free call of `H` at `markCell` sent to the shifted hidden cell `X`, so the middle world is
`markWorld`. `markWorld` and `partsWorld` agree until `X` is named, and `DeriveSync` couples their
states up to that point.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof (Grows Grows.refl loggedWorld_grows randomOracle_grows
  mainCell loggedWorld_freeHash loggedWorld_countedHash localProgram_inl localProgram_inr)
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal (commitAddress termAddress)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-! ## One cell with a set value -/

section Put

variable (prims : Primitives hs C) (X : SetupQuery C)

/-- The cache `c` with the seed `o` at the cell of `X`. -/
def putAt (o : Option Seed) (c : hs.QueryCache) : hs.QueryCache :=
  QueryCache.ofFn fun t => if h : t = prims.setupCell X then h.symm ▸ o.map (prims.setupEquiv X).symm
    else c t

/-- The world state `w` with the seed `o` at the cell of `X`. -/
def putLog (o : Option Seed) (w : LogState hs C) : LogState hs C :=
  ((putAt prims X o w.1.1, w.1.2), w.2)

omit [∀ t, SampleableType (hs.Range t)] in
theorem putAt_ne {o : Option Seed} {c : hs.QueryCache} {t : ι} (h : t ≠ prims.setupCell X) :
    putAt prims X o c t = c t := by
  simp [putAt, h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem putAt_self (o : Option Seed) (c : hs.QueryCache) :
    putAt prims X o c (prims.setupCell X) = o.map (prims.setupEquiv X).symm := by
  simp [putAt]

omit [∀ t, SampleableType (hs.Range t)] in
theorem putAt_cacheQuery_ne (o : Option Seed) (c : hs.QueryCache) {t : ι}
    (h : t ≠ prims.setupCell X) (v : hs.Range t) :
    putAt prims X o (c.cacheQuery t v) = (putAt prims X o c).cacheQuery t v := by
  refine QueryCache.ext fun t' => ?_
  by_cases h' : t' = t
  · subst h'
    rw [putAt_ne prims X h, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ h']
    by_cases hX : t' = prims.setupCell X
    · subst hX
      rw [putAt_self, putAt_self]
    · rw [putAt_ne prims X hX, putAt_ne prims X hX, QueryCache.cacheQuery_of_ne _ _ h']

omit [∀ t, SampleableType (hs.Range t)] in
theorem putAt_none_cacheQuery (c : hs.QueryCache) (u : hs.Range (prims.setupCell X)) :
    (putAt prims X none c).cacheQuery (prims.setupCell X) u =
      putAt prims X (some (prims.setupEquiv X u)) c := by
  refine QueryCache.ext fun t' => ?_
  by_cases hX : t' = prims.setupCell X
  · subst hX
    simp [putAt_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hX, putAt_ne prims X hX, putAt_ne prims X hX]

omit [∀ t, SampleableType (hs.Range t)] in
theorem putAt_of_none {c : hs.QueryCache} (h : c (prims.setupCell X) = none) :
    putAt prims X none c = c := by
  refine QueryCache.ext fun t' => ?_
  by_cases hX : t' = prims.setupCell X
  · subst hX
    rw [putAt_self, h]
    rfl
  · rw [putAt_ne prims X hX]

theorem randomOracle_putAt {o : Option Seed} {t : ι} (h : t ≠ prims.setupCell X)
    (c : hs.QueryCache) :
    (hs.randomOracle t).run (putAt prims X o c) =
      (fun z => (z.1, putAt prims X o z.2)) <$> (hs.randomOracle t).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, putAt_ne prims X h]
  cases c t with
  | some v => simp
  | none => simp [putAt_cacheQuery_ne prims X o c h]

theorem hashAnswer_putAt {o : Option Seed} {t : ι} (h : t ≠ prims.setupCell X)
    (c : hs.QueryCache) :
    (prims.hashAnswer t).run (putAt prims X o c) =
      (fun z => (z.1, putAt prims X o z.2)) <$> (prims.hashAnswer t).run c := by
  simp only [Primitives.hashAnswer, Dkg.hashAnswer]
  cases prims.fixed t with
  | some u => simp
  | none => exact randomOracle_putAt prims X h c

theorem prgAnswer_putAt (hX : ∀ k, X ≠ .streamKey k) (o : Option Seed) (x : PrgInput C)
    (c : hs.QueryCache) :
    (prims.prgAnswer x).run (putAt prims X o c) =
      (fun z => (z.1, putAt prims X o z.2)) <$> (prims.prgAnswer x).run c := by
  have h : prims.streamCell x.1.2 ≠ prims.setupCell X :=
    fun e => hX x.1.2 (prims.setupCell_injective e).symm
  simp only [Primitives.prgAnswer, StateT.run_bind, hashAnswer_putAt prims X h, bind_map_left,
    map_bind]
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem programAnswer_putAt (o : Option Seed) (x : (t : ι) × hs.Range t)
    (h : x.1 ≠ prims.setupCell X) (c : hs.QueryCache) :
    (Dkg.programAnswer prims.fixed x).run (putAt prims X o c) =
      (fun z => (z.1, putAt prims X o z.2)) <$> (Dkg.programAnswer prims.fixed x).run c := by
  simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind, putAt_ne prims X h]
  split_ifs
  · simp
  · simp [putAt_cacheQuery_ne prims X o c h]

theorem localAnswer_putAt (hX : ∀ k, X ≠ .streamKey k) (o : Option Seed)
    (t : (LocalSpec hs C).Domain) (h : ∀ q, t = .inr (.inl q) → q ≠ prims.setupCell X)
    (c : hs.QueryCache) :
    (prims.localAnswer t).run (putAt prims X o c) =
      (fun z => (z.1, putAt prims X o z.2)) <$> (prims.localAnswer t).run c := by
  rcases t with u | q | x
  · simp [Primitives.localAnswer, unifFwdImpl]
  · exact hashAnswer_putAt prims X (h q rfl) c
  · exact prgAnswer_putAt prims X hX o x c

/-- A call of the world whose cell is not the cell of `X` runs on the state with the seed `o` at
`X` as on the state, with the seed `o` at `X` at the end. -/
theorem loggedWorld_putLog (D : C.Coalition) (hX : ∀ k, X ≠ .streamKey k) (o : Option Seed)
    (t : (WorldSpec (RoSpec hs C)).Domain) (h : ∀ q, mainCell t = some q → q ≠ prims.setupCell X)
    (st : LogState hs C) :
    (loggedWorld prims D t).run (putLog prims X o st) =
      (fun z => (z.1, putLog prims X o z.2)) <$> (loggedWorld prims D t).run st := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  all_goals simp only [loggedWorld, streamWorld, onHash, putLog, StateT.run_mk, Functor.map_map]
  · rw [localProgram_inl, localAnswer_putAt prims X hX o (Sum.inl u) (fun _ e => nomatch e),
      Functor.map_map]
    rfl
  · rw [localProgram_inl, localAnswer_putAt prims X hX o (Sum.inr (Sum.inl q)) (fun q' e => by
      cases e; exact h _ rfl), Functor.map_map]
    rfl
  · rw [localProgram_inl, localAnswer_putAt prims X hX o (Sum.inr (Sum.inr x))
      (fun _ e => nomatch e), Functor.map_map]
    rfl
  · rw [localProgram_inr]
    change _ <$> (Dkg.programAnswer prims.fixed ⟨q, v⟩).run _ =
      _ <$> (Dkg.programAnswer prims.fixed ⟨q, v⟩).run _
    rw [programAnswer_putAt prims X o ⟨q, v⟩ (h q rfl), Functor.map_map]
    rfl
  · rw [localProgram_inr]
    change _ <$> (pure false : StateT hs.QueryCache ProbComp Bool).run _ =
      _ <$> (pure false : StateT hs.QueryCache ProbComp Bool).run _
    simp
  · rw [localAnswer_putAt prims X hX o (Sum.inl u) (fun _ e => nomatch e), Functor.map_map]
    rfl
  · rw [localAnswer_putAt prims X hX o (Sum.inr (Sum.inl q)) (fun q' e => by
      cases e; exact h _ rfl), Functor.map_map]
    rfl
  · split_ifs
    · simp only [StateT.run_mk, Functor.map_map]
    · simp only [StateT.run_mk, Functor.map_map]
      rw [localAnswer_putAt prims X hX o (Sum.inr (Sum.inr x)) (fun _ e => nomatch e),
        Functor.map_map]
      rfl

end Put

/-! ## The two worlds call by call -/

section Calls

variable (prims : Primitives hs C) (D : C.Coalition) (X : SetupQuery C)

/-- `pairWorld` on the calls of `partsRef`, where a free call of `H` at the cell of `markCell` asks
the cell of `X`. -/
def markWorld : QueryImpl (WorldSpec (RoSpec hs C)) (StateT (PairState hs C) ProbComp) := fun t =>
  simulateQ (pairWorld prims D (prims.setupCell X)) (cellRw prims (markTo X) t)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem free_liftComp_query (c : ι) :
    free (liftComp (query (spec := RoSpec hs C) (.inl c) : OracleComp (RoSpec hs C) _)
      (LocalSpec hs C)) =
      (liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr (.inl c)))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) := by
  unfold free
  change simulateQ _ (query (spec := LocalSpec hs C) (.inr (.inl c)) :
    OracleComp (LocalSpec hs C) _) = _
  rw [simulateQ_HasQuery_query]
  rfl

theorem markWorld_of_cellRw (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : cellRw prims (markTo X) t = liftM (OracleSpec.query t)) :
    markWorld prims D X t = pairWorld prims D (prims.setupCell X) t := by
  rw [markWorld, h, simulateQ_spec_query]

/-- A free call of `H` at a cell other than the cell of `markCell` runs as in `pairWorld`. -/
theorem markWorld_free (c : ι) (hc : c ≠ prims.setupCell markCell) :
    markWorld prims D X (.inr (.inr (.inl c))) = pairWorld prims D (prims.setupCell X)
      (.inr (.inr (.inl c))) := by
  refine markWorld_of_cellRw prims D X _ ?_
  change free (liftComp (roCell prims (markTo X) c) (LocalSpec hs C)) = _
  rw [roCell_of_keep prims (markTo X) c (fun q hq => ?_), free_liftComp_query]
  have hq' : q ≠ markCell := fun e => hc (by rw [← hq, e])
  simp [markTo, hq']

/-- A free call of `H` at the cell of `markCell` asks the cell of `X` in `pairWorld`. -/
theorem markWorld_mark (s : PairState hs C) :
    (markWorld prims D X (.inr (.inr (.inl (prims.setupCell markCell))))).run s =
      (fun r => (reseed prims X markCell r.1, r.2)) <$>
        (pairWorld prims D (prims.setupCell X) (.inr (.inr (.inl (prims.setupCell X))))).run s := by
  have hm : markTo X markCell = X := by simp [markTo]
  have e : cellRw prims (markTo X) (.inr (.inr (.inl (prims.setupCell markCell)))) =
      reseed prims X markCell <$> (liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C))
        (.inr (.inr (.inl (prims.setupCell X))))) : OracleComp (WorldSpec (RoSpec hs C)) _) := by
    change free (liftComp (roCell prims (markTo X) (prims.setupCell markCell)) (LocalSpec hs C)) = _
    rw [roCell_setupCell, liftComp_map]
    unfold free
    rw [simulateQ_map]
    rw [show (simulateQ (fun t => query (spec := WorldSpec (RoSpec hs C)) (.inr t))
        (liftComp (query (spec := RoSpec hs C) (.inl (prims.setupCell (markTo X markCell))) :
          OracleComp (RoSpec hs C) _) (LocalSpec hs C))) =
        (liftM (OracleSpec.query (spec := WorldSpec (RoSpec hs C))
          (.inr (.inr (.inl (prims.setupCell (markTo X markCell)))))) :
            OracleComp (WorldSpec (RoSpec hs C)) _) from free_liftComp_query _]
    rw [hm]
  rw [markWorld, e, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

theorem pairWorld_private {q : ι} (hq : PairCell prims D q) (Y : ι) (s : PairState hs C) :
    (pairWorld prims D Y (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (s.1, r.2, s.2.2))) <$> (hs.randomOracle q).run s.2.1 := by
  simp only [pairWorld, hq, ite_true, StateT.run_mk]

theorem pairWorld_shared {q : ι} (hq : ¬ PairCell prims D q) (Y : ι) (s : PairState hs C) :
    (pairWorld prims D Y (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (r.2, s.2))) <$> (loggedWorld prims D (.inr (.inr (.inl q)))).run s.1 := by
  simp only [pairWorld, hq, ite_false, StateT.run_mk]

theorem pairWorld_other (Y : ι) (t : (WorldSpec (RoSpec hs C)).Domain)
    (h : ∀ q, t ≠ .inr (.inr (.inl q))) (s : PairState hs C) :
    (pairWorld prims D Y t).run s =
      (fun r => (r.1, (r.2, s.2.1, s.2.2 || decide (TouchAt Y t)))) <$>
        (loggedWorld prims D t).run s.1 := by
  rcases t with ((u | q | x) | p) | (u | q | x)
  any_goals rfl
  exact absurd rfl (h q)

theorem partsWorld_private {q : ι} (hq : PrivateCell prims D q) (s : PartsState hs C) :
    (partsWorld prims D (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (s.1, r.2, s.2.2))) <$> (hs.randomOracle q).run s.2.1 := by
  simp only [partsWorld, hq, ite_true, StateT.run_mk]

theorem partsWorld_shared {q : ι} (hq : ¬ PrivateCell prims D q) (s : PartsState hs C) :
    (partsWorld prims D (.inr (.inr (.inl q)))).run s =
      (fun r => (r.1, (r.2, s.2))) <$> (loggedWorld prims D (.inr (.inr (.inl q)))).run s.1 := by
  simp only [partsWorld, hq, ite_false, StateT.run_mk]

theorem partsWorld_program (p : (ProgramSpec (RoSpec hs C)).Domain) (s : PartsState hs C) :
    (partsWorld prims D (.inl (.inr p))).run s =
      (fun r => (r.1, (r.2, s.2.1, s.2.2 ++ [p.1]))) <$>
        (loggedWorld prims D (.inl (.inr p))).run s.1 := rfl

theorem partsWorld_other (t : (WorldSpec (RoSpec hs C)).Domain)
    (h₁ : ∀ q, t ≠ .inr (.inr (.inl q))) (h₂ : ∀ p, t ≠ .inl (.inr p)) (s : PartsState hs C) :
    (partsWorld prims D t).run s = (fun r => (r.1, (r.2, s.2))) <$> (loggedWorld prims D t).run s.1 := by
  rcases t with ((u | q | x) | p) | (u | q | x)
  any_goals rfl
  · exact absurd rfl (h₂ p)
  · exact absurd rfl (h₁ q)

/-- Each call of `partsWorld` grows the shared cache and the list of the programming cells. -/
theorem partsWorld_grows (t : (WorldSpec (RoSpec hs C)).Domain) (s : PartsState hs C) :
    ∀ z ∈ support ((partsWorld prims D t).run s), Grows s.1.1.1 z.2.1.1.1 ∧
      ∀ q ∈ s.2.2, q ∈ z.2.2.2 := by
  intro z hz
  by_cases h₁ : ∃ q, t = .inr (.inr (.inl q))
  · obtain ⟨q, rfl⟩ := h₁
    by_cases hq : PrivateCell prims D q
    · rw [partsWorld_private prims D hq] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact ⟨Grows.refl _, fun _ h => h⟩
    · rw [partsWorld_shared prims D hq] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨(loggedWorld_grows prims D _ _ w hw).1, fun _ h => h⟩
  by_cases h₂ : ∃ p, t = .inl (.inr p)
  · obtain ⟨p, rfl⟩ := h₂
    rw [partsWorld_program] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨(loggedWorld_grows prims D _ _ w hw).1, fun _ h => List.mem_append_left _ h⟩
  push Not at h₁ h₂
  rw [partsWorld_other prims D t (fun q e => h₁ q e) (fun p e => h₂ p e)] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨(loggedWorld_grows prims D _ _ w hw).1, fun _ h => h⟩

end Calls

/-! ## The coupling -/

section Coupling

variable (prims : Primitives hs C) (D : C.Coalition) (X : SetupQuery C)

/-- The cell of `X` has a value in the shared cache of `partsWorld` or is in its list of the
programming cells. -/
def NamedAt (s : PartsState hs C) : Prop :=
  (s.1.1.1 (prims.setupCell X)).isSome ∨ .inl (prims.setupCell X) ∈ s.2.2

/-- The flag of `markWorld` is down, its world state is the world state of `partsWorld` with the seed
of `markCell` of the private cache at `X`, and the private caches agree off `markCell`. -/
def DeriveSync (s₁ : PairState hs C) (s₂ : PartsState hs C) : Prop :=
  s₁.2.2 = false ∧
    s₁.1 = putLog prims X ((s₂.2.1 (prims.setupCell markCell)).map (prims.setupEquiv markCell))
      s₂.1 ∧
    ∀ q, q ≠ prims.setupCell markCell → s₁.2.1 q = s₂.2.1 q

/-- The facts on the shifted hidden cell that the coupling uses. -/
structure CellFacts (X : SetupQuery C) : Prop where
  ne_mark : X ≠ markCell
  not_pair : ¬ PairCell prims D (prims.setupCell X)
  not_stream : ∀ k, X ≠ .streamKey k

theorem namedAt_sticky (t : (WorldSpec (RoSpec hs C)).Domain) (s : PartsState hs C)
    (h : NamedAt prims X s) : ∀ b ∈ support ((partsWorld prims D t).run s), NamedAt prims X b.2 := by
  intro b hb
  obtain ⟨hg, hl⟩ := partsWorld_grows prims D t s b hb
  rcases h with h | h
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    exact Or.inl (by rw [hg _ v hv]; rfl)
  · exact Or.inr (hl _ h)

/-- A call that runs as `loggedWorld` on both sides and asks no cell of `X` keeps the coupling. -/
theorem deriveStep_frame (hX : ∀ k, X ≠ .streamKey k) (t : (WorldSpec (RoSpec hs C)).Domain)
    (s₁ : PairState hs C) (s₂ : PartsState hs C) (hsync : DeriveSync prims X s₁ s₂)
    (hmain : ∀ q, mainCell t = some q → q ≠ prims.setupCell X) (L : List (RoSpec hs C).Domain)
    (h₁ : (markWorld prims D X t).run s₁ =
      (fun z => (z.1, (z.2, s₁.2.1, s₁.2.2))) <$> (loggedWorld prims D t).run s₁.1)
    (h₂ : (partsWorld prims D t).run s₂ =
      (fun z => (z.1, (z.2, s₂.2.1, L))) <$> (loggedWorld prims D t).run s₂.1) :
    RelTriple ((markWorld prims D X t).run s₁) ((partsWorld prims D t).run s₂)
      (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := by
  obtain ⟨hf, hl, hp⟩ := hsync
  rw [h₁, h₂, hl, loggedWorld_putLog prims X D hX _ t hmain, Functor.map_map]
  exact relTriple_map (relTriple_refl_of_mem_support _ fun z _ => Or.inr (Or.inr ⟨rfl, hf, rfl, hp⟩))

/-- A free call at a commitment cell between two honest operators asks the private cache on both
sides. -/
theorem deriveStep_private (q : ι) (hq : q ≠ prims.setupCell markCell) (s₁ : PairState hs C)
    (s₂ : PartsState hs C) (hsync : DeriveSync prims X s₁ s₂) :
    RelTriple ((fun r => (r.1, (s₁.1, r.2, s₁.2.2))) <$> (hs.randomOracle q).run s₁.2.1)
      ((fun r => (r.1, (s₂.1, r.2, s₂.2.2))) <$> (hs.randomOracle q).run s₂.2.1)
      (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := by
  obtain ⟨hf, hl, hp⟩ := hsync
  rw [randomOracle.run_eq, randomOracle.run_eq, hp q hq]
  cases hc : s₂.2.1 q with
  | some v =>
    simp only [map_pure]
    exact relTriple_pure_pure (Or.inr (Or.inr ⟨rfl, hf, hl, hp⟩))
  | none =>
    simp only [map_bind, map_pure]
    refine relTriple_bind (relTriple_refl ($ᵗ hs.Range q)) fun a b hab => ?_
    cases hab
    refine relTriple_pure_pure (Or.inr (Or.inr ⟨rfl, hf, ?_, fun q' hq' => ?_⟩))
    · simp only [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hq)]
      exact hl
    · by_cases e : q' = q
      · subst e
        simp
      · simp only [QueryCache.cacheQuery_of_ne _ _ e]
        exact hp q' hq'

omit [DecidableEq ι] in
/-- The uniform answers at two setup cells, coupled by the seed. -/
theorem relTriple_uniform_reseed (a b : SetupQuery C) :
    RelTriple ($ᵗ hs.Range (prims.setupCell a)) ($ᵗ hs.Range (prims.setupCell b))
      (fun u v => v = reseed prims a b u) := by
  have hbij : Function.Bijective (reseed prims a b) :=
    ((prims.setupEquiv a).trans (prims.setupEquiv b).symm).bijective
  refine relTriple_of_evalDistEq_right
    (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij) ?_
  have h := relTriple_map (f := id) (g := reseed prims a b) (R := fun u v => v = reseed prims a b u)
    (relTriple_post_mono (relTriple_refl ($ᵗ hs.Range (prims.setupCell a))) fun u v huv => by
      subst huv; rfl)
  rwa [id_map] at h

/-- A free call at `markCell` asks the cell of `X` in the shared cache of `markWorld` and `markCell`
in the private cache of `partsWorld`. -/
theorem deriveStep_mark (s₁ : PairState hs C) (s₂ : PartsState hs C)
    (hsync : DeriveSync prims X s₁ s₂) :
    RelTriple ((fun r => (reseed prims X markCell r.1, (((r.2, s₁.1.1.2), s₁.1.2), s₁.2))) <$>
        (hs.randomOracle (prims.setupCell X)).run s₁.1.1.1)
      ((fun r => (r.1, (s₂.1, r.2, s₂.2.2))) <$>
        (hs.randomOracle (prims.setupCell markCell)).run s₂.2.1)
      (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := by
  obtain ⟨w₁, p₁, f₁⟩ := s₁
  obtain ⟨hf, hl, hp⟩ := hsync
  simp only at hf hl hp
  subst hf hl
  rw [randomOracle.run_eq, randomOracle.run_eq]
  simp only [putLog, putAt_self]
  cases hc : s₂.2.1 (prims.setupCell markCell) with
  | some v =>
    simp only [Option.map_some, map_pure]
    refine relTriple_pure_pure (Or.inr (Or.inr ⟨by simp [reseed], rfl, by simp [putLog, hc], hp⟩))
  | none =>
    simp only [Option.map_none, map_bind, map_pure]
    refine relTriple_bind (relTriple_uniform_reseed prims X markCell) fun a b hab => ?_
    subst hab
    refine relTriple_pure_pure (Or.inr (Or.inr ⟨rfl, rfl, ?_, fun q' hq' => ?_⟩))
    · simp [putLog, putAt_none_cacheQuery, setupEquiv_reseed]
    · simp only [QueryCache.cacheQuery_of_ne _ _ hq']
      exact hp q' hq'

/-- A call other than a free call of `H` and other than a programming call in `partsWorld`, with no
cell of `X`, keeps the coupling. -/
theorem deriveStep_other (hX : CellFacts prims D X) (t : (WorldSpec (RoSpec hs C)).Domain)
    (h₁ : ∀ q, t ≠ .inr (.inr (.inl q))) (hmain : ∀ q, mainCell t = some q → q ≠ prims.setupCell X)
    (htouch : ¬ TouchAt (prims.setupCell X) t) (L : List (RoSpec hs C).Domain) (s₁ : PairState hs C)
    (s₂ : PartsState hs C) (hsync : DeriveSync prims X s₁ s₂)
    (h₂ : (partsWorld prims D t).run s₂ =
      (fun z => (z.1, (z.2, s₂.2.1, L))) <$> (loggedWorld prims D t).run s₂.1) :
    RelTriple ((markWorld prims D X t).run s₁) ((partsWorld prims D t).run s₂)
      (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := by
  refine deriveStep_frame prims D X hX.not_stream t s₁ s₂ hsync hmain L ?_ h₂
  rw [markWorld_of_cellRw prims D X t (by rcases t with ((u | q | x) | p) | (u | q | x) <;>
    first | rfl | exact absurd rfl (h₁ _)), pairWorld_other prims D _ t h₁,
    decide_eq_false htouch, Bool.or_false]

/-- The coupling of one call of the two worlds, until the cell of `X` is named. -/
theorem deriveStep (hX : CellFacts prims D X) (t : (WorldSpec (RoSpec hs C)).Domain)
    (s₁ : PairState hs C) (s₂ : PartsState hs C) (hsync : DeriveSync prims X s₁ s₂)
    (_hb : ¬ NamedAt prims X s₂) :
    RelTriple ((markWorld prims D X t).run s₁) ((partsWorld prims D t).run s₂)
      (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := by
  have named : (∀ b ∈ support ((partsWorld prims D t).run s₂), NamedAt prims X b.2) →
      RelTriple ((markWorld prims D X t).run s₁) ((partsWorld prims D t).run s₂)
        (Until (fun _ => False) (NamedAt prims X) (DeriveSync prims X)) := fun h =>
    relTriple_of_support_right fun b hb _ => Or.inr (Or.inl (h b hb))
  have hcell : ∀ (c : hs.QueryCache),
      ∀ z ∈ support ((prims.hashAnswer (prims.setupCell X)).run c),
        (z.2 (prims.setupCell X)).isSome := by
    intro c z hz
    rw [prims.hashAnswer_setupCell X] at hz
    exact Option.isSome_iff_ne_none.2 (randomOracle_grows _ c z hz).2
  have hXm : prims.setupCell X ≠ prims.setupCell markCell :=
    fun e => hX.ne_mark (prims.setupCell_injective e)
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  · exact deriveStep_other prims D X hX (.inl (.inl (.inl u))) (fun q e => by cases e)
      (fun q e => by cases e) (fun h => h) s₂.2.2 s₁ s₂ hsync
      (partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e) s₂)
  · by_cases hqX : q = prims.setupCell X
    · subst hqX
      refine named fun b hb => ?_
      rw [partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e),
        loggedWorld_countedHash] at hb
      simp only [support_map, Set.mem_image] at hb
      obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hb
      exact Or.inl (hcell _ w' hw')
    · exact deriveStep_other prims D X hX (.inl (.inl (.inr (.inl q)))) (fun q e => by cases e)
        (fun q' e => by cases e; exact hqX) (fun h => hqX h) s₂.2.2 s₁ s₂ hsync
        (partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e) s₂)
  · exact deriveStep_other prims D X hX (.inl (.inl (.inr (.inr x)))) (fun q e => by cases e)
      (fun q e => by cases e) (fun h => h) s₂.2.2 s₁ s₂ hsync
      (partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e) s₂)
  · by_cases hqX : q = prims.setupCell X
    · refine named fun b hb => ?_
      rw [partsWorld_program] at hb
      simp only [support_map, Set.mem_image] at hb
      obtain ⟨w, _, rfl⟩ := hb
      exact Or.inr (by simp [hqX])
    · exact deriveStep_other prims D X hX (.inl (.inr ⟨.inl q, v⟩)) (fun q e => by cases e)
        (fun q' e => by cases e; exact hqX) (fun h => hqX h) (s₂.2.2 ++ [.inl q]) s₁ s₂ hsync
        (partsWorld_program prims D ⟨.inl q, v⟩ s₂)
  · exact deriveStep_other prims D X hX (.inl (.inr ⟨.inr x, v⟩)) (fun q e => by cases e)
      (fun q e => by cases e) (fun h => h) (s₂.2.2 ++ [.inr x]) s₁ s₂ hsync
      (partsWorld_program prims D ⟨.inr x, v⟩ s₂)
  · exact deriveStep_other prims D X hX (.inr (.inl u)) (fun q e => by cases e)
      (fun q e => by cases e) (fun h => h) s₂.2.2 s₁ s₂ hsync
      (partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e) s₂)
  · by_cases hpair : PairCell prims D q
    · have hqm : q ≠ prims.setupCell markCell := by
        obtain ⟨i, j, r, -, -, rfl⟩ := hpair
        intro e
        have := prims.setupCell_injective e
        simp [markCell] at this
      rw [markWorld_free prims D X q hqm, pairWorld_private prims D hpair,
        partsWorld_private prims D (Or.inr hpair)]
      exact deriveStep_private prims X q hqm s₁ s₂ hsync
    by_cases hqm : q = prims.setupCell markCell
    · subst hqm
      rw [markWorld_mark, pairWorld_shared prims D hX.not_pair, loggedWorld_freeHash,
        prims.hashAnswer_setupCell X, Functor.map_map, Functor.map_map,
        partsWorld_private prims D (Or.inl rfl)]
      exact deriveStep_mark prims X s₁ s₂ hsync
    have hpriv : ¬ PrivateCell prims D q := by
      rintro (h | ⟨i, j, r, hi, hj, h⟩)
      · exact hqm h
      · exact hpair ⟨i, j, r, hi, hj, h⟩
    by_cases hqX : q = prims.setupCell X
    · subst hqX
      refine named fun b hb => ?_
      rw [partsWorld_shared prims D hpriv, loggedWorld_freeHash] at hb
      simp only [support_map, Set.mem_image] at hb
      obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hb
      exact Or.inl (hcell _ w' hw')
    · exact deriveStep_frame prims D X hX.not_stream _ s₁ s₂ hsync
        (fun q' e => by cases e; exact hqX) s₂.2.2
        (by rw [markWorld_free prims D X q hqm, pairWorld_shared prims D hpair])
        (partsWorld_shared prims D hpriv s₂)
  · exact deriveStep_other prims D X hX (.inr (.inr (.inr x))) (fun q e => by cases e)
      (fun q e => by cases e) (fun h => h) s₂.2.2 s₁ s₂ hsync
      (partsWorld_other prims D _ (fun q e => by cases e) (fun p e => by cases e) s₂)

/-- On one program, a raised flag of `markWorld` has at most the probability that `partsWorld`
names the cell of `X`. The bound holds from each world state, with the flag up when the cell of
`X` has a value at the start. -/
theorem markWorld_le {α : Type} (hX : CellFacts prims D X) (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (w : LogState hs C) :
    Pr{let z ← (simulateQ (markWorld prims D X) oa).run
        (w, ∅, (w.1.1 (prims.setupCell X)).isSome)}[z.2.2.2 = true] ≤
      Pr{let z ← (simulateQ (partsWorld prims D) oa).run (w, ∅, [])}[NamedAt prims X z.2] := by
  have hstart : (fun (_ : PairState hs C) => False) (w, ∅, (w.1.1 (prims.setupCell X)).isSome) ∨
      NamedAt prims X ((w, ∅, []) : PartsState hs C) ∨
      DeriveSync prims X (w, ∅, (w.1.1 (prims.setupCell X)).isSome) (w, ∅, []) := by
    cases h : (w.1.1 (prims.setupCell X)).isSome
    · refine Or.inr (Or.inr ⟨rfl, ?_, fun _ _ => rfl⟩)
      have hn : w.1.1 (prims.setupCell X) = none := Option.not_isSome_iff_eq_none.1 (by simp [h])
      obtain ⟨⟨c, hc⟩, log⟩ := w
      simp only [putLog, QueryCache.empty_apply, Option.map_none] at hn ⊢
      rw [putAt_of_none prims X hn]
    · exact Or.inr (Or.inl (Or.inl h))
  have coupled := relTriple_simulateQ_until (markWorld prims D X) (partsWorld prims D)
    (fun _ => False) (NamedAt prims X) (DeriveSync prims X) (fun _ _ h => h.elim)
    (namedAt_sticky prims D X) (fun t s₁ s₂ hsync _ hb => deriveStep prims D X hX t s₁ s₂ hsync hb)
    oa _ _ hstart
  refine prEvent_le_of_relTriple coupled fun a b hR ha => ?_
  rcases hR with h | h | ⟨-, hsync⟩
  · exact h.elim
  · exact h
  · rw [hsync.1] at ha
    exact absurd ha (by simp)

end Coupling

/-! ## The derive side -/

section Glue

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem cellFacts_hiddenInput (D : C.Coalition) (parts : C.Party → Parts C) (T : C.Term) :
    CellFacts prims D (hiddenInput parts T) where
  ne_mark h := by
    simp only [hiddenInput, markCell, SetupQuery.derive.injEq, true_and, List.map_eq_nil_iff] at h
    exact holdersList_ne_nil T h
  not_pair := fun ⟨_, _, _, _, _, h⟩ => by
    have := prims.setupCell_injective h
    cases this
  not_stream _ h := by cases h

omit [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem mem_partsNamed (T : C.Term) (δ : {k // k ∈ C.holders T} → Seed) (parts : C.Party → Parts C)
    (s : PartsState hs C) :
    δ ∈ partsNamed prims T parts s ↔ NamedAt prims (hiddenInput (shiftBy T δ parts) T) s := by
  simp only [partsNamed, Finset.mem_filter, Finset.mem_univ, true_and, NamedAt]

omit [Fintype E] [DecidableEq E] in
/-- The proof of `DeriveSide`. -/
theorem deriveSide : DeriveSide prims K circuits settings runLimit := by
  intro D A T δ hT
  unfold pairRun partsRef
  rw [DkgSecurityProof.prEvent_bind_wp, DkgSecurityProof.prEvent_bind_wp]
  refine wp_mono _ fun x => ?_
  simp only [bind_pure_comp, prEvent_map, mem_partsNamed]
  rw [← suffixAt_markTo prims K circuits settings runLimit D A x.1 T δ hT,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl)]
  exact markWorld_le prims D _ (cellFacts_hiddenInput prims D _ T) _ x.2

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
