module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Counts
public import ThresholdLeanXmssDkg.Proofs.World.InlineGame

/-!
# The honest budgets of the classes `digest` and `copy`

`treeHonest`, `seedHonest` and `signQuiet` bound the honest calls of each class in a run of a
tree, in the seed generation and in the signing oracles.
The honest calls of a predicate on the network are at most the sum of the budgets of the honest
programs (`SetupBudgets.executePhase_boundP`), and a class is the case of the predicate
`InClass prims c`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace DigestBudgets

attribute [local instance] Classical.propDecidable

/-! ## The calls of `H` and `PRG` in a class -/

section Ro

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A computation with calls of `H` off the setup cells only makes no call in a class other than
`signing`. -/
theorem noCall_of_onlySign {c : HashClass} (hc : c ≠ .signing) {α : Type}
    {oa : OracleComp (LocalSpec hs C) α} (h : GameCount.OnlySign prims oa) :
    NoCall (InClass prims c) oa := by
  rw [noCall_iff]
  refine (isQueryBoundP_congr_pred fun _ => not_not).1 ((isQueryBoundP_zero_iff _ _).2
    (((GameCount.onlySign_iff prims _).1 h).mono fun t ht => ?_))
  rcases t with _ | t | _
  · exact ht.elim
  · rintro (⟨q, hq, -⟩ | ⟨-, -, rfl⟩)
    · exact (ht : ∀ q, prims.setupCell q ≠ t) q hq
    · exact hc rfl
  · exact ht.elim

/-- A setup hash of `real` in the world with `PRG` makes at most `n` calls in class `c`, when its
class is `c` only if `0 < n`. -/
theorem isQueryBoundP_setup (q : SetupQuery C) (oa : OracleComp (unifSpec + hs) Seed)
    (h : setupCall prims.real q = some oa) (c : HashClass) (n : ℕ)
    (hn : queryClass q = c → 0 < n) :
    IsQueryBoundP (liftStreams (C := C) oa) (InClass prims c) n := by
  rw [prims.setup_eq q oa h]
  simp only [liftStreams, simulateQ_map, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun hc => hn ((cellInClass_setupCell prims c q).1 hc)

/-- A setup hash of `real` outside class `c` makes no call in class `c`. -/
theorem noCall_setup (q : SetupQuery C) (oa : OracleComp (unifSpec + hs) Seed)
    (h : setupCall prims.real q = some oa) {c : HashClass} (hq : queryClass q ≠ c) :
    NoCall (InClass prims c) (liftStreams (C := C) oa) :=
  (noCall_iff _ _).2 (isQueryBoundP_setup prims q oa h c 0 fun h' => absurd h' hq)

/-- A call of `PRG` makes no call in a class other than `stream`. -/
theorem noCall_prgQuery {c : HashClass} (hc : c ≠ .stream) (x : PrgInput C) :
    NoCall (InClass prims c) (prgQuery (hs := hs) x) :=
  noCall_query _ _ fun h => hc h

end Ro

/-! ## The signing oracles -/

section Sign

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The answer of an honest operator calls `H` only off the setup cells. -/
theorem onlySign_heldAnswer (D : C.Coalition) (operator : OperatorState C) (log : SignLog C)
    (request : Tsig.Request C) :
    GameCount.OnlySign prims (heldAnswer prims.hash.toHash D operator log request) := by
  have hL := GameCount.lanesAgree_signLanes prims
  rw [GameCount.onlySign_iff, ← heldAnswer_withLanes hL, ← GameCount.mapHash_onlyHash,
    ← heldAnswer_map_monad (m := GameCount.Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact GameCount.allQueries_onlyVal _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The answers of the honest operators to the signing requests on the free copy make no call of
`Adds prims c` for a class other than `signing`. -/
theorem signQuiet {c : HashClass} (hc : c ≠ .signing) : FirstCounts.SignQuiet prims c :=
  fun D operator log request =>
    FirstCounts.free_noAdds prims hc (onlySign_heldAnswer prims D operator log request)

end Sign

end DigestBudgets

namespace SetupBudgets

attribute [local instance] Classical.propDecidable

section Network

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  (p : (LocalSpec hs C).Domain → Prop)

/-- A local call of an operator that satisfies `p`. -/
def PartyP : (PartySpec (RoSpec hs C) C E RealSpec).Domain → Prop
  | .inl (.inl t) => p t
  | _ => False

/-- An honest call that satisfies `p`, namely a call on the free copy. -/
def HonestP : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr t => p t
  | _ => False

/-- The budget of `p` of the continuation of a stopped program. -/
def StepBoundP {α : Type} (st : Step (RoSpec hs C) C E RealSpec α) (n : ℕ) : Prop :=
  match st with
  | .done _ => True
  | .wait _ k => ∀ inbox, IsQueryBoundP (k inbox) (PartyP (C := C) (E := E) p) n
  | .call _ k => ∀ out, IsQueryBoundP (k out) (PartyP (C := C) (E := E) p) n

/-- The adversary role makes no honest call. -/
theorem honestP_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (worldRoles.adversary oa) (HonestP p) 0 := by
  suffices h : ∀ n, IsQueryBoundP (worldRoles.adversary oa) (HonestP p) n from h 0
  induction oa using OracleComp.inductionOn with
  | pure a => intro n; trivial
  | query_bind t k ih =>
    intro n
    have e : worldRoles.adversary (liftM (OracleSpec.query t) >>= k) =
        worldRoles.adversary (OracleComp.lift (OracleSpec.query t)) >>= fun u =>
            worldRoles.adversary (k u) := by
      simp only [worldRoles, ofLocal, counted, simulateQ_bind]
    rw [e, adversary_query]
    exact ⟨Or.inl not_false, fun u => ih u _⟩

/-- Advancing an honest operator on the free copy spends its budget of `p` and leaves the rest for
its continuation. -/
theorem free_advance_bindP {α β : Type} (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec)
    (Option α))
    (k : Step (RoSpec hs C) C E RealSpec α → OracleComp (WorldSpec (RoSpec hs C)) β) (extra : ℕ) :
    ∀ n, IsQueryBoundP oa (PartyP p) n →
      (∀ st b, b ≤ n → StepBoundP p st b → IsQueryBoundP (k st) (HonestP p) (extra + b)) →
      IsQueryBoundP (free (advance oa) >>= k) (HonestP p) (extra + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ hk
    rw [advance_pure, free_pure, pure_bind]
    exact hk _ n le_rfl trivial
  | query_bind t f ih =>
    intro n h hk
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (q | outbox) | input
    · have e : free (advance (liftM (OracleSpec.query (spec := PartySpec
        (RoSpec hs C) C E RealSpec) (.inl (.inl q))) >>= f)) =
          (liftM ((WorldSpec (RoSpec hs C)).query (.inr q)) : OracleComp (WorldSpec
              (RoSpec hs C)) _) >>= fun u => free (advance (f u)) := by
        change free (advance (OracleComp.lift (OracleSpec.query (spec := PartySpec
            (RoSpec hs C) C E RealSpec)
          (Sum.inl (Sum.inl q))) >>= f)) = _
        rw [advance_query_bind, free_bind]
        rfl
      rw [e, bind_assoc, isQueryBoundP_query_bind_iff]
      by_cases hq : p q
      · have hn : 0 < n := h.1.resolve_left (not_not.2 hq)
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        have hu := ih u (n - 1) (by
          have hq' : PartyP (E := E) p (Sum.inl (Sum.inl q)) := hq
          simpa only [hq', ↓reduceIte] using h.2 u)
          (fun st b hb hs => hk st b (by omega) hs)
        simp only [HonestP, hq, ↓reduceIte]
        exact hu.mono (by omega)
      · refine ⟨Or.inl hq, fun u => ?_⟩
        simp only [HonestP, hq, ↓reduceIte]
        exact ih u n (by
          have hq' : ¬ PartyP (E := E) p (Sum.inl (Sum.inl q)) := hq
          simpa only [hq', ↓reduceIte] using h.2 u) hk
    · change IsQueryBoundP (free (pure (Step.wait outbox f)) >>= k) (HonestP p) (extra + n)
      rw [free_pure, pure_bind]
      exact hk _ n le_rfl fun inbox => by
        have ho : ¬ PartyP p (Sum.inl (Sum.inr outbox)) := not_false
        simpa only [ho, ↓reduceIte] using h.2 inbox
    · exact input.elim

/-- Advancing the honest operators one after another spends the budget of each. -/
theorem sequenceFin_free_advance_bindP {α β : Type} : ∀ {N : ℕ}
    (oa : Fin N → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option α)) (budget : Fin N → ℕ)
    (_ : ∀ i, IsQueryBoundP (oa i) (PartyP p) (budget i))
    (k : (Fin N → Step (RoSpec hs C) C E RealSpec α) → OracleComp (WorldSpec (RoSpec hs C)) β)
        (extra : ℕ),
    (∀ st (b : Fin N → ℕ), (∀ i, b i ≤ budget i) → (∀ i, StepBoundP p (st i) (b i)) →
      IsQueryBoundP (k st) (HonestP p) (extra + ∑ i, b i)) →
    IsQueryBoundP ((OverPermutation.sequenceFin fun i => free (advance (oa i))) >>= k) (HonestP p)
      (extra + ∑ i, budget i)
  | 0, _, _, _, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, pure_bind, Fin.sum_univ_zero, Nat.add_zero]
    simpa using hk Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | N + 1, oa, budget, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [Fin.sum_univ_succ]
    have he : extra + (budget 0 + ∑ i : Fin N, budget i.succ) =
        (extra + ∑ i : Fin N, budget i.succ) + budget 0 := by omega
    rw [he]
    refine free_advance_bindP p (oa 0) _ _ (budget 0) (h 0) (fun st0 b0 hb0 hs0 => ?_)
    have he' : (extra + ∑ i : Fin N, budget i.succ) + b0 =
        (extra + b0) + ∑ i : Fin N, budget i.succ := by omega
    rw [he']
    refine sequenceFin_free_advance_bindP (fun i : Fin N => oa i.succ) (fun i => budget i.succ)
      (fun i => h i.succ) (fun st => k (Fin.cases st0 st)) (extra + b0) (fun st b hb hs => ?_)
    have hp := hk (Fin.cases st0 st) (Fin.cases b0 b)
      (fun i => Fin.cases hb0 hb i) (fun i => Fin.cases hs0 hs i)
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hp

variable (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)

theorem roundResume_boundP {α : Type} (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (budget : C.Party → ℕ)
    (h : ∀ j, StepBoundP p (steps j) (budget j)) (j : C.Party) :
    IsQueryBoundP (roundResume D sent steps j) (PartyP p) (budget j) := by
  have hj := h j
  unfold roundResume
  cases hs : steps j with
  | done out => exact isQueryBoundP_pure _ _ _
  | call input k => exact isQueryBoundP_pure _ _ _
  | wait out k =>
    dsimp only
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · simp only [StepBoundP, hs] at hj
      exact hj _

/-- One round on the real network spends the budgets of the honest operators. -/
theorem stepRound_bind_boundP {α β : Type} (state : A.State) (steps : C.Party → Step
    (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (h : ∀ j, StepBoundP p (steps j) (budget j))
    (k : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option
        (Msg E))) →
      OracleComp (WorldSpec (RoSpec hs C)) β) (extra : ℕ)
    (hk : ∀ st (b : C.Party → ℕ), (∀ j, b j ≤ budget j) → (∀ j, StepBoundP p (st.2.1 j) (b j)) →
      IsQueryBoundP (k st) (HonestP p) (extra + ∑ j, b j)) :
    IsQueryBoundP (stepRound worldRoles D A state steps >>= k) (HonestP p)
      (extra + ∑ j, budget j) := by
  unfold stepRound
  simp only [bind_assoc, pure_bind]
  apply (isQueryBoundP_bind (n := 0) (m := extra + ∑ j, budget j) (honestP_adversary p _)
    (fun result _ => ?_)).mono (by omega)
  have he : (fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          worldRoles.honest (advance (resume fun k => if k ∈ D.1 then result.2 k j else
              (steps k).delivered j))
      | .call _ _ => pure (Step.done none)) = fun j =>
          free (advance (roundResume D result.2 steps j)) := by
    funext j
    cases hs : steps j with
    | done out => simp only [roundResume, hs, advance_pure, free_pure]
    | call input k => simp only [roundResume, hs, advance_pure, free_pure]
    | wait out k =>
      simp only [roundResume, hs]
      split_ifs
      · simp only [advance_pure, free_pure]
      · rfl
  have hseq := sequenceFin_free_advance_bindP p
    (fun j => roundResume D result.2 steps j) budget (roundResume_boundP p D result.2 steps budget
        h)
    (fun st => k (result.1, st, result.2)) extra
    (fun st b hb hs => hk (result.1, st, result.2) b hb hs)
  convert (congrArg (fun f : C.Party → OracleComp (WorldSpec (RoSpec hs C)) (Step
      (RoSpec hs C) C E RealSpec α) =>
    IsQueryBoundP (OverPermutation.sequenceFin f >>= fun st => k (result.1, st, result.2))
      (HonestP p) (extra + ∑ j, budget j)) he).mpr hseq using 1
  congr 2
  funext j
  cases steps j <;> rfl

/-- The rounds on the real network spend the budgets of the honest operators. -/
theorem executeRounds_boundP {α : Type} :
    ∀ fuel state (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (budget : C.Party → ℕ),
      (∀ j, StepBoundP p (steps j) (budget j)) →
      IsQueryBoundP (executeRounds worldRoles D A fuel state steps)
          (HonestP p) (∑ j, budget j)
  | 0, state, steps, budget, h => isQueryBoundP_pure _ _ _
  | fuel + 1, state, steps, budget, h => by
    unfold executeRounds
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · refine (stepRound_bind_boundP p D A state steps budget h _ 0 ?_).mono (by omega)
      intro st b hb hs
      exact (executeRounds_boundP fuel st.1 st.2.1 b hs).mono (by omega)

/-- A phase on the real network makes at most the sum of the budgets of `p` of the honest programs
of honest calls of `p`. -/
theorem executePhase_boundP {α : Type} (fuel : ℕ) (state : A.State) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (hp : ∀ j, j ∉ D.1 → IsQueryBoundP (program j).run (PartyP p)
        (budget j)) :
    IsQueryBoundP (executePhase worldRoles D A fuel state program)
        (HonestP p) (∑ j, budget j) := by
  unfold executePhase startSteps
  have he : (fun i => if i ∈ D.1 then pure (Step.done none) else worldRoles.honest (advance
      (program i).run)) =
      fun i => free (advance (if i ∈ D.1 then pure none else (program i).run)) := by
    funext i
    split_ifs
    · simp only [advance_pure, free_pure]
    · rfl
  change IsQueryBoundP ((OverPermutation.sequenceFin _) >>= _) _ _
  rw [he]
  refine (sequenceFin_free_advance_bindP p _ budget ?_ _ 0 ?_).mono (Nat.zero_add _).le
  · intro j
    split_ifs with hj
    · exact isQueryBoundP_pure _ _ _
    · exact hp j hj
  · intro st b hb hs
    exact (executeRounds_boundP p D A fuel state st b hs).mono (Nat.zero_add _).ge

end Network

/-! ## The calls of a predicate of one operator -/

section Party

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  (p : (LocalSpec hs C).Domain → Prop)

/-- An operator program makes at most `n` local calls of `p` on each path. -/
def PBound {α : Type} (prog : PartyM (RoSpec hs C) C E RealSpec α) (n : ℕ) : Prop :=
  IsQueryBoundP prog.run (PartyP p) n

/-- A program on a state makes at most `n` local calls of `p` from each state. -/
def PState {σ α : Type} (prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) (n : ℕ) : Prop :=
  ∀ s, PBound p (prog.run s) n

variable {p}

theorem PBound.mono {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α} {n m : ℕ}
    (h : PBound p prog n) (hnm : n ≤ m) :
    PBound p prog m :=
  IsQueryBoundP.mono h hnm

theorem PBound.pure {α : Type} (a : α) : PBound p (pure a : PartyM
    (RoSpec hs C) C E RealSpec α) 0 :=
  isQueryBoundP_pure _ _ _

theorem PBound.bind {α β : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} {n m : ℕ}
    (h : PBound p prog n) (hf : ∀ a, PBound p (f a) m) : PBound p (prog >>= f) (n + m) := by
  unfold PBound
  simp only [OptionT.run_bind]
  apply isQueryBoundP_bind h
  intro a _
  cases a with
  | none => exact isQueryBoundP_pure _ _ _
  | some a => exact hf a

theorem PBound.localStep {α : Type} {oa : OracleComp (LocalSpec hs C) α} {n : ℕ}
    (h : IsQueryBoundP oa p n) :
    PBound p (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) n := by
  unfold PBound Dkg.localStep
  rw [OptionT.run_lift]
  refine (isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono
    (Nat.add_zero _).le
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind]
    by_cases ht : p t
    · have hn : 0 < n := h.1.resolve_left (not_not.2 ht)
      refine (isQueryBoundP_bind (n := 1) (m := n - 1) ?_ fun u _ => ih u ?_).mono (by omega)
      · rcases t with _ | _ | _ <;> exact ⟨Or.inr Nat.one_pos, fun _ => trivial⟩
      · simpa [ht] using h.2 u
    · refine (isQueryBoundP_bind (n := 0) (m := n) ?_ fun u _ => ih u ?_).mono (by omega)
      · rcases t with _ | _ | _ <;> exact ⟨Or.inl ht, fun _ => trivial⟩
      · simpa [ht] using h.2 u

theorem PState.mono {σ α : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α} {n m : ℕ}
    (h : PState p prog n)
    (hnm : n ≤ m) : PState p prog m := fun s => (h s).mono hnm

theorem PState.pure {σ α : Type} (a : α) : PState p (pure a : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) 0 :=
  fun _ => PBound.pure _

theorem PState.bind {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n m : ℕ} (h : PState p prog n)
        (hf : ∀ a, PState p (f a) m) :
    PState p (prog >>= f) (n + m) := fun s =>
  PBound.bind (h s) fun a => hf a.1 a.2

theorem PState.lift {σ α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α} {n : ℕ}
    (h : PBound p prog n) :
    PState p (StateT.lift prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) n := fun s => by
  change PBound p (prog >>= fun a => Pure.pure (a, s)) n
  simpa using PBound.bind h fun a => PBound.pure (p := p) (a, s)

theorem PState.bind_zero {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} (h : PState p prog 0)
        (hf : ∀ a, PState p (f a) 0) :
    PState p (prog >>= f) 0 :=
  PState.bind h hf

theorem PState.foldlM {σ α γ : Type} (f : α → γ → StateT σ (PartyM (RoSpec hs C) C E RealSpec) α)
    (hf : ∀ a g, PState p (f a g) 0) : ∀ (xs : List γ) (a : α), PState p (xs.foldlM f a) 0
  | [], a => by simpa using PState.pure (p := p) (σ := σ) a
  | g :: xs, a => by
    rw [List.foldlM_cons]
    exact (hf a g).bind_zero fun a' => PState.foldlM f hf xs a'

/-- A class bound gives the bound of a predicate that implies the class. -/
theorem PBound.of_class (prims : Primitives hs C) {c : HashClass}
    (hp : ∀ t, p t → InClass prims c t) {α : Type}
    {prog : PartyM (RoSpec hs C) C E RealSpec α}
    {n : ℕ} (h : PBound (InClass prims c) prog n) : PBound p prog n :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with (t | _) | _
    · exact hp t ht
    · exact ht.elim
    · exact ht.elim) h

theorem PState.of_class (prims : Primitives hs C) {c : HashClass}
    (hp : ∀ t, p t → InClass prims c t) {σ α : Type}
    {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α} {n : ℕ} (h : PState
        (InClass prims c) prog n) : PState p prog n :=
  fun s => PBound.of_class prims hp (h s)

end Party

end SetupBudgets

namespace DigestBudgets

attribute [local instance] Classical.propDecidable

/-! ## The honest calls of a class on the network -/

section Network

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)
  (c : HashClass)

/-- A local call of an operator in class `c`. -/
def PartyIn : (PartySpec (RoSpec hs C) C E RealSpec).Domain → Prop
  | .inl (.inl t) => InClass prims c t
  | _ => False

/-- The adversary role makes no honest call. -/
theorem honestIn_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (worldRoles.adversary oa) (HonestIn prims c) 0 :=
  SetupBudgets.honestP_adversary (InClass prims c) oa

variable (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)

/-- A phase on the real network makes at most the sum of the budgets of class `c` of the honest
programs of honest calls in class `c`. -/
theorem executePhase_bound {α : Type} (fuel : ℕ) (state : A.State) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (hp : ∀ j, j ∉ D.1 → IsQueryBoundP (program j).run (PartyIn prims c)
        (budget j)) :
    IsQueryBoundP (executePhase worldRoles D A fuel state program)
        (HonestIn prims c) (∑ j, budget j) :=
  SetupBudgets.executePhase_boundP (InClass prims c) D A fuel state program budget hp

/-- A real execution makes at most the sum of the budgets of class `c` of the honest programs of
honest calls in class `c`. -/
theorem realExecution_bound {I O : Type} (fuel : ℕ)
    (program : C.Party → I → PartyM (RoSpec hs C) C E RealSpec O) (x : C.Party → I)
    (budget : C.Party → ℕ)
    (hp : ∀ j, j ∉ D.1 → IsQueryBoundP (program j (x j)).run (PartyIn prims c) (budget j)) :
    IsQueryBoundP (realExecution D A fuel program x) (HonestIn prims c)
        (∑ j, budget j) := by
  unfold realExecution
  exact (isQueryBoundP_bind (m := ∑ j, budget j) (honestIn_adversary prims c _) fun state _ =>
    executePhase_bound prims c D A fuel state _ budget hp).mono (by omega)

end Network

/-! ## The calls of a class of one operator -/

section Party

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)
  (c : HashClass)

/-- A private sample makes no call in a class. -/
theorem liftComp_prob_bound {α : Type} (p : ProbComp α) :
    IsQueryBoundP (liftComp p (LocalSpec hs C)) (InClass prims c) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C) =
        (liftM ((LocalSpec hs C).query (.inl t)) : OracleComp (LocalSpec hs C) _) >>= fun u =>
          liftComp (k u) (LocalSpec hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    have ht : ¬ InClass prims (C := C) c (Sum.inl t) := fun h => h.elim
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl ht, fun u => by
      simpa only [ht, ↓reduceIte] using ih u⟩

/-- An operator program makes at most `n` local calls in class `c` on each path. -/
def ClassBound {α : Type} (p : PartyM (RoSpec hs C) C E RealSpec α) (n : ℕ) : Prop :=
  IsQueryBoundP p.run (PartyIn prims c) n

/-- A program on a state makes at most `n` local calls in class `c` from each state. -/
def StateBound {σ α : Type} (p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) (n : ℕ) : Prop :=
  ∀ s, ClassBound prims c (p.run s) n

variable {prims} {c}

theorem ClassBound.mono {α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} {n m : ℕ}
    (h : ClassBound prims c p n) (hnm : n ≤ m) :
    ClassBound prims c p m :=
  IsQueryBoundP.mono h hnm

theorem ClassBound.pure {α : Type} (a : α) : ClassBound prims c (pure a : PartyM
    (RoSpec hs C) C E RealSpec α) 0 :=
  isQueryBoundP_pure _ _ _

theorem ClassBound.failure {α : Type} : ClassBound prims c (failure : PartyM
    (RoSpec hs C) C E RealSpec α) 0 :=
  isQueryBoundP_pure _ _ _

theorem ClassBound.bind {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} {n m : ℕ}
    (h : ClassBound prims c p n) (hf : ∀ a, ClassBound prims c (f a) m) :
    ClassBound prims c (p >>= f) (n + m) :=
  SetupBudgets.PBound.bind h hf

theorem ClassBound.localStep {α : Type} {oa : OracleComp (LocalSpec hs C) α} {n : ℕ}
    (h : IsQueryBoundP oa (InClass prims c) n) :
    ClassBound prims c (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) n :=
  SetupBudgets.PBound.localStep h

theorem ClassBound.localStep_zero {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : NoCall (InClass prims c) oa) :
    ClassBound prims c (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) 0 :=
  ClassBound.localStep ((noCall_iff _ _).1 h)

theorem ClassBound.require (p : Prop) : ClassBound prims c (Dkg.require p : PartyM
    (RoSpec hs C) C E RealSpec Unit) 0 := by
  unfold Dkg.require
  split_ifs
  · exact ClassBound.pure ()
  · exact ClassBound.failure

theorem ClassBound.exchange (outbox : Mail C E) :
    ClassBound prims c (Dkg.exchange outbox : PartyM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold Dkg.exchange ClassBound
  simp only [OptionT.run_bind, OptionT.run_lift]
  refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun a _ => ?_).mono (Nat.add_zero _).le
  · simp only [bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun h => h.elim
  · rcases a with _ | inbox
    · exact isQueryBoundP_pure _ _ _
    · dsimp only [Option.elim]
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _

theorem StateBound.mono {σ α : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {n m : ℕ} (h : StateBound prims c p n)
    (hnm : n ≤ m) : StateBound prims c p m := fun s => (h s).mono hnm

theorem StateBound.pure {σ α : Type} (a : α) : StateBound prims c (pure a : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) 0 :=
  fun _ => ClassBound.pure _

theorem StateBound.bind {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n m : ℕ}
    (h : StateBound prims c p n) (hf : ∀ a, StateBound prims c (f a) m) :
    StateBound prims c (p >>= f) (n + m) := fun s =>
  ClassBound.bind (h s) fun a => hf a.1 a.2

theorem StateBound.lift {σ α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} {n : ℕ}
    (h : ClassBound prims c p n) :
    StateBound prims c (StateT.lift p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) n :=
  SetupBudgets.PState.lift h

theorem StateBound.get {σ : Type} : StateBound prims c (get : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) σ) 0 :=
  fun _ => ClassBound.pure _

theorem StateBound.set {σ : Type} (s : σ) : StateBound prims c (set s : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) PUnit) 0 :=
  fun _ => ClassBound.pure _

theorem StateBound.modify {σ : Type} (f : σ → σ) : StateBound prims c (modify f : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) PUnit) 0 :=
  fun _ => ClassBound.pure _

theorem StateBound.modifyGet {σ α : Type} (f : σ → α × σ) :
    StateBound prims c (modifyGet f : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) 0 :=
  fun _ => ClassBound.pure _

theorem StateBound.foldlM {σ α γ : Type} (f : α → γ → StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) (n : ℕ)
    (hf : ∀ a g, StateBound prims c (f a g) n) : ∀ (xs : List γ) (a : α),
      StateBound prims c (xs.foldlM f a) (xs.length * n)
  | [], a => by simpa using StateBound.pure (prims := prims) (c := c) (σ := σ) a
  | g :: xs, a => by
    rw [List.foldlM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using (hf a g).bind fun a' => StateBound.foldlM f n hf xs a'

theorem StateBound.mapM {σ α β : Type} (f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β)
    (n : ℕ)
    (hf : ∀ a, StateBound prims c (f a) n) : ∀ xs : List α,
      StateBound prims c (xs.mapM f) (xs.length * n)
  | [] => by simpa using StateBound.pure (prims := prims) (c := c) (σ := σ) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a).bind fun b => (StateBound.mapM f n hf xs).bind fun bs =>
        StateBound.pure (prims := prims) (c := c) (b :: bs)

theorem ClassBound.mapM {α β : Type} (f : α → PartyM (RoSpec hs C) C E RealSpec β) (n : ℕ)
    (hf : ∀ a, ClassBound prims c (f a) n) : ∀ xs : List α,
      ClassBound prims c (xs.mapM f) (xs.length * n)
  | [] => by simpa using ClassBound.pure (prims := prims) (c := c) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a).bind fun b => (ClassBound.mapM f n hf xs).bind fun bs =>
        ClassBound.pure (prims := prims) (c := c) (b :: bs)

end Party

/-! ## The setups -/

section Setup

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)
  {c : HashClass}

/-- `deriveKeys` makes no call outside the class of `phase`. -/
theorem noCall_deriveKeys {phase : Phase} (hc : c ≠ phaseClass phase) (i : C.Party)
    (view : C.Party → Parts C) :
    NoCall (InClass prims c) (deriveKeys prims.hash phase i view) := by
  have hd : ∀ kind parts, NoCall (InClass prims c) (prims.hash.derive phase kind parts) :=
    fun kind parts => noCall_setup prims (.derive phase kind parts) _ rfl (Ne.symm hc)
  unfold deriveKeys
  dsimp only
  split_ifs <;> refine noCall_bind _ ?_ fun _ => noCall_bind _
      (noCall_mapM _ _ _ fun T => ?_) fun _ =>
    noCall_bind _ (noCall_mapM _ _ _ fun j => ?_) fun _ => noCall_pure _ _
  all_goals first
    | exact noCall_pure _ _
    | exact hd _ _
    | (split_ifs
       · exact hd _ _
       · exact noCall_pure _ _)
    | (split
       · exact noCall_pure _ _
       · exact hd _ _)

/-- A setup with commit, reveal and echo makes no call outside the class of `phase`. -/
theorem commitRevealEcho_bound {phase : Phase} (hc : c ≠ phaseClass phase) (i : C.Party)
    (own : Parts C) :
    ClassBound prims c (commitRevealEcho prims.hash phase i own :
      PartyM (RoSpec hs C) C E RealSpec _) 0 := by
  have hcommit : ∀ i j reveal, NoCall (InClass prims c) (prims.hash.commit phase i j reveal) :=
    fun i j reveal => noCall_setup prims (.commit phase i j reveal) _ rfl (Ne.symm hc)
  have hshared : ∀ keys, NoCall (InClass prims c) (prims.hash.sharedKeys phase keys) :=
    fun keys => noCall_setup prims (.sharedKeys phase keys) _ rfl (Ne.symm hc)
  unfold commitRevealEcho
  refine ClassBound.bind (n := 0) (m := 0)
    (ClassBound.localStep_zero (noCall_mapM _ _ _ fun j => hcommit _ _ _)) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.exchange _) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.exchange _) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0)
    (ClassBound.localStep_zero (noCall_mapM _ _ _ fun j => hcommit _ _ _)) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.require _) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.localStep_zero
      (noCall_deriveKeys prims hc _ _)) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0)
    (ClassBound.localStep_zero (noCall_mapM _ _ _ fun j => hshared _)) fun _ => ?_
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.exchange _) fun _ => ?_
  exact ClassBound.bind (n := 0) (m := 0) (ClassBound.require _) fun _ => ClassBound.pure _

theorem seedGen_bound (hc : c ≠ .seedGen) (i : C.Party) : ClassBound prims c (seedGen prims.hash i :
    PartyM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold seedGen seedGenWith
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.localStep
      (liftComp_prob_bound prims c _)) fun _ => ?_
  exact ClassBound.bind (n := 0) (m := 0) (commitRevealEcho_bound prims (phase := .seedGen) hc _ _)
    fun _ => ClassBound.pure _

theorem prssSetup_bound (hc : c ≠ .prssSetup) (i : C.Party) :
    ClassBound prims c (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold prssSetup prssSetupWith
  refine ClassBound.bind (n := 0) (m := 0) (ClassBound.localStep
      (liftComp_prob_bound prims c _)) fun _ => ?_
  exact ClassBound.bind (n := 0) (m := 0) (commitRevealEcho_bound prims (phase := .prss) hc _ _)
    fun _ => ClassBound.pure _

/-- The seed generation on the network makes no honest call outside the class `seedGen`. -/
theorem seedHonest (hc : c ≠ .seedGen) : FirstCounts.SeedHonest prims (E := E) c 0 := by
  intro D net
  rw [GameCount.bound_iff]
  have h := realExecution_bound prims c D net setupRounds
    (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
    (fun _ => ()) (fun _ => 0)
    fun j _ => seedGen_bound prims hc j
  simpa using h

end Setup

/-! ## The building blocks of a batch -/

section Blocks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {c : HashClass}
  (prims : Primitives hs C)

/-- The hash calls of `prims` with the lanes hash `signLanes`, which equals the lanes hash of
`prims` on each array of the scheme. -/
abbrev signHash : Hash C (OracleComp (LocalSpec hs C)) :=
  prims.hash.withLanes (GameCount.signLanes prims)

theorem ClassBound.bind_zero {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β}
    (h : ClassBound prims c p 0) (hf : ∀ a, ClassBound prims c (f a) 0) :
    ClassBound prims c (p >>= f) 0 :=
  ClassBound.bind h hf

theorem StateBound.bind_zero {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} (h : StateBound prims c p 0)
        (hf : ∀ a, StateBound prims c (f a) 0) :
    StateBound prims c (p >>= f) 0 :=
  StateBound.bind h hf

theorem StateBound.lift_zero {σ α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    (h : ClassBound prims c p 0) :
    StateBound prims c (StateT.lift p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) 0 :=
  StateBound.lift h

theorem StateBound.zero_bind {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n : ℕ} (h : StateBound prims c p 0)
        (hf : ∀ a, StateBound prims c (f a) n) :
    StateBound prims c (p >>= f) n :=
  (StateBound.bind h hf).mono (Nat.zero_add _).le

theorem StateBound.bind_zero' {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n : ℕ} (h : StateBound prims c p n)
        (hf : ∀ a, StateBound prims c (f a) 0) :
    StateBound prims c (p >>= f) n :=
  (StateBound.bind h hf).mono (Nat.add_zero _).le

/-- The calls of `PRG` are in class `stream`. -/
theorem noCall_prgBits (hc : c ≠ .stream) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    NoCall (InClass prims c) (prgBits (signHash prims) name key ρ idx count) := by
  unfold prgBits
  exact noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_prgQuery prims hc _) fun _ =>
      noCall_pure _ _

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

omit [Field E] [Algebra Bit E] in
theorem noCall_bitCodec (hc : c ≠ .stream) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    NoCall (InClass prims c) ((bitCodec (C := C) (E := E) (signHash prims)).draw name key ρ idx
      count) :=
  noCall_prgBits prims hc name key ρ idx count

theorem noCall_elementCodec (hc : c ≠ .stream) (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    NoCall (InClass prims c) ((elementCodec (signHash prims) K).draw name key ρ idx count) :=
  noCall_bind _ (noCall_prgBits prims hc _ _ _ _ _) fun _ => noCall_pure _ _

omit [Field E] [Algebra Bit E] in
theorem prssRandomness_bound {R : Type} [Zero R] (codec : Codec (RoSpec hs C) C E R)
    (hdraw : ∀ name key ρ idx count, NoCall (InClass prims c) (codec.draw name key ρ idx count))
        (idx count : ℕ) :
    StateBound prims c (prssRandomness ctx codec idx count : RunM (RoSpec hs C) C E RealSpec _)
      0 := by
  unfold prssRandomness freshLabel
  refine StateBound.bind_zero prims (StateBound.modifyGet _) fun ρ => ?_
  refine StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.localStep_zero
    (noCall_mapM _ _ _ fun T => ?_))) fun _ => ?_
  · split_ifs
    · exact hdraw _ _ _ _ _
    · exact noCall_pure _ _
  refine StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.localStep_zero
    (noCall_mapM _ _ _ fun j => ?_))) fun _ => StateBound.pure _
  split
  · exact noCall_pure _ _
  · exact hdraw _ _ _ _ _

theorem record_bound {R : Type} (codec : Codec (RoSpec hs C) C E R) (mode : ReshareMode)
    (z : Shares C R) (count : ℕ) :
    StateBound prims c (record K ctx codec mode z count : RunM (RoSpec hs C) C E RealSpec Unit)
      0 :=
  StateBound.modify _

theorem reshare_bound {R : Type} [Field R] (codec : Codec (RoSpec hs C) C E R)
    (randomness : PrssOutput C R) (v : ℕ → R)
    (count : ℕ) : StateBound prims c (reshare K ctx codec randomness v count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  rcases randomness with ⟨r, Z⟩
  unfold reshare
  exact StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.exchange _)) fun _ =>
    StateBound.bind_zero prims (record_bound prims K ctx _ _ _ _) fun _ => StateBound.pure _

theorem reshareCollector_bound (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    StateBound prims c (reshareCollector (signHash prims) K ctx randomness v count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  rcases randomness with ⟨r, Z⟩
  unfold reshareCollector
  exact StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.exchange _)) fun _ =>
    StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.exchange _)) fun _ =>
      StateBound.bind_zero prims (record_bound prims K ctx _ _ _ _) fun _ => StateBound.pure _

theorem openSh_bound (v : ℕ → E) (count : ℕ) : ClassBound prims c (openSh K ctx v count : PartyM
    (RoSpec hs C) C E RealSpec _) 0 :=
  ClassBound.bind_zero prims (ClassBound.exchange _) fun _ =>
    ClassBound.bind_zero prims (ClassBound.require _) fun _ => ClassBound.pure _

/-- The calls of the challenge search are in class `challenge`. -/
theorem noCall_findChallenge (hc : c ≠ .challenge) (key : Seed) :
    ∀ tries index, NoCall (InClass prims c) (findChallenge (signHash prims) K key tries index) := by
  intro tries
  induction tries with
  | zero => intro index; exact noCall_pure _ _
  | succ tries ih =>
    intro index
    unfold findChallenge
    refine noCall_bind _ (noCall_setup prims (.expand key index) _ rfl (Ne.symm hc)) fun r => ?_
    dsimp only
    generalize Classical.propDecidable (elementOfHash K r ≠ 0 ∧ elementOfHash K r ≠ 1) = d
    rcases d with ⟨_ | _, _⟩
    · exact ih _
    · exact noCall_pure _ _

theorem coin_bound (hc : c ≠ .stream) (count : ℕ) :
    StateBound prims c ((realCheckBuildingBlocks (signHash prims) K ctx).coin count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks coinWith
  exact StateBound.bind_zero prims (prssRandomness_bound prims ctx _
    (noCall_elementCodec prims K hc) _ _) fun _ =>
    StateBound.bind_zero prims (StateBound.lift_zero prims (openSh_bound prims K ctx _ _)) fun _ =>
      StateBound.pure _

theorem extendMult_bound (hc : c ≠ .stream) (products : List (Product C E)) :
    StateBound prims c ((realCheckBuildingBlocks (signHash prims) K ctx).extendMult products : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks
  exact StateBound.bind_zero prims (prssRandomness_bound prims ctx _
    (noCall_elementCodec prims K hc) _ _) fun _ => reshare_bound prims K ctx _ _ _ _

theorem coinKey_bound (hc : c ≠ .stream) (hc' : c ≠ .challenge) :
    StateBound prims c (coinKey (signHash prims) K (realCheckBuildingBlocks (signHash prims) K ctx) :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold coinKey
  exact StateBound.bind_zero prims StateBound.get fun _ => StateBound.bind_zero prims
      (coin_bound prims K ctx hc 2) fun _ =>
    StateBound.lift_zero prims (ClassBound.localStep_zero
      (noCall_setup prims (.coinKey _ _ _) _ rfl (Ne.symm hc')))

theorem challenge_bound (hc : c ≠ .stream) (hc' : c ≠ .challenge) :
    StateBound prims c (challenge (signHash prims) K
      (realCheckBuildingBlocks (signHash prims) K ctx) : RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold challenge
  refine StateBound.bind_zero prims (coinKey_bound prims K ctx hc hc') fun key => ?_
  refine StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.localStep_zero
    (noCall_findChallenge prims K hc' key _ _))) fun r => ?_
  split
  · exact StateBound.pure _
  · exact StateBound.lift_zero prims ClassBound.failure

theorem expand_bound (hc' : c ≠ .challenge) (key : Seed) (count : ℕ) :
    StateBound prims c (expand (signHash prims) K key count : RunM (RoSpec hs C) C E RealSpec _)
      0 := by
  unfold expand
  exact StateBound.lift_zero prims (ClassBound.localStep_zero (noCall_mapM _ _ _ fun _ =>
    noCall_map _ _ (noCall_setup prims (.expand _ _) _ rfl (Ne.symm hc'))))

/-- The digest calls of one comparison, two for each held term. -/
def digestCost (C : Committee) (c : HashClass) : ℕ := if c = .digest then C.terms.length * 2 else 0

/-- The copy calls of one `OpenRep`, two for each term. -/
def copyCost (C : Committee) (c : HashClass) : ℕ := if c = .copy then C.terms.length * 2 else 0

omit [Field E] [Algebra Bit E] in
theorem compareDigests_bound (salts : Shares C Bit) :
    StateBound prims c (compareDigests (signHash prims) ctx salts :
      RunM (RoSpec hs C) C E RealSpec Unit) (digestCost C c) := by
  unfold compareDigests digestCost
  split_ifs with hc
  · subst hc
    refine (StateBound.bind (n := 0) StateBound.get fun st => ?_).mono (Nat.zero_add _).le
    refine (StateBound.bind (m := 0) (StateBound.lift (ClassBound.localStep
      (queryBound_mapM _ _ 2 C.terms fun T _ => ?_))) fun _ => ?_).mono (Nat.add_zero _).le
    · split_ifs
      · exact isQueryBoundP_bind (isQueryBoundP_setup prims (.history _) _ rfl _ 1 fun _ => by omega)
          fun _ _ => isQueryBoundP_setup prims (.digest _ _) _ rfl _ 1 fun _ => by omega
      · exact (isQueryBoundP_pure _ _ _)
    · exact StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.exchange _)) fun _ =>
        StateBound.lift_zero prims (ClassBound.require _)
  · refine StateBound.bind_zero prims StateBound.get fun st => ?_
    refine StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.localStep_zero
      (noCall_mapM _ _ _ fun T => ?_))) fun _ => ?_
    · split_ifs
      · exact noCall_bind _ (noCall_setup prims (.history _) _ rfl (Ne.symm hc)) fun _ =>
          noCall_setup prims (.digest _ _) _ rfl (Ne.symm hc)
      · exact noCall_pure _ _
    · exact StateBound.bind_zero prims (StateBound.lift_zero prims (ClassBound.exchange _)) fun _ =>
        StateBound.lift_zero prims (ClassBound.require _)

theorem openRep_bound (v : Shares C Bit) (count : ℕ) :
    ClassBound prims c (openRep (signHash prims) K ctx v count :
      PartyM (RoSpec hs C) C E RealSpec _) (copyCost C c) := by
  unfold openRep copyCost
  split_ifs with hc
  · subst hc
    have hmap : ∀ f : C.Term → List Bit, IsQueryBoundP
        (C.terms.mapM fun T => (signHash prims).copy (f T)) (InClass prims .copy)
        (C.terms.length * 1) := fun f =>
      queryBound_mapM _ _ 1 C.terms fun T _ =>
        isQueryBoundP_setup prims (.copy _) _ rfl _ 1 fun _ => by omega
    refine (ClassBound.bind (ClassBound.localStep (hmap _)) fun _ =>
      ClassBound.bind (m := C.terms.length * 1) (ClassBound.exchange _) fun _ =>
        ClassBound.bind (m := 0) (ClassBound.localStep (hmap _)) fun _ =>
          ClassBound.bind_zero prims (ClassBound.require _) fun _ => ClassBound.pure _).mono
            (by omega)
  · have hq : ∀ l, NoCall (InClass prims c) ((signHash prims).copy l) := fun l =>
      noCall_setup prims (.copy l) _ rfl (Ne.symm hc)
    exact ClassBound.bind_zero prims (ClassBound.localStep_zero (noCall_mapM _ _ _ fun T => hq _))
      fun _ =>
      ClassBound.bind_zero prims (ClassBound.exchange _) fun _ =>
        ClassBound.bind_zero prims (ClassBound.localStep_zero (noCall_mapM _ _ _ fun T => hq _))
          fun _ =>
          ClassBound.bind_zero prims (ClassBound.require _) fun _ => ClassBound.pure _

/-- The real check makes the digest calls of one comparison. -/
theorem check_bound (hc : c ≠ .stream) (hc' : c ≠ .challenge) (tuples : List (Tuple C)) :
    StateBound prims c (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx)
      tuples : RunM (RoSpec hs C) C E RealSpec Unit) (digestCost C c) := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact (StateBound.pure _).mono (Nat.zero_le _)
  refine StateBound.zero_bind prims (coinKey_bound prims K ctx hc hc') fun key => ?_
  refine StateBound.zero_bind prims (expand_bound prims K hc' key _) fun τ => ?_
  refine StateBound.zero_bind prims (StateBound.lift_zero prims (ClassBound.require _)) fun _ => ?_
  refine StateBound.zero_bind prims (StateBound.foldlM _ 0 (fun v j => ?_) _ _ |>.mono
      (by simp)) fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    exact StateBound.bind_zero prims (extendMult_bound prims K ctx hc _) fun _ =>
      StateBound.bind_zero prims (challenge_bound prims K ctx hc hc') fun _ => StateBound.pure _
  rcases v with ⟨xs, ys, D⟩
  refine StateBound.zero_bind prims (StateBound.foldlM _ 0 (fun v j => ?_) _ _ |>.mono
      (by simp)) fun v => ?_
  · rcases v with ⟨A, B, D⟩
    exact StateBound.bind_zero prims (extendMult_bound prims K ctx hc _) fun _ =>
      StateBound.bind_zero prims (challenge_bound prims K ctx hc hc') fun _ => StateBound.pure _
  rcases v with ⟨A, B, D⟩
  refine StateBound.zero_bind prims (prssRandomness_bound prims ctx _
    (noCall_elementCodec prims K hc) _ _) fun w => ?_
  refine StateBound.zero_bind prims (extendMult_bound prims K ctx hc _) fun q => ?_
  refine StateBound.zero_bind prims (prssRandomness_bound prims ctx _ (noCall_bitCodec prims hc) _ _)
    fun salts => ?_
  refine StateBound.bind_zero' prims (compareDigests_bound prims ctx _) fun _ => ?_
  exact StateBound.bind_zero prims (challenge_bound prims K ctx hc hc') fun _ =>
    StateBound.bind_zero prims (StateBound.lift_zero prims (openSh_bound prims K ctx _ _)) fun _ =>
      StateBound.lift_zero prims (ClassBound.require _)

/-- `mult` of the real run makes no call outside the class `stream`. -/
theorem mult_bound (hc : c ≠ .stream) (mode : ReshareMode) (x y : Shares C Bit) (count : ℕ) :
    StateBound prims c ((realRunBuildingBlocks (signHash prims) K ctx mode).mult x y count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks reshareWith
  refine StateBound.zero_bind prims (prssRandomness_bound prims ctx _ (noCall_bitCodec prims hc) _ _)
    fun r => ?_
  cases mode
  · exact reshare_bound prims K ctx _ _ _ _
  · exact reshareCollector_bound prims K ctx _ _ _

/-- A run of a batch makes the digest calls of one comparison and the copy calls of one
`OpenRep`. -/
theorem runJobs_bound (hc : c ≠ .stream) (hc' : c ≠ .challenge) (mode : ReshareMode)
    (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    StateBound prims c (runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs :
      RunM (RoSpec hs C) C E RealSpec _)
      (digestCost C c + copyCost C c) := by
  unfold runJobs
  refine StateBound.zero_bind prims (StateBound.foldlM _ 0 (fun v layer => ?_) _ _ |>.mono
      (by simp)) fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact StateBound.bind_zero prims (mult_bound prims K ctx hc mode _ _ _) fun _ =>
      StateBound.pure _
  rcases v with ⟨wires, tuples⟩
  refine StateBound.zero_bind prims (?_ : StateBound prims c
      ((realRunBuildingBlocks (signHash prims) K ctx mode).rerand _ _) 0) fun v' => ?_
  · unfold realRunBuildingBlocks
    exact StateBound.zero_bind prims (prssRandomness_bound prims ctx _ (noCall_bitCodec prims hc)
      _ _) fun _ => reshare_bound prims K ctx _ _ _ _
  refine StateBound.bind (check_bound prims K ctx hc hc' _) fun _ => ?_
  exact StateBound.bind_zero' prims (StateBound.lift (openRep_bound prims K ctx _ _)) fun _ =>
    StateBound.pure _

omit [Field E] [Algebra Bit E] in
theorem noCall_flatMapM {α β : Type} {p : (LocalSpec hs C).Domain → Prop}
    (f : α → OracleComp (LocalSpec hs C) (List β))
    (hf : ∀ a, NoCall p (f a)) : ∀ xs : List α, NoCall p (xs.flatMapM f)
  | [] => noCall_pure _ _
  | a :: xs => by
    rw [List.flatMapM_cons]
    exact noCall_bind _ (hf a) fun _ => noCall_bind _ (noCall_flatMapM f hf xs) fun _ =>
        noCall_pure _ _

omit [Field E] [Algebra Bit E] in
/-- The input sharings call `H` only off the setup cells. -/
theorem inputShares_bound (hc : c ≠ .signing) (job : Job) :
    ClassBound prims c (inputShares (signHash prims) ctx job : PartyM (RoSpec hs C) C E RealSpec _)
      0 := by
  unfold inputShares
  refine ClassBound.bind_zero prims (ClassBound.localStep_zero (noCall_mapM _ _ _ fun T => ?_))
    fun _ => ClassBound.pure _
  split_ifs
  · exact noCall_flatMapM _ (fun x => noCall_map _ _ (noCall_of_onlySign prims hc
      ((GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).prf _ x).2))) _
  · exact noCall_pure _ _

end Blocks

/-! ## The runs of a tree -/

section Tree

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  {c : HashClass}

/-- One ceremony makes the calls of its batches. -/
theorem ceremonyRun_bound (hc : c ≠ .stream) (hc' : c ≠ .challenge) (hc'' : c ≠ .signing)
    (hp : c ≠ .prssSetup) (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    StateBound prims c (ceremonyRun (signHash prims) K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _)
      ((chunks settings.batchSize jobs).length * (digestCost C c + copyCost C c)) := by
  unfold ceremonyRun batched
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine StateBound.zero_bind prims (StateBound.lift_zero prims (prssSetup_bound prims hp i))
    fun prss => ?_
  refine StateBound.bind_zero' prims (StateBound.mapM _ _ (fun batch => ?_) _) fun _ =>
    StateBound.pure _
  refine StateBound.zero_bind prims StateBound.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine StateBound.zero_bind prims (StateBound.lift_zero prims ((ClassBound.mapM _ 0
      (fun job => inputShares_bound prims _ hc'' job) _).mono (by simp))) fun inputs => ?_
  refine StateBound.bind_zero' prims (StateBound.lift (runJobs_bound prims K _ hc hc' _ _ _ _))
    fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact StateBound.bind_zero prims (StateBound.set _) fun _ => StateBound.pure _

omit [Field E] [Algebra Bit E] in
/-- The signature ceremony has the same number of batches for each encoding. -/
theorem chunks_signJobs (b : Fin (2 ^ LAYER_HEIGHT)) (x : Vector (Fin CHAIN_LENGTH) V) :
    (chunks settings.batchSize (signJobs b x)).length =
      (chunks settings.batchSize (signJobs b (Vector.replicate V (digit 0)))).length := by
  have hc : ∀ {α : Type} (items : List α),
      (chunks settings.batchSize items).length = (items.length + settings.batchSize - 1) /
          settings.batchSize :=
    fun items => by unfold chunks; rw [List.length_map, List.length_range]
  have hs : ∀ x : Vector (Fin CHAIN_LENGTH) V, (signJobs b x).length = V := fun x => by
    unfold signJobs; rw [List.length_map, List.length_finRange]
  rw [hc, hc, hs, hs]

/-- A computation of a ceremony with no call in class `c`. -/
def Quiet (prims : Primitives hs C) (c : HashClass) (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α // StateBound prims c x 0}

/-- The computation of an element of `Quiet`. -/
def quietVal {α : Type} (x : Quiet (E := E) prims c α) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α :=
  x.1

instance : Monad (Quiet (E := E) prims c) where
  pure a := ⟨pure a, StateBound.pure a⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, StateBound.bind_zero prims x.2 fun a => (f a).2⟩

instance : LawfulMonad (Quiet (E := E) prims c) := LawfulMonad.mk'
  (id_map := fun x => Subtype.ext (by
    change (x.1 >>= fun b => pure (id b)) = x.1
    simp))
  (pure_bind := fun x f => Subtype.ext (by
    change (pure x >>= fun b => (f b).1) = (f x).1
    simp))
  (bind_assoc := fun x f g => Subtype.ext (by
    change ((x.1 >>= fun b => (f b).1) >>= fun c => (g c).1) =
      x.1 >>= fun b => ((f b).1 >>= fun c => (g c).1)
    simp))

omit [Field E] [Algebra Bit E] in
/-- A local step with no call in class `c`, lifted to a ceremony. -/
theorem stateBound_liftLocal {α : Type} (y : OracleComp (LocalSpec hs C) α)
    (hy : NoCall (InClass prims c) y) :
    StateBound prims c (StateT.lift (Dkg.localStep y) :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α) 0 :=
  StateBound.lift_zero prims (ClassBound.localStep_zero hy)

variable (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)

omit [Field E] [Algebra Bit E] in
/-- The hash calls of a ceremony with the lanes hash `L`. -/
abbrev laneCeremonyHash : Tsig.Hash C (StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec)) :=
  { ceremonyHash (E := E) (G := RealSpec) prims.hash with
    lanes := fun input => StateT.lift (Dkg.localStep (L input)) }

omit [Field E] [Algebra Bit E] in
/-- The lanes, PRF and mask calls of a ceremony with a lanes hash `L` with no call in class `c`
make no call in class `c`, for a class other than `signing`. -/
theorem ceremonyHash_quiet (hc : c ≠ .signing) (hL : ∀ x, NoCall (InClass prims c) (L x)) :
    (∀ x, StateBound prims c ((laneCeremonyHash (E := E) prims L).lanes x) 0) ∧
    (∀ seed x, StateBound prims c ((laneCeremonyHash (E := E) prims L).prf seed x) 0) ∧
    (∀ key x message J, StateBound prims c
      ((laneCeremonyHash (E := E) prims L).mask key x message J) 0) := by
  refine ⟨fun x => stateBound_liftLocal prims _ (hL x), fun seed x => ?_, fun key x message J => ?_⟩
  · exact stateBound_liftLocal prims _ (noCall_of_onlySign prims hc
      ((GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).prf seed x).2))
  · exact stateBound_liftLocal prims _ (noCall_of_onlySign prims hc
      ((GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).mask key x message J).2))

omit [Field E] [Algebra Bit E] in
/-- The ceremony hash as computations with no call in class `c`. -/
def quietHash (hc : c ≠ .signing) (hL : ∀ x, NoCall (InClass prims c) (L x)) :
    Tsig.Hash C (Quiet (E := E) prims c) where
  lanes x := ⟨_, (ceremonyHash_quiet prims L hc hL).1 x⟩
  prf seed x := ⟨_, (ceremonyHash_quiet prims L hc hL).2.1 seed x⟩
  mask key x message J := ⟨_, (ceremonyHash_quiet prims L hc hL).2.2 key x message J⟩

omit [Field E] [Algebra Bit E] in
theorem mapHash_quietHash (hc : c ≠ .signing) (hL : ∀ x, NoCall (InClass prims c) (L x)) :
    mapHash (quietVal prims) (quietHash (E := E) prims L hc hL) =
      laneCeremonyHash (E := E) prims L :=
  rfl

omit [Field E] [Algebra Bit E] in
/-- The ceremonies of a tree make the calls of the batches of the tree. -/
theorem ceremonyOutput_bound (hc : c ≠ .signing) (hL : ∀ x, NoCall (InClass prims c) (L x))
    (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit)))) (P : ℕ)
    (hrun : ∀ jobs, StateBound prims c (run jobs) ((chunks settings.batchSize jobs).length * P))
    (held : HeldTop) (tree : Tree) :
    StateBound prims c (ceremonyOutput (laneCeremonyHash (E := E) prims L)
      publicParam run held tree) (treeBatches settings tree * P) := by
  have hv : ∀ {α : Type} (x : Quiet (E := E) prims c α), StateBound prims c (quietVal prims x) 0 :=
    fun x => x.2
  have hmap : ∀ {β : Type} (b : β), quietVal prims (pure b : Quiet (E := E) prims c β) = pure b :=
    fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : Quiet (E := E) prims c β) (g : β → Quiet (E := E) prims c γ),
      quietVal prims (x >>= g) = quietVal prims x >>= fun b => quietVal prims (g b) :=
    fun _ _ => rfl
  rw [← mapHash_quietHash prims L hc hL]
  cases tree with
  | top =>
    rw [treeBatches.eq_1]
    unfold ceremonyOutput
    refine StateBound.bind_zero' prims (hrun topJobs) fun out => ?_
    rcases out with _ | outputs
    · exact StateBound.pure _
    dsimp only
    rw [← topOutputOf_map_monad (m := Quiet (E := E) prims c) (quietVal prims) hmap hbind,
      map_eq_bind_pure_comp]
    refine StateBound.bind_zero prims ?_ ?_
    · exact hv _
    · intro _
      exact StateBound.pure _
  | bottom b =>
    rw [treeBatches.eq_2, Nat.add_mul]
    unfold ceremonyOutput
    refine StateBound.bind (hrun (bottomJobs b)) fun out => ?_
    rcases out with _ | outputs
    · exact (StateBound.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := Quiet (E := E) prims c) (quietVal prims) hmap
      hbind]
    refine StateBound.zero_bind prims ?_ ?_
    · exact hv _
    intro root
    refine StateBound.zero_bind prims ?_ ?_
    · exact hv _
    intro base
    rw [show (mapHash (quietVal prims) (quietHash (E := E) prims L hc hL)).lanes =
      fun x => quietVal prims ((quietHash (E := E) prims L hc hL).lanes x) from rfl]
    rw [← findCodeword_map_monad (m := Quiet (E := E) prims c) (quietVal prims) hmap hbind]
    refine StateBound.zero_bind prims ?_ ?_
    · exact hv _
    intro found
    rcases found with _ | ⟨randomizer, x⟩
    · exact (StateBound.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← chunks_signJobs settings b x]
    refine StateBound.bind_zero' prims (hrun _) ?_
    intro out
    rcases out with _ | values
    · exact StateBound.pure _
    dsimp only
    rw [← heldPath_map_monad (m := Quiet (E := E) prims c) (quietVal prims) hmap hbind]
    refine StateBound.bind_zero prims ?_ ?_
    · exact hv _
    intro path
    rw [← layerRoot_map_monad (m := Quiet (E := E) prims c) (quietVal prims) hmap hbind]
    refine StateBound.bind_zero prims ?_ ?_
    · exact hv _
    intro topRoot
    split_ifs
    · exact StateBound.pure _
    · exact StateBound.pure _

/-- The ceremonies of a tree at one operator make the calls of the batches of the tree. -/
theorem newTree_bound (hc : c = .digest ∨ c = .copy) (i : C.Party) (keys : Tsig.Keys C)
    (held : HeldTop) (tree : Tree) :
    ClassBound prims c (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _)
      (treeBatches settings tree * (digestCost C c + copyCost C c)) := by
  have hs : c ≠ .stream := by rcases hc with rfl | rfl <;> decide
  have hch : c ≠ .challenge := by rcases hc with rfl | rfl <;> decide
  have hsig : c ≠ .signing := by rcases hc with rfl | rfl <;> decide
  have hp : c ≠ .prssSetup := by rcases hc with rfl | rfl <;> decide
  have hrun := ceremonyOutput_bound prims settings (GameCount.signLanes prims) hsig
    (fun x => noCall_of_onlySign prims hsig (GameCount.onlySign_signLanes prims x)) keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys) _
    (fun jobs => ceremonyRun_bound prims K circuits settings hs hch hsig hp i keys jobs) held tree
    (0, 0)
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine (ClassBound.bind (m := 0) ?_ fun out => ?_).mono (Nat.add_zero _).le
  · unfold StateT.run'
    unfold ClassBound at hrun ⊢
    simp only [OptionT.run_map]
    exact (isQueryBoundP_map_iff _ _ _).2 hrun
  · rcases out with _ | output
    · exact ClassBound.failure
    · exact ClassBound.pure _

/-- The program of an operator in a run of a tree makes the calls of the batches of the tree. -/
theorem treeProgram_bound (hc : c = .digest ∨ c = .copy) (i : C.Party) (operator : OperatorState C)
    (tree : Tree) :
    ClassBound prims c (treeProgram prims.hash K circuits settings i operator tree)
      (treeBatches settings tree * (digestCost C c + copyCost C c)) := by
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact ClassBound.failure.mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact newTree_bound prims K circuits settings hc _ _ _ _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact ClassBound.failure.mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact ClassBound.failure.mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact ClassBound.failure.mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact newTree_bound prims K circuits settings hc _ _ _ _

/-- One run of a tree on the network makes at most `treeBatches settings tree * termHashes C`
honest calls of class `digest` or `copy`. -/
theorem treeHonest (hc : c = .digest ∨ c = .copy) :
    FirstCounts.TreeHonest prims K circuits settings c
      fun tree => treeBatches settings tree * termHashes C := by
  intro D net tree s
  rw [GameCount.bound_iff]
  refine (executePhase_bound prims c D net _ _ _ (fun _ => treeBatches settings tree *
      (digestCost C c + copyCost C c))
    fun j _ => treeProgram_bound prims K circuits settings hc j _ tree).mono (le_of_eq ?_)
  have hcost : digestCost C c + copyCost C c = C.terms.length * 2 := by
    rcases hc with rfl | rfl <;> simp [digestCost, copyCost]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcost, check_terms_length]
  unfold termHashes termCount
  ring

end Tree

end DigestBudgets

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
