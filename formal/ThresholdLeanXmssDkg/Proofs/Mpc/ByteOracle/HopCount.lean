module

public import ThresholdLeanXmssDkg.Proofs.Mpc.ByteOracle.HopIdealReach

/-!
# The count of a phase in each world

The walk of a count of calls through a phase and through `main`, for each world of the operators and
each set of counted calls (`sessionMain_count`, `deliveredMain_count`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open ThresholdLeanXmss.Dkg.SeedGeneration

namespace ThresholdLeanXmss.Mpc.AnySpec

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

section Walk

variable {κ κ' σ : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}

/-- `isQueryBoundP_simulateQ_run_potential` with an invariant `Inv` of the state that each step
keeps. -/
private theorem isQueryBoundP_simulateQ_run_potential_inv (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (q : κ' → Prop) (p₁ p₂ : κ → Prop) (a : ℕ) (Φ : σ → ℕ) (Inv : σ → Prop)
    (step : ∀ t s, Inv s → ∃ c ≤ Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0),
      IsQueryBoundP ((impl t).run s) q c ∧ ∀ out ∈ support ((impl t).run s), Inv out.2 ∧
        Φ out.2 ≤ Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0) - c) {β : Type} :
    ∀ (oa : OracleComp spec β) (n₁ n₂ : ℕ) (s : σ), Inv s → IsQueryBoundP oa p₁ n₁ →
      IsQueryBoundP oa p₂ n₂ → IsQueryBoundP ((simulateQ impl oa).run s) q (Φ s + n₁ + n₂ * a) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => exact fun _ _ _ _ _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n₁ n₂ s hs h₁ h₂
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    obtain ⟨c, hc, hrun, hsupp⟩ := step t s hs
    have e : (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
        (impl t).run s >>= fun out => (simulateQ impl (k out.1)).run out.2 := by
      simp
    rw [e]
    set m₁ := if p₁ t then n₁ - 1 else n₁
    set m₂ := if p₂ t then n₂ - 1 else n₂
    refine (isQueryBoundP_bind (n := c)
      (m := Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0) - c + m₁ + m₂ * a) hrun
      fun out hout => (ih out.1 m₁ m₂ out.2 (hsupp out hout).1 (h₁.2 out.1)
        (h₂.2 out.1)).mono ?_).mono ?_
    · have := (hsupp out hout).2
      omega
    · have l₁ : (if p₁ t then 1 else 0) + m₁ ≤ n₁ := by
        by_cases hp : p₁ t
        · simp only [m₁, hp, ite_true]
          have := h₁.1.resolve_left (not_not.2 hp)
          omega
        · simp [m₁, hp]
      have l₂ : (if p₂ t then a else 0) + m₂ * a ≤ n₂ * a := by
        by_cases hp : p₂ t
        · simp only [m₂, hp, ite_true]
          obtain ⟨m, hm⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by have := h₂.1.resolve_left (not_not.2 hp); omega⟩
          subst hm
          rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
          omega
        · simp [m₂, hp]
      omega

end Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (Pd : (unifSpec + hs).Domain → Prop)

/-- The calls of an operator program that can add a call of `Pd`. -/
def PartyCounted : (PartySpec (hs) C E RealSpec).Domain → Prop
  | .inl (.inl t) => Pd t
  | _ => False

/-- The bound `n` of the counted calls of a stopped program from its next round on. -/
private def StepBound {α : Type} (st : Step (hs) C E RealSpec α) (n : ℕ) : Prop :=
  match st with
  | .done _ => True
  | .wait _ k => ∀ inbox, IsQueryBoundP (k inbox) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n
  | .call _ k => ∀ out, IsQueryBoundP (k out) (PartyCounted (hs := hs) (C := C) (E := E) Pd) n

private theorem advance_query_bind' {α : Type} (t : (unifSpec + hs).Domain)
    (f : (unifSpec + hs).Range t →
      OracleComp (PartySpec (hs) C E RealSpec) (Option α)) :
    advance (OracleComp.lift (OracleSpec.query (spec := PartySpec (hs) C E RealSpec)
        (Sum.inl (Sum.inl t))) >>= f) =
      OracleComp.lift (OracleSpec.query (spec := unifSpec + hs) t) >>= fun r =>
        advance (f r) := rfl

/-- The local steps of a program spend only its own budget, and leave the rest for the stopped
program. -/
private theorem advance_bind_bound {α β : Type}
    (oa : OracleComp (PartySpec (hs) C E RealSpec) (Option α))
    (k : Step (hs) C E RealSpec α → OracleComp (unifSpec + hs) β)
    (extra : ℕ) :
    ∀ n, IsQueryBoundP oa (PartyCounted (hs := hs) (C := C) (E := E) Pd) n →
      (∀ st b, b ≤ n → StepBound Pd st b →
        IsQueryBoundP (k st) Pd (extra + b)) →
      IsQueryBoundP (advance oa >>= k) Pd (extra + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ hk
    rw [show advance (pure a : OracleComp (PartySpec (hs) C E RealSpec) _) =
      pure (.done a) from rfl, pure_bind]
    exact hk (.done a) n le_rfl trivial
  | query_bind t f ih =>
    intro n h hk
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (q | outbox) | input
    · rw [advance_query_bind', bind_assoc, isQueryBoundP_query_bind_iff]
      have same : PartyCounted (hs := hs) (C := C) (E := E) Pd (.inl (.inl q)) = Pd q := rfl
      refine ⟨?_, fun u => ?_⟩
      · by_cases hc : Pd q
        · right
          have hn := h.1.resolve_left (not_not.mpr (same ▸ hc))
          omega
        · exact Or.inl hc
      · have hb : (if PartyCounted (hs := hs) (C := C) (E := E) Pd (.inl (.inl q)) then n - 1 else n) ≤ n := by
          split_ifs <;> omega
        have hi := ih u _ (h.2 u) (fun st b hb' hs => hk st b (hb'.trans hb) hs)
        refine hi.mono ?_
        rw [same]
        split_ifs with hc
        · have hn := h.1.resolve_left (not_not.mpr (same ▸ hc))
          omega
        · exact le_rfl
    · change IsQueryBoundP (k (.wait outbox f)) Pd (extra + n)
      exact hk _ n le_rfl fun inbox => by simpa [PartyCounted] using h.2 inbox
    · change IsQueryBoundP (k (.call input f)) Pd (extra + n)
      exact hk _ n le_rfl fun out => by simpa [PartyCounted] using h.2 out

/-- The local steps of the operators in order spend the sum of their budgets. -/
private theorem sequenceFin_advance_bind_bound {α β : Type} : ∀ {N : ℕ}
    (oa : Fin N → OracleComp (PartySpec (hs) C E RealSpec) (Option α))
    (budget : Fin N → ℕ)
    (_h : ∀ i, IsQueryBoundP (oa i) (PartyCounted (hs := hs) (C := C) (E := E) Pd) (budget i))
    (k : (Fin N → Step (hs) C E RealSpec α) →
      OracleComp (unifSpec + hs) β) (extra : ℕ),
    (∀ st (b : Fin N → ℕ), (∀ i, b i ≤ budget i) → (∀ i, StepBound Pd (st i) (b i)) →
      IsQueryBoundP (k st) Pd (extra + ∑ i, b i)) →
    IsQueryBoundP ((OverPermutation.sequenceFin fun i => advance (oa i)) >>= k) Pd
      (extra + ∑ i, budget i)
  | 0, oa, budget, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, pure_bind, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.add_zero]
    simpa using hk Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | N + 1, oa, budget, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [Fin.sum_univ_succ]
    have he : extra + (budget 0 + ∑ i : Fin N, budget i.succ) =
        (extra + ∑ i : Fin N, budget i.succ) + budget 0 := by omega
    rw [he]
    refine advance_bind_bound Pd (oa 0) _ _ (budget 0) (h 0) (fun st0 b0 hb0 hs0 => ?_)
    have he' : (extra + ∑ i : Fin N, budget i.succ) + b0 =
        (extra + b0) + ∑ i : Fin N, budget i.succ := by omega
    rw [he']
    refine sequenceFin_advance_bind_bound (fun i : Fin N => oa i.succ) (fun i => budget i.succ)
      (fun i => h i.succ) (fun st => k (Fin.cases st0 st)) (extra + b0) (fun st b hb hs => ?_)
    have hp := hk (Fin.cases st0 st) (Fin.cases b0 b)
      (fun i => Fin.cases hb0 hb i) (fun i => Fin.cases hs0 hs i)
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hp

/-- The program of operator `j` after a round with the messages `sent` of the coalition. -/
private def roundResume {α : Type} (D : Coalition C) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step (hs) C E RealSpec α) (j : C.Party) :
    OracleComp (PartySpec (hs) C E RealSpec) (Option α) :=
  match steps j with
  | .done out => pure out
  | .wait _ resume => if j ∈ D.1 then pure none else
      resume fun k => if k ∈ D.1 then sent k j else (steps k).delivered j
  | .call _ _ => pure none

private theorem roundResume_bound {α : Type} (D : Coalition C) (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step (hs) C E RealSpec α) (budget : C.Party → ℕ)
    (h : ∀ j, StepBound Pd (steps j) (budget j)) (j : C.Party) :
    IsQueryBoundP (roundResume D sent steps j) (PartyCounted (hs := hs) (C := C) (E := E) Pd) (budget j) := by
  have hj := h j
  unfold roundResume
  cases hs : steps j with
  | done out => exact isQueryBoundP_pure _ _ _
  | call input k => exact isQueryBoundP_pure _ _ _
  | wait out k =>
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · simp only [StepBound, hs] at hj
      exact hj _

private theorem stepRound_bind_bound {α β : Type} (D : Coalition C)
    (net : NetAdversary (hs) C E) (state : net.State) (n : ℕ) (rest : net.State → ℕ)
    (hr : ∀ sent, CountsTo Pd (net.round state sent) n
      fun r => rest r.1)
    (steps : C.Party → Step (hs) C E RealSpec α)
    (b : C.Party → ℕ) (h : ∀ j, StepBound Pd (steps j) (b j))
    (k : (net.State × (C.Party → Step (hs) C E RealSpec α) ×
        (C.Party → C.Party → Option (Msg E))) → OracleComp (unifSpec + hs) β)
    (extra : ℕ)
    (hk : ∀ st (b' : C.Party → ℕ), (∀ j, b' j ≤ b j) → (∀ j, StepBound Pd (st.2.1 j) (b' j)) →
      IsQueryBoundP (k st) Pd (rest st.1 + extra + ∑ j, b' j)) :
    IsQueryBoundP (stepRound publicRoles D net state steps >>= k) Pd
      (n + (extra + ∑ j, b j)) := by
  unfold stepRound
  simp only [publicRoles, bind_assoc, pure_bind]
  refine hr _ _ (fun _ => id) _ _ (extra + ∑ j, b j) fun result => ?_
  have he : (fun j => match steps j with
      | .done out => pure (Step.done out)
      | .wait _ resume => if j ∈ D.1 then pure (Step.done none) else
          advance (resume fun k => if k ∈ D.1 then result.2 k j else (steps k).delivered j)
      | .call _ _ => pure (Step.done none)) = fun j =>
          advance (roundResume D result.2 steps j) := by
    funext j
    cases hs : steps j with
    | done out => simp only [roundResume, hs]; rfl
    | call input k => simp only [roundResume, hs]; rfl
    | wait out k => simp only [roundResume, hs]; split_ifs <;> rfl
  have hseq := sequenceFin_advance_bind_bound Pd (fun j => roundResume D result.2 steps j) b
    (roundResume_bound Pd D result.2 steps b h) (fun st => k (result.1, st, result.2))
    (rest result.1 + extra) (fun st b' hb hs => hk (result.1, st, result.2) b' hb hs)
  rw [← Nat.add_assoc]
  convert (congrArg (fun f : C.Party → OracleComp (unifSpec + hs) (Step
      (hs) C E RealSpec α) =>
    IsQueryBoundP (OverPermutation.sequenceFin f >>= fun st => k (result.1, st, result.2))
      Pd (rest result.1 + extra + ∑ j, b j)) he).mpr hseq using 1
  congr 2
  funext j
  cases steps j <;> rfl

/-- At most `step` counted adversary calls per round give at most `fuel * step` calls over the
rounds. -/
private theorem executeRounds_bound_steps {α : Type} (D : Coalition C)
    (net : NetAdversary (hs) C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd
      step) :
    ∀ fuel state (steps : C.Party → Step (hs) C E RealSpec α) (b : C.Party → ℕ),
      (∀ j, StepBound Pd (steps j) (b j)) →
      IsQueryBoundP (executeRounds publicRoles D net fuel state steps)
        Pd (fuel * step + ∑ j, b j)
  | 0, state, steps, b, h => isQueryBoundP_pure _ _ _
  | fuel + 1, state, steps, b, h => by
    unfold executeRounds
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · have := stepRound_bind_bound Pd D net state _ (fun _ => fuel * step)
        (fun sent => countsTo_of_isQueryBoundP (hr state sent)) steps b h _ 0 fun st b' _ hs => by
          rw [Nat.add_zero]
          exact executeRounds_bound_steps D net step hr fuel st.1 st.2.1 b' hs
      rw [Nat.zero_add] at this
      exact this.mono (by rw [Nat.add_one_mul]; omega)

/-- The count of a phase with a bound for each round of the adversary. -/
private theorem executePhase_bound_steps {α : Type} (D : Coalition C)
    (net : NetAdversary (hs) C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd
      step)
    (fuel : ℕ) (state : net.State)
    (program : C.Party → PartyM (hs) C E RealSpec α) (b : C.Party → ℕ)
    (hp : ∀ j, j ∉ D.1 → IsQueryBoundP (program j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) (b j)) :
    IsQueryBoundP (executePhase publicRoles D net fuel state program) Pd
      (fuel * step + ∑ j, b j) := by
  unfold executePhase startSteps
  simp only [publicRoles]
  have he : (fun i => if i ∈ D.1 then pure (Step.done none) else advance (program i).run) =
      fun i => advance (if i ∈ D.1 then pure none else (program i).run) := by
    funext i
    split_ifs <;> rfl
  change IsQueryBoundP ((OverPermutation.sequenceFin _) >>= _) _ _
  rw [he]
  refine sequenceFin_advance_bind_bound Pd _ b (fun j => ?_) _ (fuel * step) fun st b' _ hs => ?_
  · split_ifs with hj
    · exact isQueryBoundP_pure _ _ _
    · exact hp j hj
  · exact executeRounds_bound_steps Pd D net step hr fuel state st b' hs

/-- A vote round with votes that call no counted cell spends only the round of the adversary. -/
private theorem voteRound_bound (D : Coalition C) (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd step)
    (state : net.State) (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed))
    (hv : ∀ j hashed, vote j = some hashed → IsQueryBoundP hashed Pd 0) :
    IsQueryBoundP (voteRound publicRoles D net state vote) Pd step := by
  unfold voteRound
  refine (isQueryBoundP_bind (n := 0) (m := step) (isQueryBoundP_sequenceFin_zero _ fun j => ?_)
    fun honest _ => ?_).mono (by omega)
  · rcases hj : vote j with _ | hashed
    · exact isQueryBoundP_pure _ _ _
    · dsimp only
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_map_iff _ _ _).2 (hv j hashed hj)
  · refine (isQueryBoundP_bind (n := step) (m := 0) (hr _ _) fun out _ => ?_).mono (by omega)
    obtain ⟨_, _⟩ := out
    exact isQueryBoundP_pure _ _ 0

variable (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A ceremony request keeps the held keys. -/
private theorem sessionRequest_keys {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) :
    ∀ out ∈ support ((sessionRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2.held.keys = s.held.keys := by
  intro out hout
  by_cases h : s.held.kept.length < sessions
  · unfold sessionRequest at hout
    simp [h] at hout
    obtain ⟨_, -, _, _, -, ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ | ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩⟩ := hout <;>
      simp
  · rw [sessionRequest_state_of_not_lt hash F mode D sessions program monitor net tree
      s h out hout]

/-- Each oracle of `main` keeps the held keys. -/
private theorem mpcImpl_keys {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    ∀ out ∈ support ((mpcImpl publicRoles hash mode D sessions program monitor
        A t).run s), out.2.held.keys = s.held.keys := by
  intro out hout
  rcases t with (n | x) | ((tree | x) | (_ | state))
  · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
    obtain ⟨u, -, hu⟩ := hout
    rw [mem_support_pure_iff] at hu
    rw [hu]
  · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
    obtain ⟨u, -, hu⟩ := hout
    rw [mem_support_pure_iff] at hu
    rw [hu]
  · exact sessionRequest_keys hash F mode D sessions program monitor A.net tree s out
      hout
  · simp only [mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_lift, bind_assoc] at hout
    simp only [mem_support_bind_iff] at hout
    obtain ⟨a, -, ha⟩ := hout
    simp at ha
    rw [ha]
  · simp [mpcImpl] at hout
    rw [hout]
  · simp [mpcImpl] at hout
    rw [hout]

/-- If only adversary rounds make counted calls, a ceremony spends at most its per-round budget
times the rounds for the tree and its vote. -/
private theorem sessionRequest_count {α : Type}
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd step)
    (tree : F.Request) (s : SessionState F net.State α)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0) :
    IsQueryBoundP ((sessionRequest publicRoles hash mode D sessions program monitor
        net tree).run s) Pd ((F.fuel mode + 1) * step) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine (isQueryBoundP_bind (n := 0) (m := (F.fuel mode + 1) * step)
      (hprogram _ _) fun parties hp => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := F.fuel mode * step) (m := step)
      ?_ fun out _ => ?_).mono (by rw [Nat.add_one_mul])
    · simpa using executePhase_bound_steps Pd D net step hr _ _ parties (fun _ => 0)
        (hparties _ _ parties hp)
    · refine (isQueryBoundP_bind (n := 0) (m := step) (hmonitor _ _) fun _ _ => ?_).mono
        (by omega)
      refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_bound Pd D net step hr _ _ ?_)
        fun _ _ => ?_).mono (by omega)
      · intro j hashed hj
        obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact hvote _ _ _
      · simp only [StateT.run_set, StateT.run_pure, pure_bind]
        exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- Hash calls, auxiliary answers and ceremonies spend their respective budgets. Coins and state
access spend none. -/
private theorem mpcImpl_step {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hcoin : ∀ n, ¬ Pd (.inl n))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (step answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) Pd step)
    (Φ : SessionState F A.net.State X.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State)
    (hanswer : ∀ held state x, held.keys = s.held.keys →
      IsQueryBoundP (X.answer held state x) Pd answer)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0) :
    ∃ c ≤ Φ s + ((if IsMpcMainHash hs F X A.net.State t then 1 else 0) +
        if IsMpcAuxQuery hs F X A.net.State t then answer else 0),
      IsQueryBoundP ((mpcImpl publicRoles hash mode D sessions program monitor
          A t).run s) Pd c ∧
      ∀ out ∈ support ((mpcImpl publicRoles hash mode D sessions program monitor
          A t).run s),
        Φ out.2 ≤ Φ s + ((if IsMpcMainHash hs F X A.net.State t then 1 else 0) +
          if IsMpcAuxQuery hs F X A.net.State t then answer else 0) - c := by
  rcases t with (n | x) | ((tree | x) | (_ | state))
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hcoin n), fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨1, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [mpcImpl, publicRoles, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · by_cases h : s.held.kept.length < sessions
    · refine ⟨(F.fuel mode + 1) * step, ?_,
        sessionRequest_count Pd hash F mode D sessions program monitor hprogram
          hparties hvote A.net step hr tree s hmonitor, fun out hout => ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, sessions - s.held.kept.length = k + 1 :=
          ⟨sessions - s.held.kept.length - 1, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hk, Nat.add_mul, one_mul]
        simp
      · simp only [mpcImpl] at hout
        have hkept := sessionRequest_kept hash F mode D sessions program monitor
          A.net tree s h out hout
        obtain ⟨k, hk, hk'⟩ : ∃ k, sessions - s.held.kept.length = k + 1 ∧
            sessions - (s.held.kept.length + 1) = k :=
          ⟨sessions - s.held.kept.length - 1, by omega, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hkept, hk, hk', Nat.add_mul, one_mul]
        simp
    · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
      · exact sessionRequest_bound_of_not_lt hash F mode D sessions program monitor
          A.net tree s h _
      · rw [sessionRequest_state_of_not_lt hash F mode D sessions program monitor
          A.net tree s h out hout]
        omega
  · refine ⟨answer, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, bind_assoc]
      refine (isQueryBoundP_bind (hanswer _ _ _ rfl) fun _ _ => ?_).mono (Nat.add_zero _).le
      simp
    · simp only [mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, bind_assoc] at hout
      simp only [mem_support_bind_iff] at hout
      obtain ⟨a, -, ha⟩ := hout
      simp at ha
      subst ha
      simp [hΦ, IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [mpcImpl] at hout
      subst hout
      simp
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [mpcImpl] at hout
      subst hout
      simp [hΦ]

/-- The total query budget sums the ceremony budgets, the adversary's own hash calls and the
auxiliary answer budgets. -/
theorem sessionMain_count {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hcoin : ∀ n, ¬ Pd (.inl n))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (step main asked answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) Pd step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash hs F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery hs F X A.net.State) asked)
    (s : SessionState F A.net.State X.State)
    (hanswer : ∀ held state x, held.keys = s.held.keys →
      IsQueryBoundP (X.answer held state x) Pd answer)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0) :
    IsQueryBoundP ((simulateQ (mpcImpl publicRoles hash mode D sessions program
        monitor A) A.main).run s) Pd
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) :=
  (isQueryBoundP_simulateQ_run_potential_inv _ _ _ _ answer
    (fun s => (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (fun s' => s'.held.keys = s.held.keys) (fun t s' hs' => by
      obtain ⟨c, hc, hrun, hsupp⟩ := mpcImpl_step Pd hash F mode D sessions program
        monitor A hcoin hprogram hparties hvote step answer hr _ (fun _ => rfl) t s'
        (fun held state x h => hanswer held state x (h.trans hs')) (by rw [hs']; exact hmonitor)
      exact ⟨c, hc, hrun, fun out hout => ⟨(mpcImpl_keys hash F mode D sessions
        program monitor A t s' out hout).trans hs', hsupp out hout⟩⟩)
    A.main main asked s rfl hmain hasked).mono (by
      have : sessions - s.held.kept.length ≤ sessions := Nat.sub_le _ _
      have := Nat.mul_le_mul_right ((F.fuel mode + 1) * step) this
      rw [Nat.mul_assoc]
      omega)

/-- A delivered request below the session limit spends the ceremony budget and records a
ceremony. Computing the dealer tree adds no counted call. -/
private theorem deliveredRequest_count {α : Type}
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (net : NetAdversary hs C E) (step : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (net.round state sent) Pd step)
    (tree : F.Request) (s : SessionState F net.State α) (h : s.held.kept.length < sessions)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0)
    (hdealer : ∀ tree, IsQueryBoundP
      (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) Pd 0) :
    IsQueryBoundP ((deliveredRequest publicRoles hash mode D sessions program monitor
        net tree).run s) Pd ((F.fuel mode + 1) * step) ∧
      ∀ out ∈ support ((deliveredRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2.held.kept.length = s.held.kept.length + 1 := by
  unfold deliveredRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, h, ↓reduceIte]
  refine ⟨(isQueryBoundP_bind (m := 0) (sessionRequest_count Pd hash F mode D sessions program
    monitor hprogram hparties hvote net step hr tree s hmonitor) fun out _ => ?_).mono (by omega),
    fun out hout => ?_⟩
  · simp only [StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero _ _ (hdealer _) fun _ => isQueryBoundP_pure _ _ _
  · simp only [StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind,
      mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨mid, hmid, reference, -, rfl⟩ := hout
    have hlen := sessionRequest_kept hash F mode D sessions program monitor net tree s h
      mid hmid
    simp only [List.length_cons, List.length_tail, hlen]
    omega

/-- A delivered request above the limit `sessions` returns at once. -/
private theorem deliveredRequest_run_of_not_lt {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : ¬ s.held.kept.length < sessions) :
    (deliveredRequest publicRoles hash mode D sessions program monitor net tree).run s =
      pure (fun _ => none, s) := by
  unfold deliveredRequest
  simp [sessionRequest_run_of_not_lt hash F mode D sessions program monitor net tree s h,
    h]

/-- A delivered request above the limit `sessions` keeps the state. -/
private theorem deliveredRequest_state_of_not_lt {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : ¬ s.held.kept.length < sessions) :
    ∀ out ∈ support ((deliveredRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2 = s := by
  intro out hout
  rw [deliveredRequest_run_of_not_lt hash F mode D sessions program monitor net tree s
    h] at hout
  simp only [support_pure, Set.mem_singleton_iff] at hout
  rw [hout]

/-- A delivered request keeps the held keys. -/
private theorem deliveredRequest_keys {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) :
    ∀ out ∈ support ((deliveredRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2.held.keys = s.held.keys := by
  intro out hout
  by_cases h : s.held.kept.length < sessions
  · unfold deliveredRequest at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind, h, ↓reduceIte, StateT.run_lift,
      StateT.run_modify, StateT.run_pure, bind_assoc, mem_support_bind_iff,
      mem_support_pure_iff] at hout
    obtain ⟨mid, hmid, reference, -, rfl⟩ := hout
    exact sessionRequest_keys hash F mode D sessions program monitor net tree s mid hmid
  · rw [deliveredRequest_state_of_not_lt hash F mode D sessions program monitor net tree
      s h out hout]

/-- Each oracle of `main` with the delivery keeps the held keys. -/
private theorem deliveredImpl_keys {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    ∀ out ∈ support ((deliveredImpl publicRoles hash mode D sessions program monitor
        A t).run s), out.2.held.keys = s.held.keys := by
  rcases t with t | ((tree | x) | t)
  · exact mpcImpl_keys hash F mode D sessions program monitor A (.inl t) s
  · exact deliveredRequest_keys hash F mode D sessions program monitor A.net tree s
  · exact mpcImpl_keys hash F mode D sessions program monitor A (.inr (.inl (.inr x))) s
  · exact mpcImpl_keys hash F mode D sessions program monitor A (.inr (.inr t)) s

/-- Delivery preserves each request's budget when computing the dealer tree makes no counted
call. -/
private theorem deliveredImpl_step {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hcoin : ∀ n, ¬ Pd (.inl n))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (step answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) Pd step)
    (Φ : SessionState F A.net.State X.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (t : ((unifSpec + hs) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State)
    (hanswer : ∀ held state x, held.keys = s.held.keys →
      IsQueryBoundP (X.answer held state x) Pd answer)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0)
    (hdealer : ∀ tree, IsQueryBoundP
      (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) Pd 0) :
    ∃ c ≤ Φ s + ((if IsMpcMainHash hs F X A.net.State t then 1 else 0) +
        if IsMpcAuxQuery hs F X A.net.State t then answer else 0),
      IsQueryBoundP ((deliveredImpl publicRoles hash mode D sessions program monitor
          A t).run s) Pd c ∧
      ∀ out ∈ support ((deliveredImpl publicRoles hash mode D sessions program monitor
          A t).run s),
        Φ out.2 ≤ Φ s + ((if IsMpcMainHash hs F X A.net.State t then 1 else 0) +
          if IsMpcAuxQuery hs F X A.net.State t then answer else 0) - c := by
  have old := mpcImpl_step Pd hash F mode D sessions program monitor A hcoin hprogram
    hparties hvote step answer hr Φ hΦ
  rcases t with t | ((tree | x) | t)
  · exact old (.inl t) s hanswer hmonitor
  · by_cases h : s.held.kept.length < sessions
    · obtain ⟨hc, hl⟩ := deliveredRequest_count Pd hash F mode D sessions program monitor
        hprogram hparties hvote A.net step hr tree s h hmonitor hdealer
      refine ⟨(F.fuel mode + 1) * step, ?_, hc, fun out hout => ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, sessions - s.held.kept.length = k + 1 :=
          ⟨sessions - s.held.kept.length - 1, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hk, Nat.add_mul, one_mul]
        simp
      · obtain ⟨k, hk, hk'⟩ : ∃ k, sessions - s.held.kept.length = k + 1 ∧
            sessions - (s.held.kept.length + 1) = k :=
          ⟨sessions - s.held.kept.length - 1, by omega, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hl out hout, hk, hk', Nat.add_mul, one_mul]
        simp
    · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
      · change IsQueryBoundP ((deliveredRequest publicRoles hash mode D sessions program
          monitor A.net tree).run s) Pd 0
        rw [deliveredRequest_run_of_not_lt hash F mode D sessions program monitor A.net
          tree s h]
        exact isQueryBoundP_pure _ _ _
      · rw [deliveredRequest_state_of_not_lt hash F mode D sessions program monitor
          A.net tree s h out hout]
        omega
  · exact old (.inr (.inl (.inr x))) s hanswer hmonitor
  · exact old (.inr (.inr t)) s hanswer hmonitor

/-- The total query bound for the adversary also holds when each ceremony delivers the dealer
tree. -/
theorem deliveredMain_count {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (hcoin : ∀ n, ¬ Pd (.inl n))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree) Pd 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := hs) (C := C) (E := E) Pd) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote hash publicParam tree t) Pd 0)
    (step main asked answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent) Pd step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash hs F X A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery hs F X A.net.State) asked)
    (s : SessionState F A.net.State X.State)
    (hanswer : ∀ held state x, held.keys = s.held.keys →
      IsQueryBoundP (X.answer held state x) Pd answer)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor s.held.keys tree outputs) Pd 0)
    (hdealer : ∀ tree, IsQueryBoundP
      (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) Pd 0) :
    IsQueryBoundP ((simulateQ (deliveredImpl publicRoles hash mode D sessions program
        monitor A) A.main).run s) Pd
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) :=
  (isQueryBoundP_simulateQ_run_potential_inv _ _ _ _ answer
    (fun s => (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (fun s' => s'.held.keys = s.held.keys) (fun t s' hs' => by
      obtain ⟨c, hc, hrun, hsupp⟩ := deliveredImpl_step Pd hash F mode D sessions program
        monitor A hcoin hprogram hparties hvote step answer hr _ (fun _ => rfl) t s'
        (fun held state x h => hanswer held state x (h.trans hs')) (by rw [hs']; exact hmonitor)
        (by rw [hs']; exact hdealer)
      exact ⟨c, hc, hrun, fun out hout => ⟨(deliveredImpl_keys hash F mode D sessions
        program monitor A t s' out hout).trans hs', hsupp out hout⟩⟩)
    A.main main asked s rfl hmain hasked).mono (by
      have : sessions - s.held.kept.length ≤ sessions := Nat.sub_le _ _
      have := Nat.mul_le_mul_right ((F.fuel mode + 1) * step) this
      rw [Nat.mul_assoc]
      omega)

end ThresholdLeanXmss.Mpc.AnySpec

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-- A computation of the world with the stream oracle with at most `n` byte calls at keyed cells
makes at most `n` byte calls at keyed cells outside `Fs` in the world with calls by name. -/
theorem isQueryBoundP_liftNamed (Fs : Finset Seed) {α : Type}
    (oa : OracleComp (unifSpec + StreamWorld HashSpec C) α) (n : ℕ)
    (h : IsQueryBoundP oa (WorldCounted (hs := HashSpec) (C := C)
      (KeyedCellInput (C := C) (keyCell (C := C)))) n) :
    IsQueryBoundP (simulateQ (liftNamed (C := C) (Q := KeyCell C)) oa)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) n := by
  refine isQueryBoundP_simulateQ_of_step _ _ _ (fun t => ?_) oa n h
  rcases t with m | x | s
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · refine (isQueryBoundP_query_iff _ _ _).2 fun hx => ?_
    obtain ⟨k, o, rfl, -⟩ := hx
    have : WorldCounted (hs := HashSpec) (C := C) (KeyedCellInput (C := C) (keyCell (C := C)))
        (.inr (.inl (cellOf (C := C) keyCell k o))) := ⟨k, o, rfl⟩
    simp [this]
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- A bound on the hash calls of the network adversary bounds its byte calls at keyed cells outside
`Fs` in the world with calls by name. -/
private theorem isQueryBoundP_liftNamed_liftStreams (Fs : Finset Seed) {α : Type}
    {oa : OracleComp (unifSpec + HashSpec) α} {n : ℕ} (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    IsQueryBoundP (simulateQ (liftNamed (C := C) (Q := KeyCell C)) (Dkg.liftStreams (C := C) oa))
      (KeyedByte (C := C) (keyCell (C := C)) Fs) n :=
  isQueryBoundP_liftNamed Fs _ n (liftStreams_bound (h.of_imp fun t ht => by
    rcases t with _ | _
    · exact (ht : False).elim
    · trivial))

variable {F : MpcFamily C} in
/-- The budget of the hash calls of `main` holds in the world with calls by name. -/
private theorem withNamed_mainHash_bound {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (answer : SessionHeld F → X.State → (x : X.Query) →
      OracleComp (NamedWorld C (KeyCell C)) (X.spec x × X.State)) {n : ℕ}
    (h : IsQueryBoundP A.main (IsMpcMainHash (StreamWorld HashSpec C) F X A.net.State) n) :
    IsQueryBoundP (A.withNamed answer).main
      (IsMpcMainHash (StreamWorld HashSpec C + NamedSpec C (KeyCell C)) F (X.withNamed answer)
        (A.withNamed answer).net.State) n := by
  unfold MpcAdversary.withNamed
  refine isQueryBoundP_simulateQ_of_step _ _ _ (fun t => ?_) A.main n h
  rcases t with (m | x) | t
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsMpcMainHash]
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

variable {F : MpcFamily C} in
/-- The budget of the queries of `main` to `Aux` holds in the world with calls by name. -/
private theorem withNamed_auxQuery_bound {X : MpcAux (StreamWorld HashSpec C) F}
    (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (answer : SessionHeld F → X.State → (x : X.Query) →
      OracleComp (NamedWorld C (KeyCell C)) (X.spec x × X.State)) {n : ℕ}
    (h : IsQueryBoundP A.main (IsMpcAuxQuery (StreamWorld HashSpec C) F X A.net.State) n) :
    IsQueryBoundP (A.withNamed answer).main
      (IsMpcAuxQuery (StreamWorld HashSpec C + NamedSpec C (KeyCell C)) F (X.withNamed answer)
        (A.withNamed answer).net.State) n := by
  unfold MpcAdversary.withNamed
  refine isQueryBoundP_simulateQ_of_step _ _ _ (fun t => ?_) A.main n h
  rcases t with (m | x) | ((tree | x) | t)
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsMpcAuxQuery]
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (aes : Aes) (D : Coalition C)
  (names : Finset (KeyName C)) (p : KeyName C → Seed) (K : Constants C E)
  (F : MpcFamily C) (mode : ReshareMode) (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- If honest operations avoid keyed cells outside `Fs`, the adversary's budgets and the
per-answer allowance bound all such byte calls in the phase by name. -/
theorem sessionNamedPhase_count
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (NamedWorld C (KeyCell C)) Bool)
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (Fs : Finset Seed) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash)
      A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash)
      A.net.State) asked)
    (state : A.liftStreams.net.State) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool)
    (hparties : ∀ session j tree, j ∉ D.1 →
      IsQueryBoundP (sessionParty F (namedHash aes D p names) K mode session j
        (committed ok keys j) tree).run
        (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0)
    (hmonitor : ∀ tree outputs, IsQueryBoundP (monitor (committed ok keys) tree outputs)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote (namedHash aes D p names) publicParam tree t)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0)
    (hanswer : ∀ held state x, held.keys = committed ok keys →
      IsQueryBoundP (namedAnswer aes D names p X held state x)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) answer) :
    IsQueryBoundP (sessionNamedPhase aes D names p K F mode sessions monitor A state
        keys ok) (KeyedByte (C := C) (keyCell (C := C)) Fs)
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  unfold sessionNamedPhase
  refine AnySpec.sessionMain_count (KeyedByte (C := C) (keyCell (C := C)) Fs)
    (namedHash aes D p names) F mode D sessions _ monitor _ (fun _ h => h)
    (fun _ _ => isQueryBoundP_pure _ _ _) (fun session tree parties hp j hj => ?_) hvote
    step main asked answer (fun state sent => isQueryBoundP_liftNamed_liftStreams Fs (hround state sent))
    (withNamed_mainHash_bound _ _ (liftStreams_mainHash_bound A hmain))
    (withNamed_auxQuery_bound _ _ (liftStreams_auxQuery_bound A hasked)) _ hanswer hmonitor
  rw [mem_support_pure_iff] at hp
  subst hp
  exact hparties session j tree hj

omit [Fintype E] [DecidableEq E] in
/-- The same query budget covers the ideal phase when the dealer programs and the delivered tree
avoid the counted cells. -/
theorem idealKeysNamedPhase_count
    {X : KeyedAux HashSpec F} (A : MpcAdversary HashSpec F E (X.toAux (romHash C aes).toHash))
    (Fs : Finset Seed) (step main asked answer : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash HashSpec) step)
    (hmain : IsQueryBoundP A.main (IsMpcMainHash HashSpec F (X.toAux (romHash C aes).toHash)
      A.net.State) main)
    (hasked : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F (X.toAux (romHash C aes).toHash)
      A.net.State) asked)
    (state : A.liftStreams.net.State) (dealer seeds : C.Term → Seed)
    (keys held : C.Party → Option (Tsig.Keys C)) (ok : Bool)
    (hprogram : ∀ session tree, IsQueryBoundP (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds (committed ok keys) session tree)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (dealerSessionParties F (namedHash aes D p names) K mode D dealer seeds (committed ok keys) session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run
        (AnySpec.PartyCounted (C := C) (E := E) (KeyedByte (C := C) (keyCell (C := C)) Fs)) 0)
    (hvote : ∀ publicParam tree t, IsQueryBoundP (F.runVote (namedHash aes D p names) publicParam tree t)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0)
    (hdealer : ∀ tree, IsQueryBoundP (F.evaluate (namedHash aes D p names).toHash
      (gameParam D (committed ok held)) (gameSeeds D (committed ok held)) tree)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) 0)
    (hanswer : ∀ held' state x, held'.keys = committed ok held →
      IsQueryBoundP (namedAnswer aes D names p X held' state x)
      (KeyedByte (C := C) (keyCell (C := C)) Fs) answer) :
    IsQueryBoundP (idealKeysNamedPhase aes D names p K F mode sessions A state dealer
        seeds keys held ok) (KeyedByte (C := C) (keyCell (C := C)) Fs)
      (sessions * (F.fuel mode + 1) * step + main + asked * answer) := by
  unfold idealKeysNamedPhase
  rw [isQueryBoundP_map_iff]
  exact AnySpec.deliveredMain_count (KeyedByte (C := C) (keyCell (C := C)) Fs)
    (namedHash aes D p names) F mode D sessions _ _ _ (fun _ h => h) hprogram hparties
    hvote step main asked answer
    (fun state sent => isQueryBoundP_liftNamed_liftStreams Fs (hround state sent))
    (withNamed_mainHash_bound _ _ (liftStreams_mainHash_bound A hmain))
    (withNamed_auxQuery_bound _ _ (liftStreams_auxQuery_bound A hasked)) _ hanswer
    (fun _ _ => isQueryBoundP_pure _ _ _) hdealer

end ThresholdLeanXmss.Mpc
