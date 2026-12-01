module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Statements
public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutWalk
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Rename

/-!
# The ledger of the coin keys and of the expansion keys of one ceremony

`ProgramFlow` and `WorldFlow` bound the coin key calls of a program and require each expansion
call to use the answer of the last coin call. `simulateQ_soundCache` charges each counted coin or
expansion input to `seen`, and each honest coin answer to `keys`. `ledgerSound` proves
`LedgerSound` for one ceremony.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open FirstCounts DigestBudgets
open GameCount (CellIn)

attribute [local instance] Classical.propDecidable

/-! ## The coin calls and the expansion calls -/

section Calls

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A local call of `H` on a coin key input. -/
def IsCoin : (LocalSpec hs C).Domain → Prop
  | .inr (.inl x) => ∃ tag label bits, x = prims.setupCell (.coinKey tag label bits)
  | _ => False

/-- The key of a local call of `H` on an expansion input. -/
def expandKeyOf : (LocalSpec hs C).Domain → Option Seed
  | .inr (.inl x) => if ∃ key idx, x = prims.setupCell (.expand key idx) then
      some (soundExpansionKey prims x) else none
  | _ => none

/-- The decoded answer at a setup cell. -/
def seedAnswer (x : ι) (u : hs.Range x) : Seed :=
  if h : ∃ q, prims.setupCell q = x then prims.setupEquiv h.choose (cast (by rw [h.choose_spec]) u)
  else zeroSeed

/-- The answer of a local call of `H` as a key. -/
def answerKey : (t : (LocalSpec hs C).Domain) → (LocalSpec hs C).Range t → Seed
  | .inr (.inl x), u => seedAnswer prims x u
  | _, _ => zeroSeed

theorem setupEquiv_cast (q q' : SetupQuery C) (hq : prims.setupCell q' = prims.setupCell q)
    (p : hs.Range (prims.setupCell q) = hs.Range (prims.setupCell q'))
    (u : hs.Range (prims.setupCell q)) : prims.setupEquiv q' (cast p u) = prims.setupEquiv q u := by
  have := prims.setupCell_injective hq
  subst this
  rfl

theorem seedAnswer_setupCell (q : SetupQuery C) (u : hs.Range (prims.setupCell q)) :
    seedAnswer prims (prims.setupCell q) u = prims.setupEquiv q u := by
  have h : ∃ q', prims.setupCell q' = prims.setupCell q := ⟨q, rfl⟩
  rw [seedAnswer, dite_eq_left h]
  exact setupEquiv_cast prims q _ h.choose_spec _ u

theorem expandKeyOf_setupCell (key : Seed) (idx : ℕ) :
    expandKeyOf prims (.inr (.inl (prims.setupCell (.expand key idx)))) = some key := by
  simp only [expandKeyOf]
  rw [ite_eq_left ⟨key, idx, rfl⟩, soundExpansionKey_cell]

/-- A local call of `H` outside class `challenge` is no coin call and no expansion call. -/
theorem not_isCoin_of {t : (LocalSpec hs C).Domain} (h : ¬ InClass prims .challenge t) :
    ¬ IsCoin prims t ∧ expandKeyOf prims t = none := by
  rcases t with _ | x | _
  · exact ⟨id, rfl⟩
  · refine ⟨fun ⟨tag, label, bits, hx⟩ => h ?_, ?_⟩
    · subst hx
      exact (cellInClass_setupCell prims _ _).2 rfl
    · simp only [expandKeyOf]
      rw [ite_eq_right]
      rintro ⟨key, idx, rfl⟩
      exact h ((cellInClass_setupCell prims _ _).2 rfl)
  · exact ⟨id, rfl⟩

end Calls

/-! ## The flow of one program -/

section Program

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- The condition of one call of a program at the budget `n` and the last coin answer `last`. -/
def ProgramStep : (PartySpec (RoSpec hs C) C E RealSpec).Domain → ℕ → Option Seed → Prop
  | .inl (.inl t), n, last => (IsCoin prims t → 0 < n) ∧ ∀ key, expandKeyOf prims t = some key → last = some key
  | _, _, _ => True

/-- The budget after one call of a program. -/
def programBudget : (PartySpec (RoSpec hs C) C E RealSpec).Domain → ℕ → ℕ
  | .inl (.inl t), n => if IsCoin prims t then n - 1 else n
  | _, n => n

/-- The last coin answer after one call of a program. -/
def programLast : (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain) → (PartySpec
    (RoSpec hs C) C E RealSpec).Range t → Option Seed →
    Option Seed
  | .inl (.inl t), u, last => if IsCoin prims t then some (answerKey prims t u) else last
  | _, _, last => last

/-- The program `oa` makes at most `n` coin calls, each expansion call has the key of the last coin
answer, and each end with the last coin answer `last'` has `Q a last'`. -/
def ProgramFlow {β : Type} (Q : β → Option Seed → Prop) (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) β) :
    ℕ → Option Seed → Prop :=
  OracleComp.construct (C := fun _ => ℕ → Option Seed → Prop) (fun a _ last => Q a last)
    (fun t _ ih n last => ProgramStep prims t n last ∧ ∀ u, ih u (programBudget prims t n)
        (programLast prims t u last)) oa

theorem programFlow_query_bind {β : Type} (Q : β → Option Seed → Prop) (t : (PartySpec
    (RoSpec hs C) C E RealSpec).Domain)
    (k : (PartySpec (RoSpec hs C) C E RealSpec).Range t → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) β) (n : ℕ)
    (last : Option Seed) :
    ProgramFlow prims Q ((liftM (OracleSpec.query t) : OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) _) >>= k) n last ↔ ProgramStep prims t n last ∧
      ∀ u, ProgramFlow prims Q (k u) (programBudget prims t n) (programLast prims t u last) :=
  Iff.rfl

theorem ProgramFlow.mono {β : Type} {Q : β → Option Seed → Prop}
    {oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) β} :
    ∀ {n m : ℕ} {last : Option Seed}, ProgramFlow prims Q oa n last → n ≤ m →
      ProgramFlow prims Q oa m last :=
        by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n m last h _; exact h
  | query_bind t k ih =>
    intro n m last h hnm
    rw [programFlow_query_bind] at h ⊢
    rcases t with (t | _) | _
    · refine ⟨⟨fun hc => (h.1.1 hc).trans_le hnm, h.1.2⟩, fun u => ih u (h.2 u) ?_⟩
      simp only [programBudget]
      split_ifs <;> omega
    · exact ⟨trivial, fun u => ih u (h.2 u) hnm⟩
    · exact ⟨trivial, fun u => ih u (h.2 u) hnm⟩

theorem ProgramFlow.post {β : Type} {Q R : β → Option Seed → Prop}
    {oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) β}
    (hQR : ∀ a last, Q a last → R a last) :
    ∀ {n : ℕ} {last : Option Seed}, ProgramFlow prims Q oa n last →
      ProgramFlow prims R oa n last := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n last h; exact hQR a last h
  | query_bind t k ih =>
    intro n last h
    rw [programFlow_query_bind] at h ⊢
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

/-- The bind rule.
The second program runs from each end of the first, at its last coin answer. -/
theorem ProgramFlow.bind {β γ : Type} {Q : β → Option Seed → Prop} {R : γ → Option Seed → Prop}
    {p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) β}
        {f : β → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) γ} {m : ℕ} :
    ∀ {n : ℕ} {last : Option Seed}, ProgramFlow prims Q p n last →
      (∀ a last', a ∈ support p → Q a last' → ProgramFlow prims R (f a) m last') →
        ProgramFlow prims R (p >>= f) (n + m) last := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n last hp hf
    rw [pure_bind]
    exact (hf a last (by simp) hp).mono prims (Nat.le_add_left _ _)
  | query_bind t k ih =>
    intro n last hp hf
    rw [bind_assoc, programFlow_query_bind]
    rw [programFlow_query_bind] at hp
    refine ⟨?_, fun u => ?_⟩
    · rcases t with (t | _) | _
      · exact ⟨fun hc => (hp.1.1 hc).trans_le (Nat.le_add_right _ _), hp.1.2⟩
      · trivial
      · trivial
    · have h := ih u (hp.2 u) fun a last' ha hq => hf a last' (by
        rw [mem_support_bind_iff]
        exact ⟨u, by simp, ha⟩) hq
      refine h.mono prims ?_
      rcases t with (t | _) | _
      · simp only [programBudget]
        have := hp.1.1
        split_ifs with hc
        · have := this hc
          omega
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl

/-- A program with no call in class `challenge` makes no coin call and no expansion call. -/
theorem programFlow_of_noChallenge {β : Type} (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) β)
    (h : IsQueryBoundP oa (PartyIn (E := E) prims .challenge) 0) :
    ∀ n last, ProgramFlow prims (fun _ last' => last' = last) oa n last := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n last; exact rfl
  | query_bind t k ih =>
    intro n last
    rw [isQueryBoundP_query_bind_iff] at h
    rw [programFlow_query_bind]
    have ht : ¬ PartyIn (E := E) prims .challenge t := by
      rcases h.1 with h1 | h1
      · exact h1
      · omega
    have hk : ∀ u, IsQueryBoundP (k u) (PartyIn (E := E) prims .challenge) 0 := fun u => by
      simpa only [ht, ↓reduceIte] using h.2 u
    rcases t with (t | _) | _
    · obtain ⟨hcoin, hexp⟩ := not_isCoin_of prims (t := t) ht
      refine ⟨⟨fun hc => absurd hc hcoin, fun key hk' => by rw [hexp] at hk'; cases hk'⟩,
        fun u => ?_⟩
      simpa [programBudget, programLast, hcoin] using ih u (hk u) n last
    · exact ⟨trivial, fun u => ih u (hk u) n last⟩
    · exact ⟨trivial, fun u => ih u (hk u) n last⟩

end Program

/-! ## The flow of the honest calls of the world -/

section World

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- The condition of one call of the world at the budget `n` and the allowed keys `keys`. -/
def WorldStep : (WorldSpec (RoSpec hs C)).Domain → ℕ → Finset Seed → Prop
  | .inr t, n, keys => (IsCoin prims t → 0 < n) ∧ ∀ key, expandKeyOf prims t = some key → key ∈ keys
  | _, _, _ => True

/-- The budget after one call of the world. -/
def worldBudget : (WorldSpec (RoSpec hs C)).Domain → ℕ → ℕ
  | .inr t, n => if IsCoin prims t then n - 1 else n
  | _, n => n

/-- The allowed keys after one call of the world. -/
def worldKeys : (t : (WorldSpec (RoSpec hs C)).Domain) → (WorldSpec
    (RoSpec hs C)).Range t → Finset Seed → Finset Seed
  | .inr t, u, keys => if IsCoin prims t then insert (answerKey prims t u) keys else keys
  | _, _, keys => keys

/-- The honest calls of `oa` make at most `n` coin calls, and each honest expansion call has an
allowed key.
Each honest coin call allows its answer. -/
def WorldFlow {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) : ℕ → Finset Seed → Prop :=
  OracleComp.construct (C := fun _ => ℕ → Finset Seed → Prop) (fun _ _ _ => True)
    (fun t _ ih n keys => WorldStep prims t n keys ∧
      ∀ u, ih u (worldBudget prims t n) (worldKeys prims t u keys)) oa

theorem worldFlow_query_bind {β : Type} (t : (WorldSpec (RoSpec hs C)).Domain) (k : (WorldSpec
    (RoSpec hs C)).Range t → OracleComp (WorldSpec (RoSpec hs C)) β)
    (n : ℕ) (keys : Finset Seed) :
    WorldFlow prims ((liftM (OracleSpec.query t) : OracleComp (WorldSpec
        (RoSpec hs C)) _) >>= k) n keys ↔ WorldStep prims t n keys ∧ ∀ u, WorldFlow prims (k u)
            (worldBudget prims t n) (worldKeys prims t u keys) :=
  Iff.rfl

theorem worldKeys_mono (t : (WorldSpec (RoSpec hs C)).Domain) (u : (WorldSpec
    (RoSpec hs C)).Range t) {keys keys' : Finset Seed}
    (h : keys ⊆ keys') : worldKeys prims t u keys ⊆ worldKeys prims t u keys' := by
  rcases t with _ | t
  · exact h
  · simp only [worldKeys]
    split_ifs
    · exact Finset.insert_subset_insert _ h
    · exact h

theorem WorldFlow.mono {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β} :
    ∀ {n m : ℕ} {keys keys' : Finset Seed}, WorldFlow prims oa n keys → n ≤ m → keys ⊆ keys' →
      WorldFlow prims oa m keys' := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _ _ _; trivial
  | query_bind t k ih =>
    intro n m keys keys' h hnm hk
    rw [worldFlow_query_bind] at h ⊢
    rcases t with _ | t
    · exact ⟨trivial, fun u => ih u (h.2 u) hnm (worldKeys_mono prims _ u hk)⟩
    · refine ⟨⟨fun hc => (h.1.1 hc).trans_le hnm, fun key hkey => hk (h.1.2 key hkey)⟩,
        fun u => ih u (h.2 u) ?_ (worldKeys_mono prims _ u hk)⟩
      simp only [worldBudget]
      split_ifs <;> omega

/-- A computation with no honest call in class `challenge` makes no honest coin call and no honest
expansion call.
The monitor, the signing answers and the counted calls of the adversary are such computations. -/
theorem worldFlow_of_noHonestChallenge {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β)
    (h : IsQueryBoundP oa (HonestIn prims .challenge) 0) : ∀ n keys, WorldFlow prims oa n keys := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro n keys
    rw [isQueryBoundP_query_bind_iff] at h
    rw [worldFlow_query_bind]
    have ht : ¬ HonestIn prims .challenge t := by
      rcases h.1 with h1 | h1
      · exact h1
      · omega
    have hk : ∀ u, IsQueryBoundP (k u) (HonestIn prims .challenge) 0 := fun u => by
      simpa only [ht, ↓reduceIte] using h.2 u
    rcases t with _ | t
    · exact ⟨trivial, fun u => ih u (hk u) n keys⟩
    · obtain ⟨hcoin, hexp⟩ := not_isCoin_of prims (t := t) ht
      refine ⟨⟨fun hc => absurd hc hcoin, fun key hkey => by rw [hexp] at hkey; cases hkey⟩,
        fun u => ?_⟩
      simpa only [worldBudget, worldKeys, hcoin, ↓reduceIte] using ih u (hk u) n keys

end World

/-! ## The flow of the honest calls on the network -/

section Network

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- The keys of a last coin answer are allowed. -/
def LastIn (last : Option Seed) (keys : Finset Seed) : Prop := ∀ key, last = some key → key ∈ keys

theorem lastIn_none (keys : Finset Seed) : LastIn none keys := fun _ h => nomatch h

theorem LastIn.mono {last : Option Seed} {keys keys' : Finset Seed} (h : LastIn last keys)
    (hk : keys ⊆ keys') : LastIn last keys' := fun key hkey => hk (h key hkey)

/-- A program of one operator makes at most `n` coin calls from each last coin answer. -/
def Flows {α : Type} (p : PartyM (RoSpec hs C) C E RealSpec α)
    (n : ℕ) : Prop := ∀ last, ProgramFlow prims (fun _ _ => True) p.run n last

/-- The flow of the continuation of a stopped program, from an allowed last coin answer. -/
def StepFlow {α : Type} (st : Step (RoSpec hs C) C E RealSpec α) (n : ℕ)
    (keys : Finset Seed) : Prop :=
  match st with
  | .done _ => True
  | .wait _ k => ∃ last, LastIn last keys ∧ ∀ inbox, ProgramFlow prims (fun _ _ => True) (k inbox) n last
  | .call _ k => ∃ last, LastIn last keys ∧ ∀ out, ProgramFlow prims (fun _ _ => True) (k out) n last

theorem StepFlow.mono {α : Type} {st : Step (RoSpec hs C) C E RealSpec α} {n : ℕ}
    {keys keys' : Finset Seed}
    (h : StepFlow prims st n keys) (hk : keys ⊆ keys') : StepFlow prims st n keys' := by
  rcases st with _ | ⟨_, k⟩ | ⟨_, k⟩
  · trivial
  · obtain ⟨last, hl, hf⟩ := h
    exact ⟨last, hl.mono hk, hf⟩
  · obtain ⟨last, hl, hf⟩ := h
    exact ⟨last, hl.mono hk, hf⟩

/-- The adversary role makes no honest call. -/
theorem worldFlow_adversary_bind {β γ : Type} (oa : OracleComp (LocalSpec hs C) β) :
    ∀ (k : β → OracleComp (WorldSpec (RoSpec hs C)) γ) (n : ℕ) (keys : Finset Seed),
        (∀ b, WorldFlow prims (k b) n keys) →
      WorldFlow prims (worldRoles.adversary oa >>= k) n keys := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro k n keys hk
    have e : worldRoles.adversary (pure a : OracleComp (LocalSpec hs C) β) = pure a := by
      simp only [worldRoles, ofLocal, counted, simulateQ_pure]
    rw [e, pure_bind]
    exact hk a
  | query_bind t f ih =>
    intro k n keys hk
    have e : worldRoles.adversary (liftM (OracleSpec.query t) >>= f) =
        worldRoles.adversary (OracleComp.lift (OracleSpec.query t)) >>= fun u =>
            worldRoles.adversary (f u) := by
      simp only [worldRoles, ofLocal, counted, simulateQ_bind]
    rw [e, adversary_query, bind_assoc, worldFlow_query_bind]
    exact ⟨trivial, fun u => ih u k n keys hk⟩

/-- Advancing an honest operator on the free copy spends its budget of coin calls, allows the
answers of its coin calls, and leaves the rest for its continuation. -/
theorem worldFlow_free_advance_bind {α β : Type} (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) (Option α))
    (k : Step (RoSpec hs C) C E RealSpec α → OracleComp (WorldSpec (RoSpec hs C)) β) (extra : ℕ) :
    ∀ n last (keys : Finset Seed), LastIn last keys → ProgramFlow prims (fun _ _ => True) oa n last →
      (∀ st b keys', keys ⊆ keys' → b ≤ n → StepFlow prims st b keys' → WorldFlow prims (k st)
          (extra + b) keys') →
      WorldFlow prims (free (advance oa) >>= k) (extra + n) keys := by
  induction oa using OracleComp.inductionOn with
  | pure out =>
    intro n last keys _ _ hk
    rw [advance_pure, free_pure, pure_bind]
    exact hk _ n keys subset_rfl le_rfl trivial
  | query_bind t f ih =>
    intro n last keys hlast hp hk
    rw [programFlow_query_bind] at hp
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
      rw [e, bind_assoc, worldFlow_query_bind]
      refine ⟨⟨fun hc => (hp.1.1 hc).trans_le (Nat.le_add_left _ _), fun key hkey => hlast key
          (hp.1.2 key hkey)⟩,
        fun u => ?_⟩
      have hu := hp.2 u
      by_cases hc : IsCoin prims q
      · have hn := hp.1.1 hc
        simp only [programBudget, programLast, hc, ↓reduceIte] at hu
        simp only [worldBudget, worldKeys, hc, ↓reduceIte]
        have he : extra + n - 1 = extra + (n - 1) := by omega
        rw [he]
        exact ih u (n - 1) _ (insert (answerKey prims q u) keys)
          (fun key hkey => by simp only [Option.some.injEq] at hkey; exact hkey ▸
              Finset.mem_insert_self _ _) hu
          fun st b keys' hsub hb hs => hk st b keys' ((Finset.subset_insert _ _).trans hsub)
              (by omega) hs
      · simp only [programBudget, programLast, hc, ↓reduceIte] at hu
        simp only [worldBudget, worldKeys, hc, ↓reduceIte]
        exact ih u n last keys hlast hu hk
    · change WorldFlow prims (free (pure (Step.wait outbox f)) >>= k) (extra + n) keys
      rw [free_pure, pure_bind]
      exact hk _ n keys subset_rfl le_rfl ⟨last, hlast, fun inbox => hp.2 inbox⟩
    · exact input.elim

/-- Advancing the honest operators one after another spends the budget of each. -/
theorem worldFlow_sequenceFin_free_advance_bind {α β : Type} : ∀ {N : ℕ}
    (oa : Fin N → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option α))
        (budget : Fin N → ℕ) (keys : Finset Seed)
    (_ : ∀ i, ∃ last, LastIn last keys ∧ ProgramFlow prims (fun _ _ => True) (oa i) (budget i) last)
    (k : (Fin N → Step (RoSpec hs C) C E RealSpec α) → OracleComp (WorldSpec (RoSpec hs C)) β)
        (extra : ℕ),
    (∀ st (b : Fin N → ℕ) keys', keys ⊆ keys' → (∀ i, b i ≤ budget i) → (∀ i, StepFlow prims (st i)
        (b i) keys') →
      WorldFlow prims (k st) (extra + ∑ i, b i) keys') →
    WorldFlow prims ((OverPermutation.sequenceFin fun i => free (advance (oa i))) >>= k)
        (extra + ∑ i, budget i) keys
  | 0, _, _, keys, _, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, pure_bind, Fin.sum_univ_zero, Nat.add_zero]
    simpa using hk Fin.elim0 Fin.elim0 keys subset_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | N + 1, oa, budget, keys, h, k, extra, hk => by
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    rw [Fin.sum_univ_succ]
    have he : extra + (budget 0 + ∑ i : Fin N, budget i.succ) =
        (extra + ∑ i : Fin N, budget i.succ) + budget 0 := by omega
    rw [he]
    obtain ⟨last0, hl0, hp0⟩ := h 0
    refine worldFlow_free_advance_bind prims (oa 0) _ _ (budget 0) last0 keys hl0 hp0
        (fun st0 b0 keys0 hsub0 hb0 hs0 => ?_)
    have he' : (extra + ∑ i : Fin N, budget i.succ) + b0 = (extra + b0) + ∑ i : Fin N, budget
        i.succ := by omega
    rw [he']
    refine worldFlow_sequenceFin_free_advance_bind (fun i : Fin N => oa i.succ)
        (fun i => budget i.succ) keys0
      (fun i => by
        obtain ⟨last, hl, hp⟩ := h i.succ
        exact ⟨last, hl.mono hsub0, hp⟩)
      (fun st => k (Fin.cases st0 st)) (extra + b0) (fun st b keys' hsub hb hs => ?_)
    have hp := hk (Fin.cases st0 st) (Fin.cases b0 b) keys' (hsub0.trans hsub)
      (fun i => Fin.cases hb0 hb i) (fun i => Fin.cases (hs0.mono prims hsub) hs i)
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hp

variable (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)

theorem roundResume_flow {α : Type} (sent : C.Party → C.Party → Option (Msg E))
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (j : C.Party) (b : ℕ) (keys : Finset Seed)
    (h : StepFlow prims (steps j) b keys) :
    ∃ last, LastIn last keys ∧ ProgramFlow prims (fun _ _ => True)
        (roundResume D sent steps j) b last := by
  unfold roundResume
  rcases hs : steps j with out | ⟨outbox, k⟩ | ⟨input, k⟩
  · exact ⟨none, lastIn_none keys, trivial⟩
  · rw [hs] at h
    obtain ⟨last, hl, hk⟩ := h
    dsimp only
    split_ifs
    · exact ⟨none, lastIn_none keys, trivial⟩
    · exact ⟨last, hl, hk _⟩
  · exact ⟨none, lastIn_none keys, trivial⟩

/-- One round on the real network spends the budgets of the honest operators. -/
theorem worldFlow_stepRound_bind {α β : Type} (state : A.State) (steps : C.Party → Step
    (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (keys : Finset Seed) (h : ∀ j, StepFlow prims (steps j) (budget j) keys)
    (k : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option
        (Msg E))) →
      OracleComp (WorldSpec (RoSpec hs C)) β) (extra : ℕ)
    (hk : ∀ st (b : C.Party → ℕ) keys', keys ⊆ keys' → (∀ j, b j ≤ budget j) → (∀ j, StepFlow prims
        (st.2.1 j) (b j) keys') →
      WorldFlow prims (k st) (extra + ∑ j, b j) keys') :
    WorldFlow prims (stepRound worldRoles D A state steps >>= k)
        (extra + ∑ j, budget j) keys := by
  unfold stepRound
  simp only [bind_assoc, pure_bind]
  refine worldFlow_adversary_bind prims _ _ _ _ fun result => ?_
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
  have hseq := worldFlow_sequenceFin_free_advance_bind prims
    (fun j => roundResume D result.2 steps j) budget keys
    (fun j => roundResume_flow prims D result.2 steps j (budget j) keys (h j))
    (fun st => k (result.1, st, result.2)) extra
    (fun st b keys' hsub hb hs => hk (result.1, st, result.2) b keys' hsub hb hs)
  convert (congrArg (fun f : C.Party → OracleComp (WorldSpec (RoSpec hs C)) (Step
      (RoSpec hs C) C E RealSpec α) =>
    WorldFlow prims (OverPermutation.sequenceFin f >>= fun st => k (result.1, st, result.2))
      (extra + ∑ j, budget j) keys) he).mpr hseq using 1
  congr 2
  funext j
  cases steps j <;> rfl

/-- The rounds on the real network spend the budgets of the honest operators. -/
theorem worldFlow_executeRounds {α : Type} :
    ∀ fuel state (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (budget : C.Party → ℕ)
        (keys : Finset Seed),
      (∀ j, StepFlow prims (steps j) (budget j) keys) →
      WorldFlow prims (executeRounds worldRoles D A fuel state steps)
          (∑ j, budget j) keys
  | 0, state, steps, budget, keys, h => trivial
  | fuel + 1, state, steps, budget, keys, h => by
    unfold executeRounds
    split_ifs
    · trivial
    · have h' := worldFlow_stepRound_bind prims D A state steps budget keys h _ 0
        (fun st b keys' _ _ hs => (worldFlow_executeRounds fuel st.1 st.2.1 b keys' hs).mono prims
            (Nat.le_add_left _ _)
          subset_rfl)
      exact h'.mono prims (Nat.zero_add _).le subset_rfl

/-- A phase on the real network makes at most the sum of the budgets of the honest programs of
honest coin calls, and each honest expansion call has an allowed key. -/
theorem worldFlow_executePhase {α : Type} (fuel : ℕ) (state : A.State) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (budget : C.Party → ℕ) (hp : ∀ j, j ∉ D.1 → Flows prims (program j) (budget j)) (keys : Finset Seed) :
    WorldFlow prims (executePhase worldRoles D A fuel state program)
        (∑ j, budget j) keys := by
  unfold executePhase startSteps
  have he : (fun i => if i ∈ D.1 then pure (Step.done none) else worldRoles.honest (advance
      (program i).run)) =
      fun i => free (advance (if i ∈ D.1 then pure none else (program i).run)) := by
    funext i
    split_ifs
    · simp only [advance_pure, free_pure]
    · rfl
  change WorldFlow prims ((OverPermutation.sequenceFin _) >>= _) _ _
  rw [he]
  refine (worldFlow_sequenceFin_free_advance_bind prims _ budget keys (fun j => ?_) _ 0
    (fun st b keys' _ _ hs => (worldFlow_executeRounds prims D A fuel state st b keys' hs).mono prims
        (Nat.le_add_left _ _)
      subset_rfl)).mono prims (Nat.zero_add _).le subset_rfl
  refine ⟨none, lastIn_none keys, ?_⟩
  split_ifs with hj
  · trivial
  · exact hp j hj none

end Network

/-! ## The charge of the coin keys and of the expansions in `streamWorld` -/

section Simulation

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A free call of `H` adds at most the cell of its input. -/
theorem streamWorld_hash_cells (D : C.Coalition) (q : ι) (w : StreamState hs C)
    (y : hs.Range q × StreamState hs C) (hy : y ∈ support ((streamWorld prims D (.inr (.inr
        (.inl q)))).run w)) :
    ∀ x, y.2.1 x ≠ none → w.1 x ≠ none ∨ x = q := by
  obtain ⟨r, hr, rfl⟩ := mem_support_onHash _ w y hy
  exact hashAnswer_cells prims q w.1 r hr

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A cache with no new cell of class `challenge` keeps `SoundCache`. -/
theorem soundCache_of_old {cache cache' : hs.QueryCache} {seen : Finset ι}
    {keys : Finset Seed}
    (hs : SoundCache prims 0 cache seen keys)
    (hold : ∀ x, CellIn prims .challenge x → cache' x ≠ none → cache x ≠ none) :
    SoundCache prims 0 cache' seen keys :=
  ⟨fun tag label bits hL h => hs.1 tag label bits hL
      (hold _ ((cellInClass_setupCell prims _ _).2 rfl) h),
    fun key idx h => hs.2 key idx (hold _ ((cellInClass_setupCell prims _ _).2 rfl) h)⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- A call of the world in `streamWorld` with one new cell `key` of class `challenge` at most keeps
`SoundCache` with `key` charged. -/
theorem soundCache_insert {cache cache' : hs.QueryCache} {seen : Finset ι}
    {keys : Finset Seed}
    (hs : SoundCache prims 0 cache seen keys) (key : ι)
    (hnew : ∀ x, CellIn prims .challenge x → cache' x ≠ none → cache x ≠ none ∨ x = key) :
    SoundCache prims 0 cache' (insert key seen) keys := by
  refine ⟨fun tag label bits hL h => ?_, fun k idx h => ?_⟩
  · rcases hnew _ ((cellInClass_setupCell prims _ _).2 rfl) h with h | h
    · exact Finset.mem_insert_of_mem (hs.1 tag label bits hL h)
    · exact h ▸ Finset.mem_insert_self _ _
  · rcases hnew _ ((cellInClass_setupCell prims _ _).2 rfl) h with h | h
    · exact (hs.2 k idx h).imp_right Finset.mem_insert_of_mem
    · exact Or.inr (h ▸ Finset.mem_insert_self _ _)

/-- From `SoundCache 0 seen keys`, a computation with at most `a` counted coin or expansion calls,
`n` honest coin calls and honest expansion calls on allowed keys ends with `SoundCache 0 seen'
keys'`, with at most `a + n` more charged inputs and `n` more expansion keys. -/
theorem simulateQ_soundCache (D : C.Coalition) {β : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) β) :
    ∀ (a n : ℕ) (allowed : Finset Seed) (w : StreamState hs C) (seen : Finset ι)
      (keys : Finset Seed), IsQueryBoundP oa (OwnAdds prims .challenge) a →
      WorldFlow prims oa n allowed →
      allowed ⊆ keys → SoundCache prims 0 w.1 seen keys →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run w),
        ∃ (seen' : Finset ι) (keys' : Finset Seed), SoundCache prims 0 z.2.1 seen' keys' ∧
          seen'.card ≤ seen.card + a + n ∧ keys'.card ≤ keys.card + n := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro a n allowed w seen keys _ _ _ hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨seen, keys, hs, by omega, by omega⟩
  | query_bind t k ih =>
    intro a n allowed w seen keys ha hf hsub hs z hz
    rw [isQueryBoundP_query_bind_iff] at ha
    rw [worldFlow_query_bind] at hf
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨cell, hcell⟩ := streamWorld_cells prims .challenge D t w y hy
    rcases t with t | lt
    · by_cases hown : OwnAdds prims .challenge (.inl t)
      · have hpos := ha.1.resolve_left (not_not.2 hown)
        have hk := ha.2 y.1
        simp only [hown, ↓reduceIte] at hk
        have hs₁ := soundCache_insert prims hs cell fun x hx h =>
          (hcell x hx h).imp_right And.right
        obtain ⟨seen', keys', h', hc', hk'⟩ := ih y.1 (a - 1) n allowed y.2 _ keys hk
            (hf.2 y.1) hsub hs₁ z hz
        exact ⟨seen', keys', h', hc'.trans (by have := Finset.card_insert_le cell seen; omega), hk'⟩
      · have hk := ha.2 y.1
        simp only [hown, ↓reduceIte] at hk
        have hs₁ : SoundCache prims 0 y.2.1 seen keys := soundCache_of_old prims hs fun x hx h =>
          (hcell x hx h).resolve_right fun h' => hown (by rcases t with t | t <;> exact h'.1)
        exact ih y.1 a n allowed y.2 seen keys hk (hf.2 y.1) hsub hs₁ z hz
    · have hk := ha.2 y.1
      have hnot : ¬ OwnAdds prims .challenge (.inr lt) := id
      simp only [hnot, ↓reduceIte] at hk
      have hfk := hf.2 y.1
      rcases lt with r | q | x
      · have hcoin : ¬ IsCoin prims (.inl r) := id
        simp only [worldBudget, worldKeys, hcoin, ↓reduceIte] at hfk
        have hs₁ : SoundCache prims 0 y.2.1 seen keys := soundCache_of_old prims hs fun x hx h =>
          (hcell x hx h).resolve_right fun h' => h'.1
        exact ih y.1 a n allowed y.2 seen keys hk hfk hsub hs₁ z hz
      · have hq := streamWorld_hash_cells prims D q w y hy
        by_cases hc : ∃ tag label bits, q = prims.setupCell (.coinKey tag label bits)
        · have hcoin : IsCoin prims (.inr (.inl q)) := hc
          have hpos := hf.1.1 hcoin
          simp only [worldBudget, worldKeys, hcoin, ↓reduceIte] at hfk
          obtain ⟨tag, label, bits, rfl⟩ := hc
          have hs₁ : SoundCache prims 0 y.2.1 (insert (prims.setupCell (.coinKey tag label bits))
              seen) (insert (answerKey prims (.inr (.inl (prims.setupCell
                (.coinKey tag label bits)))) y.1) keys) := by
            have h₀ := soundCache_insert prims hs (prims.setupCell (.coinKey tag label bits))
              fun x _ h => hq x h
            exact ⟨h₀.1, fun key idx h => (h₀.2 key idx h).imp_left Finset.mem_insert_of_mem⟩
          obtain ⟨seen', keys', h', hc', hk'⟩ := ih y.1 a (n - 1) _ y.2 _ _ hk hfk
            (Finset.insert_subset_insert _ hsub) hs₁ z hz
          refine ⟨seen', keys', h', hc'.trans ?_, hk'.trans ?_⟩
          · have := Finset.card_insert_le (prims.setupCell (.coinKey tag label bits)) seen
            omega
          · have := Finset.card_insert_le (answerKey prims (.inr (.inl (prims.setupCell
              (.coinKey tag label bits)))) y.1) keys
            omega
        · have hcoin : ¬ IsCoin prims (.inr (.inl q)) := hc
          simp only [worldBudget, worldKeys, hcoin, ↓reduceIte] at hfk
          by_cases he : ∃ key idx, q = prims.setupCell (.expand key idx)
          · obtain ⟨key, idx, rfl⟩ := he
            have hkey : key ∈ keys := hsub (hf.1.2 key (expandKeyOf_setupCell prims key idx))
            have hs₁ : SoundCache prims 0 y.2.1 seen keys := by
              refine ⟨fun tag label bits hL h => ?_, fun k' idx' h => ?_⟩
              · rcases hq _ h with h | h
                · exact hs.1 tag label bits hL h
                · cases prims.setupCell_injective h
              · rcases hq _ h with h | h
                · exact hs.2 k' idx' h
                · have h' := prims.setupCell_injective h
                  simp only [SetupQuery.expand.injEq] at h'
                  exact Or.inl (h'.1 ▸ hkey)
            exact ih y.1 a n allowed y.2 seen keys hk hfk hsub hs₁ z hz
          · have hs₁ : SoundCache prims 0 y.2.1 seen keys := by
              refine ⟨fun tag label bits hL h => ?_, fun k' idx' h => ?_⟩
              · rcases hq _ h with h | h
                · exact hs.1 tag label bits hL h
                · exact absurd ⟨tag, label, bits, h.symm⟩ hc
              · rcases hq _ h with h | h
                · exact hs.2 k' idx' h
                · exact absurd ⟨k', idx', h.symm⟩ he
            exact ih y.1 a n allowed y.2 seen keys hk hfk hsub hs₁ z hz
      · have hcoin : ¬ IsCoin prims (.inr (.inr x)) := id
        simp only [worldBudget, worldKeys, hcoin, ↓reduceIte] at hfk
        have hs₁ : SoundCache prims 0 y.2.1 seen keys := soundCache_of_old prims hs fun x' hx h =>
          (hcell x' hx h).resolve_right fun h' => by
            have h₁ := h'.1
            simp [Adds, InClass] at h₁
        exact ih y.1 a n allowed y.2 seen keys hk hfk hsub hs₁ z hz

end Simulation

/-! ## The flows of the blocks of a check -/

section Blocks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_run_pure {α : Type} (a : α) :
    (Dkg.localStep (pure a : OracleComp (LocalSpec hs C) α) : PartyM (RoSpec hs C) C E RealSpec α).run =
      pure (some a) := by
  simp [Dkg.localStep]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup hash of `real` as a local step, then a program, is one query at its cell, then the
program on the decoded answer. -/
theorem localStep_setup_bind_run {β : Type} (q : SetupQuery C) (oa : OracleComp (unifSpec + hs) Seed)
    (h : setupCall prims.real q = some oa) (f : Seed → PartyM (RoSpec hs C) C E RealSpec β) :
    (Dkg.localStep (liftStreams (C := C) oa) >>= f : PartyM (RoSpec hs C) C E RealSpec β).run =
      (liftM (OracleSpec.query (spec := PartySpec (RoSpec hs C) C E RealSpec)
        (.inl (.inl (.inr (.inl (prims.setupCell q)))))) :
        OracleComp (PartySpec (RoSpec hs C) C E RealSpec) _) >>= fun u =>
          (f (prims.setupEquiv q u)).run := by
  rw [prims.setup_eq q oa h]
  simp only [Dkg.localStep, liftStreams, OptionT.run_bind, OptionT.run_lift, bind_assoc,
    Option.elimM, map_eq_bind_pure_comp]
  simp [liftComp, Function.comp_def]
  rfl

/-- A call that a run of the expansions of the coin key `key` does not make. -/
def BadFor (key : Seed) : (LocalSpec hs C).Domain → Prop
  | .inr (.inl x) => (∃ tag label bits, x = prims.setupCell (.coinKey tag label bits)) ∨
      ∃ k idx, k ≠ key ∧ x = prims.setupCell (.expand k idx)
  | _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A local computation with no coin call and only the expansions of `key` keeps the last coin
answer `key`. -/
theorem programFlow_localStep_key {α : Type} (key : Seed) (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (BadFor prims key) oa) :
    ∀ n, ProgramFlow prims (fun _ last => last = some key) (Dkg.localStep oa : PartyM
        (RoSpec hs C) C E RealSpec α).run n (some key) := by
  rw [noCall_iff] at h
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n
    rw [localStep_run_pure]
    rfl
  | query_bind t k ih =>
    intro n
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ BadFor prims key t := by
      rcases h.1 with h1 | h1
      · exact h1
      · omega
    rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.localStep_run_query_bind', programFlow_query_bind]
    have hk : ∀ u, IsQueryBoundP (k u) (BadFor prims key) 0 := fun u => by
      have := h.2 u
      simpa only [ht, ↓reduceIte] using this
    have hcoin : ¬ IsCoin prims t := by
      intro hc
      rcases t with _ | x | _
      · exact hc
      · exact ht (Or.inl hc)
      · exact hc
    refine ⟨⟨fun hc => absurd hc hcoin, fun k' hk' => ?_⟩, fun u => ?_⟩
    · rcases t with _ | x | _
      · cases hk'
      · simp only [expandKeyOf] at hk'
        split_ifs at hk' with hx
        obtain ⟨k₀, idx, rfl⟩ := hx
        rw [soundExpansionKey_cell] at hk'
        cases hk'
        by_contra hne
        exact ht (Or.inr ⟨_, idx, fun e => hne (by rw [e]), rfl⟩)
      · cases hk'
    · simpa only [programBudget, programLast, hcoin, ↓reduceIte] using ih u (hk u) n

/-- The flows of a program on a state, from each state. -/
def SFlows {σ α : Type} (p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α)
    (n : ℕ) : Prop := ∀ s, Flows prims (p.run s) n

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Flows.mono {α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} {n m : ℕ}
    (h : Flows prims p n) (hnm : n ≤ m) : Flows prims p m :=
  fun last => (h last).mono prims hnm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Flows.of_classBound {α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    (h : ClassBound prims .challenge p 0) : Flows prims p 0 :=
  fun last => (programFlow_of_noChallenge prims p.run h 0 last).post prims fun _ _ _ => trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Flows.bind {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} {n m : ℕ}
    (hp : Flows prims p n) (hf : ∀ a, some a ∈ support p.run → Flows prims (f a) m) :
    Flows prims (p >>= f) (n + m) := by
  intro last
  rw [OptionT.run_bind, Option.elimM]
  refine ProgramFlow.bind prims (hp last) fun o last' ho _ => ?_
  rcases o with _ | a
  · trivial
  · exact hf a ho last'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.mono {σ α : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α} {n m : ℕ}
    (h : SFlows prims p n) (hnm : n ≤ m) :
    SFlows prims p m := fun s => (h s).mono prims hnm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.of_stateBound {σ α : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : StateBound prims .challenge p 0) :
    SFlows prims p 0 := fun s => Flows.of_classBound prims (h s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.pure {σ α : Type} (a : α) : SFlows prims (pure a : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) 0 :=
  SFlows.of_stateBound prims (StateBound.pure a)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.bind {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β}
    {n m : ℕ} (hp : SFlows prims p n) (hf : ∀ a, SFlows prims (f a) m) :
    SFlows prims (p >>= f) (n + m) := fun s => by
  rw [StateT.run_bind]
  exact Flows.bind prims (hp s) fun a _ => hf a.1 a.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.zero_bind {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n : ℕ} (hp : SFlows prims p 0)
    (hf : ∀ a, SFlows prims (f a) n) :
    SFlows prims (p >>= f) n :=
  (SFlows.bind prims hp hf).mono prims (Nat.zero_add _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.lift {σ α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} {n : ℕ}
    (h : Flows prims p n) :
    SFlows prims (StateT.lift p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) n := fun s => by
  rw [StateT.run_lift]
  exact (Flows.bind prims (m := 0) h fun a _ =>
    Flows.of_classBound prims (ClassBound.pure (a, s))).mono prims (Nat.add_zero _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.foldlM {σ α γ : Type} (f : α → γ → StateT σ (PartyM (RoSpec hs C) C E RealSpec) α)
    (n : ℕ) (hf : ∀ a g, SFlows prims (f a g) n) :
    ∀ (xs : List γ) (a : α), SFlows prims (xs.foldlM f a) (xs.length * n)
  | [], a => by simpa using SFlows.pure prims (σ := σ) a
  | g :: xs, a => by
    rw [List.foldlM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a g).bind prims fun a' => SFlows.foldlM f n hf xs a'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SFlows.mapM {σ α β : Type} (f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β)
    (n : ℕ) :
    ∀ xs : List α, (∀ a ∈ xs, SFlows prims (f a) n) → SFlows prims (xs.mapM f) (xs.length * n)
  | [], _ => by simpa using SFlows.pure prims (σ := σ) ([] : List β)
  | a :: xs, hf => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a (List.mem_cons_self ..)).bind prims fun b => (SFlows.mapM f n xs fun a' ha' =>
        hf a' (List.mem_cons_of_mem _ ha')).bind prims fun bs => SFlows.pure prims (σ := σ) (b :: bs)

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem expandKeyOf_coinKey (tag label : ℕ) (bits : List Bit) :
    expandKeyOf prims (.inr (.inl (prims.setupCell (.coinKey tag label bits)))) = none := by
  simp only [expandKeyOf]
  rw [ite_eq_right]
  rintro ⟨key, idx, h⟩
  cases prims.setupCell_injective h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A coin key and then a computation of its expansions make one coin call. -/
theorem sflows_coinKey_then {γ β : Type} (oa : Seed → OracleComp (LocalSpec hs C) γ)
    (hoa : ∀ key, NoCall (BadFor prims key) (oa key)) (g : γ → RunM (RoSpec hs C) C E RealSpec β)
    (m : ℕ) (hg : ∀ c, SFlows prims (g c) m) :
    SFlows prims (coinKey (signHash prims) K (realCheckBuildingBlocks (signHash prims) K ctx) >>=
        fun key => StateT.lift (Dkg.localStep (oa key)) >>= g) (1 + m) := by
  unfold coinKey
  simp only [bind_assoc]
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims StateBound.get) fun state => ?_
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims
    (coin_bound (c := .challenge) prims K ctx nofun 2)) fun values => ?_
  intro s last
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  change ProgramFlow prims _ ((Dkg.localStep (liftStreams (C := C)
    (prims.real.coinKey state.tag state.label _)) >>= _).run) _ _
  rw [localStep_setup_bind_run prims (.coinKey state.tag state.label
    (values.flatMap fun v => List.ofFn (K.encode v))) _ rfl, programFlow_query_bind]
  refine ⟨⟨fun _ => by omega, fun key h => ?_⟩, fun u => ?_⟩
  · rw [expandKeyOf_coinKey] at h
    cases h
  have hcoin : IsCoin prims (.inr (.inl (prims.setupCell (.coinKey state.tag state.label
      (values.flatMap fun v => List.ofFn (K.encode v)))))) := ⟨_, _, _, rfl⟩
  simp only [programBudget, programLast, hcoin, ↓reduceIte, answerKey, seedAnswer_setupCell]
  rw [OptionT.run_bind, Option.elimM, show 1 + m - 1 = 0 + m by omega]
  refine ProgramFlow.bind prims (programFlow_localStep_key prims _ (oa _) (hoa _) 0)
    fun o last' _ _ => ?_
  rcases o with _ | c
  · trivial
  · exact hg c s last'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The search of a challenge calls `H` only on the expansions of its key. -/
theorem noCall_findChallenge_key (key : Seed) :
    ∀ tries index, NoCall (BadFor prims key) (findChallenge (signHash prims) K key tries index) := by
  intro tries
  induction tries with
  | zero => intro index; exact noCall_pure _ _
  | succ tries ih =>
    intro index
    unfold findChallenge
    refine noCall_bind _ ?_ fun r => ?_
    · change NoCall _ (liftStreams (prims.real.expand key index))
      rw [prims.expand_eq]
      simp only [liftStreams, simulateQ_map]
      refine noCall_map _ _ (noCall_query _ _ ?_)
      rintro (⟨tag, label, bits, h⟩ | ⟨k, idx, hne, h⟩)
      · cases prims.setupCell_injective h
      · have h' := prims.setupCell_injective h
        simp only [SetupQuery.expand.injEq] at h'
        exact hne h'.1.symm
    · dsimp only
      generalize Classical.propDecidable (elementOfHash K r ≠ 0 ∧ elementOfHash K r ≠ 1) = d
      rcases d with ⟨_ | _, _⟩
      · exact ih _
      · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A challenge makes one coin call. -/
theorem sflows_challenge :
    SFlows prims (challenge (signHash prims) K (realCheckBuildingBlocks (signHash prims) K ctx)) 1 := by
  unfold challenge
  refine (sflows_coinKey_then prims K ctx (fun key => findChallenge (signHash prims) K key
    challengeTries 0) (fun key => noCall_findChallenge_key prims K key _ _) _ 0 fun o => ?_).mono
      prims (by omega)
  rcases o with _ | r
  · exact SFlows.of_stateBound prims (StateBound.lift_zero prims ClassBound.failure)
  · exact SFlows.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The check of tuples of the count `count` makes at most `halvings count + 2` coin calls. -/
theorem sflows_check (tuples : List (Tuple C)) :
    SFlows prims (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx)
      tuples) (halvings (tuples.map (·.count)).sum + 2) := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact (SFlows.pure prims _).mono prims (Nat.zero_le _)
  have hs : sliceBits ≤ halvings (tuples.map (·.count)).sum := by unfold halvings; omega
  unfold expand
  refine (sflows_coinKey_then prims K ctx (fun key => (List.range (coins (tuples.map
      (·.count)).sum)).mapM fun k => elementOfHash K <$> (signHash prims).expand key k)
    (fun key => noCall_mapM _ _ _ fun k => noCall_map _ _ ?_) _
    ((List.range sliceBits).length * 1 + ((List.range (halvings (tuples.map
        (·.count)).sum - sliceBits)).length * 1 +
      (1 + 0))) fun τ => ?_).mono prims (by simp; omega)
  · change NoCall _ (liftStreams (prims.real.expand key k))
    rw [prims.expand_eq]
    simp only [liftStreams, simulateQ_map]
    refine noCall_map _ _ (noCall_query _ _ ?_)
    rintro (⟨tag, label, bits, h⟩ | ⟨k', idx, hne, h⟩)
    · cases prims.setupCell_injective h
    · have h' := prims.setupCell_injective h
      simp only [SetupQuery.expand.injEq] at h'
      exact hne h'.1.symm
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims (StateBound.lift_zero prims
      (ClassBound.require _))) fun _ => ?_
  refine SFlows.bind prims (SFlows.foldlM prims _ 1 (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    refine SFlows.zero_bind prims (SFlows.of_stateBound prims (extendMult_bound
        (c := .challenge) prims K ctx nofun _)) fun _ => ?_
    exact (SFlows.bind prims (sflows_challenge prims K ctx) fun _ => SFlows.pure prims _).mono prims
      (by omega)
  rcases v with ⟨xs, ys, D⟩
  refine SFlows.bind prims (SFlows.foldlM prims _ 1 (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨A, B, D⟩
    refine SFlows.zero_bind prims (SFlows.of_stateBound prims (extendMult_bound
        (c := .challenge) prims K ctx nofun _)) fun _ => ?_
    exact (SFlows.bind prims (sflows_challenge prims K ctx) fun _ => SFlows.pure prims _).mono prims
      (by omega)
  rcases v with ⟨A, B, D⟩
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims
    (prssRandomness_bound (c := .challenge) prims ctx _ (noCall_elementCodec prims K nofun) _ _))
      fun w => ?_
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims (extendMult_bound
      (c := .challenge) prims K ctx nofun _)) fun q => ?_
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims
    (prssRandomness_bound (c := .challenge) prims ctx _ (noCall_bitCodec prims nofun) _ _))
      fun salts => ?_
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims
    ((compareDigests_bound (c := .challenge) prims ctx _).mono (by simp [digestCost]))) fun _ => ?_
  refine SFlows.bind prims (sflows_challenge prims K ctx) fun _ => ?_
  exact SFlows.zero_bind prims (SFlows.of_stateBound prims (StateBound.lift_zero prims
      (openSh_bound prims K ctx _ _))) fun _ =>
    SFlows.of_stateBound prims (StateBound.lift_zero prims (ClassBound.require _))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `runJobs` is its head, then `verify` and `output`. -/
theorem runJobs_head {κ : Type} {G : OracleSpec κ} (bb : RunBuildingBlocks (RoSpec hs C) C E G)
    (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    runJobs K bb jobs inputs = runJobsHead K bb jobs inputs >>= fun h => bb.verify h.1 >>= fun _ =>
      bb.output h.2.1 h.2.2.1 >>= fun opened =>
        pure (h.2.2.2.zipIdx.map fun (width, k) => vector width fun g => opened
            ((h.2.2.2.take k).sum + g)) := by
  simp only [runJobs, runJobsHead, bind_assoc, pure_bind]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head of a batch makes no call outside the class `stream`. -/
theorem runJobsHead_bound {c : HashClass} (hc : c ≠ .stream) (mode : ReshareMode)
    (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    StateBound prims c (runJobsHead K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold runJobsHead
  refine StateBound.zero_bind prims (StateBound.foldlM _ 0 (fun v layer => ?_) _ _ |>.mono
      (by simp)) fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact StateBound.bind_zero prims (mult_bound prims K ctx hc mode _ _ _) fun _ =>
      StateBound.pure _
  rcases v with ⟨wires, tuples⟩
  refine StateBound.zero_bind prims (?_ : StateBound prims c
      ((realRunBuildingBlocks (signHash prims) K ctx mode).rerand _ _) 0) fun v' => StateBound.pure _
  unfold realRunBuildingBlocks
  exact StateBound.zero_bind prims (prssRandomness_bound prims ctx _ (noCall_bitCodec prims hc) _ _)
    fun _ => reshare_bound prims K ctx _ _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The counts of the tuples of the head of a batch sum to the tuple count of its circuits. -/
theorem sum_headCounts (jobs : List Circuit) : (headCounts jobs).sum = tupleCount jobs := by
  rw [headCounts, List.sum_append, List.sum_singleton, tupleCount_eq]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A run of a batch of circuits with at most `M` halving steps in its check makes at most `M + 2`
coin calls. -/
theorem flows_runJobs (mode : ReshareMode) (jobs : List Circuit) (inputs : List
    (C.Term → List Bit)) (L tg M : ℕ)
    (hM : halvings (tupleCount jobs) ≤ M) :
    Flows prims ((runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs).run
      ⟨fun _ => [], L, tg⟩) (M + 2) := by
  rw [runJobs_head, StateT.run_bind]
  refine (Flows.bind prims (n := 0) (m := M + 2) (Flows.of_classBound prims
    (runJobsHead_bound prims K ctx (c := .challenge) nofun mode jobs inputs _))
    fun h hh => ?_).mono prims (by omega)
  obtain ⟨-, hcount⟩ := runJobsHead_support (signHash prims) K ctx mode jobs inputs L tg h hh
  have hsum : (h.1.1.map (·.count)).sum = tupleCount jobs := by rw [hcount, sum_headCounts]
  refine ((SFlows.bind prims (sflows_check prims K ctx h.1.1) fun _ => SFlows.zero_bind prims
    (SFlows.of_stateBound prims (StateBound.lift (openRep_bound (c := .challenge) prims K ctx _ _) |>.mono
      (by simp [copyCost]))) fun _ => SFlows.pure prims _) h.2).mono prims ?_
  rw [hsum]
  omega

end Blocks

/-! ## The coin calls of one ceremony and the ledger -/

section Ceremony

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The coin keys of one batch at one operator, `R + 2` for the most halving steps `R` of a
batch. -/
def batchCoins (circuits : Circuits) (settings : Settings) : ℕ :=
  maxBatch circuits settings (fun jobs => halvings (tupleCount jobs)) + 2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A call in a class is a counted call. -/
theorem counted_of_inClass {c : HashClass} {t : (LocalSpec hs C).Domain}
    (h : InClass prims c t) : prims.Counted t := by
  rcases t with _ | x | _
  · exact h.elim
  · rcases h with ⟨q, rfl, -⟩ | ⟨-, hn, -⟩
    · change (prims.fixed (prims.setupCell q)).isNone
      rw [prims.fixed_setupCell]
      rfl
    · exact hn
  · trivial

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A full real batch with at most `M` halving steps in its check makes at most `M + 2` coin
calls. -/
theorem sflows_realBatch (ctx : Context C) (parameter : PublicParam) (js : List Job) (M : ℕ)
    (hM : halvings (tupleCount (js.map (circuits parameter ·.kind))) ≤ M) :
    SFlows prims (realBatch (signHash prims) K circuits settings.mode ctx parameter js) (M + 2) := by
  unfold realBatch
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims StateBound.get) fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine SFlows.zero_bind prims (SFlows.of_stateBound prims (StateBound.lift_zero prims
    ((ClassBound.mapM _ 0 (fun job => inputShares_bound (c := .challenge) prims _ nofun job) _).mono
        (by simp)))) fun inputs => ?_
  refine (SFlows.bind prims (m := 0) (SFlows.lift prims (flows_runJobs prims K ctx settings.mode _
      inputs label k M hM)) fun r => ?_).mono prims (by omega)
  rcases r with ⟨outputs, state⟩
  exact SFlows.zero_bind prims (SFlows.of_stateBound prims (StateBound.set _)) fun _ =>
    SFlows.pure prims _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin calls of one honest operator in one ceremony of admissible jobs.
From each counter pair and each last coin answer, the program `ceremonyRun` makes at most
`batchCoins` coin calls for each batch, and each of its expansion calls has the key of its last
coin call, on every path, an abort included. -/
theorem flows_ceremonyRun (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job)
    (hadm : AdmissibleJobs circuits settings jobs)
    (st : ℕ × ℕ) :
    Flows prims ((ceremonyRun prims.hash K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks prims.hash K ctx settings.mode) i keys jobs :
        StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _).run st)
      ((chunks settings.batchSize jobs).length * batchCoins circuits settings) := by
  have e : (fun ctx (_ : ℕ) (_ : List Job) => realRunBuildingBlocks (G := RealSpec) prims.hash K ctx
      settings.mode) = fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode := by
    funext ctx _ _
    exact (realRunBuildingBlocks_withLanes K ctx settings.mode).symm
  have e' : ceremonyRun (G := RealSpec) prims.hash K circuits settings =
      ceremonyRun (signHash prims) K circuits settings :=
    (ceremonyRun_withLanes K circuits settings).symm
  rw [e, e', CheckTiming.ceremonyRun_run_keys,
    show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
      prssSetup_withLanes]
  refine (Flows.bind prims (n := 0) (m := (chunks settings.batchSize jobs).length * batchCoins
      circuits settings)
    (Flows.of_classBound prims (prssSetup_bound (c := .challenge) prims nofun i)) fun prss _ =>
      ?_).mono prims (by omega)
  exact (Flows.bind prims (m := 0) (SFlows.mapM prims _ _ _ (fun js hjs => sflows_realBatch prims
      K circuits settings _ _ js _ (hadm keys.publicParam js hjs).2) st) fun p _ =>
        Flows.of_classBound prims (ClassBound.pure _)).mono prims
    (by unfold batchCoins; omega)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin calls of the program of one honest operator in one ceremony of admissible jobs. -/
theorem flows_ceremonyProgram (i : C.Party) {σ : Type} (s : CeremonyStart C σ)
    (hadm : AdmissibleJobs circuits settings s.jobs) :
    Flows prims (ceremonyProgram prims K circuits settings i s)
      ((chunks settings.batchSize s.jobs).length * batchCoins circuits settings) := by
  unfold ceremonyProgram
  rcases s.keys i with _ | keys
  · exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
  · refine (Flows.bind prims (m := 0) (flows_ceremonyRun prims K circuits settings i keys s.jobs
      hadm s.counters) fun p _ => ?_).mono prims (by omega)
    rcases p with ⟨_ | outputs, st⟩
    · exact Flows.of_classBound prims ClassBound.failure
    · exact Flows.of_classBound prims (ClassBound.pure _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The ledger of the coin keys and of the expansion keys for one phase.
An adversary with `step` counted calls in a round and honest programs with the coin budgets
`budget` add at most `fuel * step + ∑ j, budget j` charged inputs and `∑ j, budget j` expansion
keys. -/
theorem phase_soundCache (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step fuel : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) (st : net.State)
    {α : Type} (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) (budget : C.Party → ℕ)
    (hp : ∀ j, j ∉ D.1 → Flows prims (program j) (budget j)) (w : StreamState hs C)
    (seen : Finset ι) (keys : Finset Seed) (hs : SoundCache prims 0 w.1 seen keys) :
    ∀ r ∈ support ((simulateQ (streamWorld prims D)
        (executePhase worldRoles D net fuel st program)).run w),
      ∃ (seen' : Finset ι) (keys' : Finset Seed), SoundCache prims 0 r.2.1 seen' keys' ∧
        seen'.card ≤ seen.card + fuel * step + ∑ j, budget j ∧
          keys'.card ≤ keys.card + ∑ j, budget j :=
  simulateQ_soundCache prims D _ _ _ ∅ w seen keys
    (ownAdds_executePhase prims .challenge D net step (fun s m => (hround s m).of_imp fun _ h =>
        counted_of_inClass prims h)
      fuel st program)
    (worldFlow_executePhase prims D net fuel st program budget hp ∅) (Finset.empty_subset _) hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem sum_batchCoins (batches : ℕ) :
    ∑ _j : C.Party, batches * batchCoins circuits settings = coinKeysOf circuits settings C
        batches := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold coinKeysOf batchCoins
  ring

omit [Fintype E] [DecidableEq E] in
/-- `LedgerSound`. -/
theorem ledgerSound : LedgerSound prims K circuits settings := by
  intro D net step rounds hround coins keys c world hadm ⟨seen, ekeys, hs, hseen, hkeys⟩ r hr
  obtain ⟨seen', keys', h', hc', hk'⟩ := phase_soundCache prims D net step rounds hround
      c.adversary _ _
    (fun j _ => flows_ceremonyProgram prims K circuits settings j c hadm) world seen ekeys hs r hr
  rw [sum_batchCoins] at hc' hk'
  exact ⟨seen', keys', h', by omega, by omega⟩

end Ceremony

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
