module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndProvenance
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts

/-!
# The stream cells at the end of the game with a table

The stream cells of the public cache grow by at most one for each call of `Adds prims .stream`.
A walk of the game moves the potential `CellPot`, the cells and the cost of the runs that remain.
A ceremony draws only under the at most `termCount + n` keys of its own setup. So `cellsCount`
proves `CellsCount`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open DigestBudgets (ClassBound StateBound)
open Draws (NoBad NoBadS)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit (Entry Table entryName tableFresh)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] wrongOutput

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
      (runLimit : ℕ)

/-! ## The stream cells of the public cache -/

section CellsWorld

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

open FirstCounts (Within Adds)

omit [DecidableEq ι] in
/-- A hidden draw of the ideal joint world keeps the public cache. -/
theorem jointHidden_hash (x : KeyName C × Seed) (s : KeyJointState hs C) :
    ∀ r ∈ support ((jointHidden prims false x).run s), r.2.hash = s.hash := by
  intro r hr
  rcases hk : s.keys x with _ | v
  · simp only [jointHidden, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, StateT.run_mk, hk,
      support_map,
      Set.mem_image] at hr
    obtain ⟨v, -, rfl⟩ := hr
    rfl
  · simp only [jointHidden, StateT.run_mk, hk, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl

/-- A call of the ideal joint world adds at most one stream cell to the public cache, and only if it
is a call of `Adds prims .stream`. -/
theorem jointKeyWorld_cells (t : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) :
    ∀ r ∈ support ((jointKeyWorld prims D false t).run s), ∃ key, ∀ x, GameCount.CellIn prims .stream x →
      r.2.hash x ≠ none → s.hash x ≠ none ∨ (Adds prims .stream t ∧ x = key) := by
  intro r hr
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  show ∃ key, ∀ x, GameCount.CellIn prims .stream x → p.2.hash x ≠ none → s.hash x ≠ none ∨
      (Adds prims .stream t ∧ x = key)
  have hlocal : ∀ (u : (LocalSpec hs C).Domain) (p' : (LocalSpec hs C).Range u × KeyJointState hs C),
      (InClass prims .stream u → Adds prims .stream t) → p' ∈ support ((onJointHash
          (prims.localAnswer u)).run s) →
        ∃ key, ∀ x, GameCount.CellIn prims .stream x → p'.2.hash x ≠ none → s.hash x ≠ none ∨
            (Adds prims .stream t ∧ x = key) :=
      fun u p hu hp' => by
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    obtain ⟨key, hkey⟩ := FirstCounts.localAnswer_cells prims .stream u s.hash z hz
    exact ⟨key, fun x hx hzx => (hkey x hx hzx).imp_right fun h => ⟨hu h.1, h.2⟩⟩
  rcases t with ((u | q | x) | ⟨q, v⟩) | (u | q | x)
  · exact hlocal (.inl u) p id (by rw [← jointLocal_false]; exact hp)
  · exact hlocal (.inr (.inl q)) p id (by rw [← jointLocal_false]; exact hp)
  · exact hlocal (.inr (.inr x)) p id (by rw [← jointLocal_false]; exact hp)
  · have hp' : p ∈ support ((onJointHash (prims.programAnswer ⟨q, v⟩)).run s) := by
      rw [← jointProgram_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    obtain ⟨key, hkey⟩ := FirstCounts.programAnswer_cells prims ⟨q, v⟩ s.hash z hz
    exact ⟨key, fun x _ hx => (hkey x hx).imp_right fun h => ⟨trivial, h⟩⟩
  · exact hlocal (.inl u) p id (by rw [← jointLocal_false]; exact hp)
  · exact hlocal (.inr (.inl q)) p id (by rw [← jointLocal_false]; exact hp)
  · by_cases hh : Hidden D x.1.1
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = (do
          let h ← jointHidden prims false x.1
          pure (prims.aes.eval (aesKey h) x.2)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      refine ⟨prims.streamCell x.1.2, fun y _ hy => Or.inl ?_⟩
      rwa [← jointHidden_hash prims x.1 s w hw]
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = jointLocal prims false
        (.inr (.inr x)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      exact hlocal (.inr (.inr x)) p id (by rw [← jointLocal_false]; exact hp)

/-- One call of the ideal joint world keeps the stream cells within one more cell for a call of
`Adds prims .stream`. -/
theorem jointKeyWorld_within (t : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) (k : ℕ)
    (hs : Within prims .stream s.hash k) :
    ∀ r ∈ support ((jointKeyWorld prims D false t).run s), Within prims .stream r.2.hash
        (k + if Adds prims .stream t then 1 else 0) := by
  intro r hr
  obtain ⟨key, hkey⟩ := jointKeyWorld_cells prims D t s r hr
  obtain ⟨cells, hcard, hcover⟩ := hs
  split_ifs with ht
  · refine ⟨insert key cells, (Finset.card_insert_le _ _).trans (by omega), fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (hcover x hx h)
    · exact Finset.mem_insert_self _ _
  · refine ⟨cells, by omega, fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨h, _⟩
    · exact hcover x hx h
    · exact absurd h ht

/-- A computation of the world with at most `n` calls of `Adds prims .stream` adds at most `n` stream
cells in the ideal joint world. -/
theorem simulateQ_jointWithin {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ n, IsQueryBoundP oa (Adds prims .stream) n → ∀ s k, Within prims .stream s.hash k →
      ∀ r ∈ support ((simulateQ (jointKeyWorld prims D false) oa).run s), Within prims .stream r.2.hash
          (k + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ s k hs r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hs.mono (Nat.le_add_right _ _)
  | query_bind t f ih =>
    intro n hn s k hs r hr
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    refine (ih y.1 _ (hn.2 y.1) y.2 _ (jointKeyWorld_within prims D t s k hs y hy) r hr).mono ?_
    split_ifs with ht
    · have := hn.1.resolve_left (not_not.2 ht)
      omega
    · omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The stream cells of a cache within `k` inputs are at most `k`. -/
theorem streamCells_card_le (cache : hs.QueryCache) (k : ℕ) (h : Within prims .stream cache k) :
    (UsedHit.streamCells prims cache).card ≤ k := by
  obtain ⟨cells, hcard, hcover⟩ := h
  refine le_trans ?_ hcard
  refine Finset.card_le_card_of_injOn (fun key => prims.streamCell key) (fun key hkey => ?_)
    (fun a _ b _ hab => streamCell_injective prims hab)
  exact hcover _ ((cellInClass_setupCell prims .stream (.streamKey key)).2 rfl)
    (by simpa [UsedHit.streamCells] using hkey)

end CellsWorld

/-! ## The walk of the stream cells through the game -/

section CellsMoves

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition) (runLimit : ℕ) (cost : Tree → ℕ)

open FirstCounts (Within Adds remaining)

/-- The potential of the walk.
The stream cells lie within `k₀` inputs, and `k₀` with the cost of the runs that remain is at
most `k`. -/
def CellPot {σ : Type} (k : ℕ) (s : RealState C σ) (w : KeyJointState hs C) : Prop :=
  ∃ k₀, Within prims .stream w.hash k₀ ∧ k₀ + remaining runLimit cost s.runs ≤ k

/-- A computation of the game that moves the potential `CellPot k` to `CellPot (k + n)` in the ideal
joint world. -/
def JMoves {σ α : Type} (n : ℕ) (m : WorldM hs C σ α) : Prop :=
  ∀ k s w, CellPot prims runLimit cost k s w →
    ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false) (m.run s)).run w), CellPot prims runLimit
        cost (k + n) z.1.2 z.2

variable {prims D runLimit cost}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cellPot_mono {σ : Type} {k k' : ℕ} {s : RealState C σ} {w : KeyJointState hs C}
    (h : CellPot prims runLimit cost k s w)
    (hk : k ≤ k') : CellPot prims runLimit cost k' s w := by
  obtain ⟨k₀, hw, hle⟩ := h
  exact ⟨k₀, hw, by omega⟩

theorem jmoves_mono {σ α : Type} {n n' : ℕ} {m : WorldM hs C σ α}
    (h : JMoves prims D runLimit cost n m) (hn : n ≤ n') :
    JMoves prims D runLimit cost n' m := fun k s w hs z hz =>
  cellPot_mono (h k s w hs z hz) (by omega)

theorem jmoves_pure {σ α : Type} (a : α) : JMoves prims D runLimit cost 0
    (pure a : WorldM hs C σ α) := by
  intro k s w hs z hz
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

theorem jmoves_bind {σ α β : Type} {n l : ℕ} {x : WorldM hs C σ α} {f : α → WorldM hs C σ β}
    (hx : JMoves prims D runLimit cost n x) (hf : ∀ a, JMoves prims D runLimit cost l (f a)) :
    JMoves prims D runLimit cost (n + l) (x >>= f) := by
  intro k s w hs z hz
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have := hf y.1.1 (k + n) y.1.2 y.2 (hx k s w hs y hy) z hz
  rwa [Nat.add_assoc] at this

theorem jmoves_get_bind {σ β : Type} {n : ℕ} {f : RealState C σ → WorldM hs C σ β}
    (hf : ∀ s, JMoves prims D runLimit cost n (f s)) : JMoves prims D runLimit cost n
        (get >>= f) := by
  intro k s w hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s k s w hs z hz

theorem jmoves_lift {σ α : Type} {n : ℕ} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : IsQueryBoundP oa (Adds prims .stream) n) :
    JMoves prims D runLimit cost n (StateT.lift oa : WorldM hs C σ α) := by
  intro k s w hs z hz
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, mem_support_bind_iff,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨k₀, hw, hle⟩ := hs
  exact ⟨k₀ + n, simulateQ_jointWithin prims D oa n h w k₀ hw y hy, by dsimp only; omega⟩

theorem jmoves_modify {σ : Type} (f : RealState C σ → RealState C σ) (hf : ∀ s,
    (f s).runs = s.runs) :
    JMoves prims D runLimit cost 0 (modify f : WorldM hs C σ Unit) := by
  intro k s w hs z hz
  simp only [StateT.run_modify, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨k₀, hw, hle⟩ := hs
  exact ⟨k₀, hw, by simpa only [hf, Nat.add_zero] using hle⟩

theorem jmoves_map {σ α β : Type} {n : ℕ} {x : WorldM hs C σ α} (g : α → β)
    (hx : JMoves prims D runLimit cost n x) :
    JMoves prims D runLimit cost n (g <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact jmoves_mono (jmoves_bind hx fun _ => jmoves_pure _) (by omega)

theorem jmoves_get {σ : Type} : JMoves prims D runLimit cost 0 (get : WorldM hs C σ _) := by
  have h := jmoves_get_bind (prims := prims) (D := D) (runLimit := runLimit) (cost := cost)
    (f := fun s : RealState C σ => (pure s : WorldM hs C σ _)) fun _ => jmoves_pure _
  rwa [bind_pure] at h

theorem jmoves_simulateQ {σ κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (WorldM hs C σ))
    (p : κ → Prop) (h : ∀ q, JMoves prims D runLimit cost (if p q then 1 else 0) (impl q))
    {α : Type} (oa : OracleComp spec α) :
    ∀ n, IsQueryBoundP oa p n → JMoves prims D runLimit cost n (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    rw [simulateQ_pure]
    exact jmoves_mono (jmoves_pure _) (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    refine jmoves_mono (jmoves_bind (h q) fun y => ih y _ (hn.2 y)) ?_
    split_ifs with hq
    · have := hn.1.resolve_left (not_not.2 hq)
      omega
    · omega

end CellsMoves

/-! ## The stream cells of the honest operators on the network -/

section CellsNet

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C) (D : C.Coalition)

open FirstCounts (Within Adds)

/-- The cell of class `stream` that a local call of an operator can add. -/
def honestCell : (LocalSpec hs C).Domain → ι
  | .inl _ => prims.streamCell zeroSeed
  | .inr (.inl q) => q
  | .inr (.inr x) => prims.streamCell x.1.2

/-- The stream cells of an operator after a call. -/
def cellAdd : (PartySpec (RoSpec hs C) C E RealSpec).Domain → Finset (ι) → Finset (ι)
  | .inl (.inl t), Q => if InClass prims .stream t then insert (honestCell prims t) Q else Q
  | _, Q => Q

/-- Each path of `oa` keeps the stream cells of its calls, with the cells `Q` at the start, in a set
of at most `b` cells. -/
def KeyThen (b : ℕ) {α : Type} (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) : Finset
    (ι) → Prop :=
  OracleComp.construct (C := fun _ => Finset (ι) → Prop) (fun _ Q => Q.card ≤ b)
    (fun t _ ih Q => Q.card ≤ b ∧ ∀ u, ih u (cellAdd prims t Q)) oa

omit [∀ t, SampleableType (hs.Range t)] in
theorem keyThen_query_bind (b : ℕ) {α : Type} (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain)
    (k : (PartySpec (RoSpec hs C) C E RealSpec).Range t → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) (Q : Finset (ι)) :
    KeyThen prims b (liftM (OracleSpec.query t) >>= k) Q ↔ Q.card ≤ b ∧ ∀ u, KeyThen prims b (k u)
        (cellAdd prims t Q) := Iff.rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem keyThen_card (b : ℕ) {α : Type} (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α)
    (Q : Finset (ι))
    (h : KeyThen prims b oa Q) : Q.card ≤ b := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact h
  | query_bind t k _ => exact ((keyThen_query_bind prims b t k Q).1 h).1

omit [∀ t, SampleableType (hs.Range t)] in
theorem subset_cellAdd (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain) (Q : Finset
    (ι)) : Q ⊆ cellAdd prims t Q := by
  rcases t with (t | _) | _
  · show Q ⊆ (if InClass prims .stream t then insert (honestCell prims t) Q else Q)
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl

/-- An honest local call of the ideal joint world adds at most its own stream cell. -/
theorem jointKeyWorld_honestCell (q : (LocalSpec hs C).Domain) (s : KeyJointState hs C) :
    ∀ r ∈ support ((jointKeyWorld prims D false (.inr q)).run s), ∀ x, GameCount.CellIn prims .stream x →
      r.2.hash x ≠ none → s.hash x ≠ none ∨ (InClass prims .stream q ∧ x = honestCell prims q) := by
  intro r hr
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  show ∀ x, GameCount.CellIn prims .stream x → p.2.hash x ≠ none → s.hash x ≠ none ∨
      (InClass prims .stream q ∧ x = honestCell prims q)
  rcases q with u | q | x
  · have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inl u))).run s) := by
      rw [← jointLocal_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    obtain ⟨key, hkey⟩ := FirstCounts.localAnswer_cells prims .stream (.inl u) s.hash z hz
    intro x hx hzx
    exact (hkey x hx hzx).imp_right fun h => h.1.elim
  · have hp' : p ∈ support ((onJointHash (prims.hashAnswer q)).run s) := by
      rw [← jointHash_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    intro x hx hzx
    rcases FirstCounts.hashAnswer_cells prims q s.hash z hz x hzx with h | rfl
    · exact Or.inl h
    · refine Or.inr ⟨?_, rfl⟩
      simpa [InClass] using hx
  · by_cases hh : Hidden D x.1.1
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = (do
          let h ← jointHidden prims false x.1
          pure (prims.aes.eval (aesKey h) x.2)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      intro y _ hy
      left
      rwa [← jointHidden_hash prims x.1 s w hw]
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = jointLocal prims false
        (.inr (.inr x)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inr (.inr x)))).run s) := by
        rw [← jointLocal_false]; exact hp
      obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
      change z ∈ support ((prims.prgAnswer x).run s.hash) at hz
      unfold Primitives.prgAnswer at hz
      rw [StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨p', hp'', hz⟩ := hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      intro y _ hy
      rcases FirstCounts.hashAnswer_cells prims _ s.hash p' hp'' y hy with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨rfl, rfl⟩

/-- The stream cells of the world lie in `H`. -/
def CellsIn (H : Finset (ι)) (w : KeyJointState hs C) : Prop :=
  ∀ x, GameCount.CellIn prims .stream x → w.hash x ≠ none → x ∈ H

/-- A computation of the world with at most `n` calls of `Adds prims .stream` adds at most `n` cells to a
set that holds the stream cells. -/
theorem simulateQ_cellsIn {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ n, IsQueryBoundP oa (Adds prims .stream) n → ∀ H w, CellsIn prims H w →
      ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false) oa).run w),
        ∃ H', H ⊆ H' ∧ H'.card ≤ H.card + n ∧ CellsIn prims H' z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ H w hw z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨H, subset_rfl, by omega, hw⟩
  | query_bind t f ih =>
    intro n hn H w hw z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨key, hkey⟩ := jointKeyWorld_cells prims D t w y hy
    by_cases ht : Adds prims .stream t
    · have hn1 := hn.1.resolve_left (not_not.2 ht)
      have hk := hn.2 y.1
      simp only [ht, ↓reduceIte] at hk
      obtain ⟨H', hsub, hcard, hH'⟩ := ih y.1 _ hk (insert key H) y.2 (fun x hx hyx =>
        (hkey x hx hyx).elim (fun h => Finset.mem_insert_of_mem
            (hw x hx h)) fun h => h.2 ▸ Finset.mem_insert_self _ _) z hz
      refine ⟨H', (Finset.subset_insert _ _).trans hsub, ?_, hH'⟩
      have := Finset.card_insert_le key H
      omega
    · have hk := hn.2 y.1
      simp only [ht, ↓reduceIte] at hk
      exact ih y.1 _ hk H y.2 (fun x hx hyx =>
        (hkey x hx hyx).elim (fun h => hw x hx h) fun h => absurd h.1 ht) z hz

/-- The continuation of a stopped program keeps its stream cells in a set of at most `b` cells. -/
def StepKey (b : ℕ) (Q : Finset (ι)) {α : Type} : Step (RoSpec hs C) C E RealSpec α → Prop
  | .wait _ resume => ∀ inbox, KeyThen prims b (resume inbox) Q
  | _ => True

/-- The local steps of an honest operator add only its own stream cells. -/
theorem advance_cells (b : ℕ) (H : Finset (ι)) {α : Type} (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) (Option α)) :
    ∀ Q w, KeyThen prims b oa Q → (∀ x, GameCount.CellIn prims .stream x → w.hash x ≠ none → x ∈ H ∨ x ∈ Q) →
      ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false) (free (advance oa))).run w),
        ∃ Q', Q ⊆ Q' ∧ Q'.card ≤ b ∧ (∀ x, GameCount.CellIn prims .stream x → z.2.hash x ≠ none → x ∈ H ∨
            x ∈ Q') ∧
          StepKey prims b Q' z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure out =>
    intro Q w h hw z hz
    simp only [advance_pure, free, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Q, subset_rfl, keyThen_card prims b _ Q h, hw, trivial⟩
  | query_bind t k ih =>
    intro Q w h hw z hz
    rw [keyThen_query_bind] at h
    rcases t with (q | outbox) | input
    · change z ∈ support ((simulateQ (jointKeyWorld prims D false) (free (OracleComp.lift
        (OracleSpec.query (spec := LocalSpec hs C) q) >>= fun r => advance (k r)))).run w) at hz
      simp only [free, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [simulateQ_HasQuery_query] at hy
      have hy' : ∀ x, GameCount.CellIn prims .stream x → y.2.hash x ≠ none → x ∈ H ∨ x ∈ cellAdd prims (E := E)
          (.inl (.inl q)) Q := by
        intro x hx hyx
        rcases jointKeyWorld_honestCell prims D q w y hy x hx hyx with h' | ⟨hq, rfl⟩
        · exact (hw x hx h').imp_right fun h'' => subset_cellAdd prims _ Q h''
        · right
          simp only [cellAdd, hq, ↓reduceIte]
          exact Finset.mem_insert_self _ _
      obtain ⟨Q', hQ', hcard, hz', hstep⟩ := ih y.1 _ y.2 (h.2 y.1) hy' z hz
      exact ⟨Q', (subset_cellAdd prims _ Q).trans hQ', hcard, hz', hstep⟩
    · change z ∈ support ((simulateQ (jointKeyWorld prims D false) (free (pure
        (Step.wait outbox k)))).run w) at hz
      simp only [free, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨Q, subset_rfl, h.1, hw, fun inbox => h.2 inbox⟩
    · exact input.elim

/-- A sequence of computations keeps an invariant on the world and a family `Qs`, when each
computation keeps it with a new member at its index.
The member at an index is the start member until the computation of that index. -/
theorem sequenceFin_inv {β X : Type} : ∀ {m : ℕ} (I : (Fin m → X) → KeyJointState hs C → Prop)
    (P : Fin m → β → X → Prop)
    (f : Fin m → OracleComp (WorldSpec (RoSpec hs C)) β) (Q₀ : Fin m → X),
    (∀ j Qs w, I Qs w → Qs j = Q₀ j → ∀ y ∈ support ((simulateQ (jointKeyWorld prims D false)
        (f j)).run w),
      ∃ x, I (Function.update Qs j x) y.2 ∧ P j y.1 x) →
    ∀ w, I Q₀ w → ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false)
        (OverPermutation.sequenceFin f)).run w),
      ∃ Qs', I Qs' z.2 ∧ ∀ j, P j (z.1 j) (Qs' j)
  | 0, I, P, f, Q₀, _, w, hw, z, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Q₀, hw, fun j => j.elim0⟩
  | m + 1, I, P, f, Q₀, hf, w, hw, z, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, v, hv, rfl⟩ := hz
    obtain ⟨x₀, hI, hP⟩ := hf 0 Q₀ w hw rfl y hy
    have e : Function.update Q₀ 0 x₀ = Fin.cons (α := fun _ => X) x₀ (Fin.tail Q₀) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp [Fin.tail]
    rw [e] at hI
    obtain ⟨Qt, hQt, hPt⟩ := sequenceFin_inv (fun Qt w => I (Fin.cons (α := fun _ => X) x₀ Qt) w)
      (fun i => P i.succ) (fun i => f i.succ) (Fin.tail Q₀) (fun i Qt w' hw' hi y' hy' => by
        obtain ⟨x, hx, hPx⟩ := hf i.succ _ w' hw' (by simpa [Fin.tail] using hi) y' hy'
        refine ⟨x, ?_, hPx⟩
        rwa [Fin.cons_update]) y.2 hI v hv
    refine ⟨Fin.cons (α := fun _ => X) x₀ Qt, hQt, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hP
    · simpa using hPt i

/-- The stream cells lie in `H`.
The cells of each honest operator lie in `H` and are at most `b`, and `H` has at most `c` cells
beyond the cells of the honest operators. -/
def NetCells (b c : ℕ) (Qs : C.Party → Finset (ι)) (w : KeyJointState hs C) : Prop :=
  ∃ H, CellsIn prims H w ∧ H.card ≤ c + ∑ j ∈ Finset.univ.filter (· ∉ D.1), (Qs j).card ∧
    ∀ j, j ∉ D.1 → Qs j ⊆ H ∧ (Qs j).card ≤ b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem netCells_mono {b c c' : ℕ} {Qs : C.Party → Finset (ι)} {w : KeyJointState hs C}
    (h : NetCells prims D b c Qs w) (hc : c ≤ c') : NetCells prims D b c' Qs w := by
  obtain ⟨H, hH, hcard, hQ⟩ := h
  exact ⟨H, hH, by omega, hQ⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator that adds its own cells keeps `NetCells prims`. -/
theorem netCells_update {b c : ℕ} {Qs : C.Party → Finset (ι)} {w' : KeyJointState hs C}
    (j : C.Party)
    (hj : j ∉ D.1) (Q' : Finset (ι)) (H : Finset (ι))
    (hHcard : H.card ≤ c + ∑ j ∈ Finset.univ.filter (· ∉ D.1), (Qs j).card)
    (hQ : ∀ j, j ∉ D.1 → Qs j ⊆ H ∧ (Qs j).card ≤ b) (hQ' : Qs j ⊆ Q') (hcard : Q'.card ≤ b)
    (hcover : ∀ x, GameCount.CellIn prims .stream x → w'.hash x ≠ none → x ∈ H ∨ x ∈ Q') :
    NetCells prims D b c (Function.update Qs j Q') w' := by
  have hmem : j ∈ Finset.univ.filter (· ∉ D.1) := by simpa using hj
  have hsum : ∑ i ∈ Finset.univ.filter (· ∉ D.1), (Function.update Qs j Q' i).card =
      Q'.card + ∑ i ∈ (Finset.univ.filter (· ∉ D.1)).erase j, (Qs i).card := by
    rw [← Finset.add_sum_erase _ _ hmem, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hsum' := Finset.add_sum_erase (Finset.univ.filter (· ∉ D.1)) (fun i => (Qs i).card) hmem
  have hunion : (H ∪ Q').card ≤ H.card + Q'.card - (Qs j).card := by
    have h1 := Finset.card_union_add_card_inter H Q'
    have h2 : (Qs j).card ≤ (H ∩ Q').card :=
      Finset.card_le_card fun x hx => Finset.mem_inter.2 ⟨(hQ j hj).1 hx, hQ' hx⟩
    omega
  refine ⟨H ∪ Q', fun x hx hwx => ?_, ?_, fun i hi => ?_⟩
  · rcases hcover x hx hwx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  · have h3 := Finset.card_le_card hQ'
    rw [hsum]
    omega
  · by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact ⟨Finset.subset_union_right, hcard⟩
    · rw [Function.update_of_ne hij]
      exact ⟨(hQ i hi).1.trans Finset.subset_union_left, (hQ i hi).2⟩

/-- One round adds at most `step` cells of the adversary, and the honest operators add only their
own cells. -/
theorem stepRound_cells {α : Type} (A : NetAdversary (RoSpec hs C) C E)
    (b c step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims .stream) step)
        (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (Qs : C.Party → Finset (ι))
        (w : KeyJointState hs C)
    (hw : NetCells prims D b c Qs w) (hsteps : ∀ j, j ∉ D.1 → StepKey prims b (Qs j) (steps j))
    (y : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option
        (Msg E))) × KeyJointState hs C)
    (hy : y ∈ support ((simulateQ (jointKeyWorld prims D false) (stepRound worldRoles D A
        st steps)).run w)) :
    ∃ Qs', NetCells prims D b (c + step) Qs' y.2 ∧ ∀ j, j ∉ D.1 → StepKey prims b (Qs' j) (y.1.2.1 j) := by
  unfold stepRound at hy
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨a, ha, v, hv, rfl⟩ := hy
  have hadv : IsQueryBoundP (worldRoles.adversary (A.round st fun c i =>
      if c ∈ D.1 ∧ i ∉ D.1 then (steps i).outbox c else none)) (Adds prims .stream) (step + 0) :=
    FirstCounts.isQueryBoundP_add (fun _ => FirstCounts.adds_or prims .stream) _ _ _
      (FirstCounts.ownAdds_adversary prims .stream _ step (hround _ _))
          (DigestBudgets.honestIn_adversary prims .stream _)
  obtain ⟨H, hH, hHcard, hQ⟩ := hw
  obtain ⟨H', hHH', hH'card, hH'⟩ := simulateQ_cellsIn prims D _ _ hadv H w hH a ha
  have ha' : NetCells prims D b (c + step) Qs a.2 :=
    ⟨H', hH', by omega, fun j hj => ⟨(hQ j hj).1.trans hHH', (hQ j hj).2⟩⟩
  refine sequenceFin_inv prims D (NetCells prims D b (c + step)) (fun j next Q => j ∉ D.1 → StepKey prims b Q
      next) _ Qs
    (fun j Qs' w' hw' hQs' u hu => ?_) a.2 ha' v hv
  have hkeep : ∀ (next : Step (RoSpec hs C) C E RealSpec α), (j ∉ D.1 → StepKey prims b
      (Qs' j) next) → u.2 = w' →
      ∃ x, NetCells prims D b (c + step) (Function.update Qs' j x) u.2 ∧ (j ∉ D.1 → StepKey prims b x next) :=
    fun next hnext hu2 => ⟨Qs' j, by rw [Function.update_eq_self, hu2]; exact hw', hnext⟩
  rcases hsj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp only [hsj, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact hkeep _ (fun _ => trivial) rfl
  · by_cases hj : j ∈ D.1
    · simp only [hsj, hj, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hu
      subst hu
      exact hkeep _ (fun h => absurd hj h) rfl
    · simp only [hsj, hj, ↓reduceIte] at hu
      have hres := hsteps j hj
      rw [hsj] at hres
      obtain ⟨H₁, hH₁, hH₁card, hQ₁⟩ := hw'
      obtain ⟨Q', hQ', hcard, hcover, hstep⟩ := advance_cells prims D b H₁ _ (Qs' j) w'
        (hQs' ▸ hres _) (fun x hx hwx => Or.inl (hH₁ x hx hwx)) u hu
      exact ⟨Q', netCells_update prims D j hj Q' H₁ hH₁card hQ₁ hQ' hcard hcover, fun _ => hstep⟩
  · exact input.elim

/-- The rounds add at most `step` cells of the adversary in each round. -/
theorem executeRounds_cells {α : Type} (A : NetAdversary (RoSpec hs C) C E)
    (b step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims .stream) step) (fuel : ℕ) :
    ∀ (c : ℕ) (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
        (Qs : C.Party → Finset (ι))
      (w : KeyJointState hs C), NetCells prims D b c Qs w → (∀ j, j ∉ D.1 → StepKey prims b (Qs j) (steps j)) →
        ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false)
          (executeRounds worldRoles D A fuel st steps)).run w),
          ∃ Qs', NetCells prims D b (c + fuel * step) Qs' z.2 := by
  induction fuel with
  | zero =>
    intro c st steps Qs w hw _ z hz
    simp only [executeRounds, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Qs, netCells_mono prims D hw (by omega)⟩
  | succ fuel ih =>
    intro c st steps Qs w hw hsteps z hz
    unfold executeRounds at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨Qs, netCells_mono prims D hw (by omega)⟩
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨Qs', hQs', hsteps'⟩ := stepRound_cells prims D A b c step hround st steps Qs w hw
          hsteps y hy
      obtain ⟨Qs'', h⟩ := ih (c + step) y.1.1 y.1.2.1 Qs' y.2 hQs' hsteps' z hz
      exact ⟨Qs'', netCells_mono prims D h (by rw [Nat.succ_mul]; omega)⟩

/-- A phase on the network adds at most `step` cells of the adversary in each round and `b` cells of
each honest operator, when each honest program keeps its cells within `b`. -/
theorem executePhase_cells {α : Type} (A : NetAdversary (RoSpec hs C) C E)
    (b step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims .stream) step) (fuel : ℕ)
        (st : A.State)
    (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) (hp : ∀ i, i ∉ D.1 → KeyThen prims b
        (program i).run ∅)
    (w : KeyJointState hs C) (k : ℕ) (hw : Within prims .stream w.hash k) :
    ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false)
      (executePhase worldRoles D A fuel st program)).run w),
      Within prims .stream z.2.hash (k + fuel * step + C.n * b) := by
  intro z hz
  unfold executePhase at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  unfold startSteps at hy
  obtain ⟨H, hcard, hH⟩ := hw
  have h0 : NetCells prims D b k (fun _ => ∅) w :=
    ⟨H, fun x hx hwx => hH x hx hwx, by simp [hcard], fun _ _ => ⟨Finset.empty_subset _, by simp⟩⟩
  have hf : ∀ (j : C.Party) (Qs : C.Party → Finset (ι))
      (w' : KeyJointState hs C), NetCells prims D b k Qs w' →
      Qs j = (fun _ => ∅) j → ∀ u ∈ support ((simulateQ (jointKeyWorld prims D false)
        (if j ∈ D.1 then pure (Step.done none) else worldRoles.honest (advance
            (program j).run))).run w'),
        ∃ x, NetCells prims D b k (Function.update Qs j x) u.2 ∧ (j ∉ D.1 → StepKey prims b x u.1) := by
    intro j Qs w' hw' hQs' u hu
    by_cases hj : j ∈ D.1
    · simp only [hj, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨Qs j, by rw [Function.update_eq_self]; exact hw', fun h => absurd hj h⟩
    · simp only [hj, ↓reduceIte] at hu
      obtain ⟨H₁, hH₁, hH₁card, hQ₁⟩ := hw'
      obtain ⟨Q', hQ', hcard', hcover, hstep⟩ := advance_cells prims D b H₁ _ (Qs j) w'
        (hQs' ▸ hp j hj) (fun x hx hwx => Or.inl (hH₁ x hx hwx)) u hu
      exact ⟨Q', netCells_update prims D j hj Q' H₁ hH₁card hQ₁ hQ' hcard' hcover, fun _ => hstep⟩
  obtain ⟨Qs, hQs, hsteps⟩ := sequenceFin_inv prims D (NetCells prims D b k)
      (fun j next Q => j ∉ D.1 → StepKey prims b Q next)
    _ (fun _ => ∅) hf w h0 y hy
  obtain ⟨Qs', H', hH', hH'card, hQ'⟩ := executeRounds_cells prims D A b step hround fuel k st y.1
      Qs y.2 hQs hsteps z hz
  refine ⟨H', ?_, hH'⟩
  have hsum : ∑ j ∈ Finset.univ.filter (· ∉ D.1), (Qs' j).card ≤ C.n * b := by
    refine (Finset.sum_le_card_nsmul _ _ b fun j hj => (hQ' j (by simpa using hj)).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
    simp
  omega

end CellsNet


/-!
## The stream calls of a ceremony after its setup

The lemmas of the body are the case `LocalK prims` of `Draws.runJobs_pstate`.
`RoK prims` constrains each name and the calls of `H` in class `stream`.
-/

namespace KeyCells

section Body

open DigestBudgets (ClassBound StateBound PartyIn signHash)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- A call of `H` or `PRG` in class `stream` that is not a call of `PRG` with a key that `A`
allows. -/
def RoK (A : KeyName C → Seed → Prop) : (RoSpec hs C).Domain → Prop
  | .inl q => InClass prims .stream (.inr (.inl q))
  | .inr x => ¬ A x.1.1 x.1.2

/-- A local call that is a call of `RoK prims A`. -/
def LocalK (A : KeyName C → Seed → Prop) : (LocalSpec hs C).Domain → Prop
  | .inr t => RoK prims A t
  | _ => False

/-- An operator program whose calls in class `stream` are calls of `PRG` with keys that `A`
allows. -/
abbrev KOk {α : Type} (A : KeyName C → Seed → Prop) (p : PartyM
    (RoSpec hs C) C E RealSpec α) : Prop :=
  SetupBudgets.PBound (LocalK prims A) p 0

/-- A program on a state with `KOk prims A` from each state. -/
abbrev KOkS {σ α : Type} (A : KeyName C → Seed → Prop) (p : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) : Prop :=
  SetupBudgets.PState (LocalK prims A) p 0

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localK_stream {S : KeyName C → Seed → Prop} (t : (LocalSpec hs C).Domain) (h : LocalK prims S t) :
    InClass prims .stream t := by
  rcases t with _ | _ | _
  · exact h.elim
  · exact h
  · rfl

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOk.of_class {α : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    (h : ClassBound prims (E := E) .stream p 0) : KOk prims S p :=
  SetupBudgets.PBound.of_class prims localK_stream h

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOk.bind {α β : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} (h : KOk prims S p) (hf : ∀ a, KOk prims S (f a)) : KOk prims S
        (p >>= f) :=
  SetupBudgets.PBound.bind h hf

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runJobs_k (mode : ReshareMode) (jobs : List Circuit) (inputs : List (C.Term → List Bit)) :
    KOkS prims (NameKey ctx.self ctx.prss) (runJobs K (realRunBuildingBlocks (signHash prims) K ctx
        mode) jobs inputs : RunM (RoSpec hs C) C E RealSpec _) :=
  Draws.runJobs_pstate prims K ctx localK_stream (fun _ h h' => h' h) mode jobs inputs

end Body

section Count

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- `KeyThen prims` with an end condition `post` on the value and the cells. -/
def KeyThenP (b : ℕ) {α : Type} (post : α → Finset (ι) → Prop) (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) α) :
    Finset (ι) → Prop :=
  OracleComp.construct (C := fun _ => Finset (ι) → Prop) post
    (fun t _ ih Q => Q.card ≤ b ∧ ∀ u, ih u (cellAdd prims t Q)) oa

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem keyThenP_query_bind (b : ℕ) {α : Type} (post : α → Finset (ι) → Prop) (t : (PartySpec
    (RoSpec hs C) C E RealSpec).Domain)
    (k : (PartySpec (RoSpec hs C) C E RealSpec).Range t → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) (Q : Finset (ι)) :
    KeyThenP prims b post (liftM (OracleSpec.query t) >>= k) Q ↔ Q.card ≤ b ∧ ∀ u, KeyThenP prims b post (k u)
        (cellAdd prims t Q) :=
  Iff.rfl

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem keyThenP_bind (b : ℕ) {α β : Type} (post : β → Finset (ι) → Prop)
    (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) (f : α → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) β) :
    ∀ Q, KeyThenP prims b post (oa >>= f) Q ↔ KeyThenP prims b (fun a Q' => KeyThenP prims b post (f a) Q') oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro Q; rw [pure_bind]; exact Iff.rfl
  | query_bind t k ih =>
    intro Q
    rw [bind_assoc, keyThenP_query_bind, keyThenP_query_bind]
    exact and_congr_right fun _ => forall_congr' fun u => ih u _

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KeyThenP.imp (b : ℕ) {α : Type} {post post' : α → Finset (ι) → Prop}
    (hpost : ∀ a Q, post a Q → post' a Q) (oa : OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) :
    ∀ {Q}, KeyThenP prims b post oa Q → KeyThenP prims b post' oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun h => hpost a _ h
  | query_bind t k ih =>
    intro Q h
    rw [keyThenP_query_bind] at h ⊢
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
/-- A program whose calls in class `stream` are calls of `PRG` with keys of `A` keeps its cells
within the cells `Q₀` and the stream cells `K` of the keys of `A`. -/
theorem keyThenP_of_kOk (b : ℕ) {A : KeyName C → Seed → Prop} {α : Type}
    (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) (h : IsQueryBoundP oa
        (SetupBudgets.PartyP (LocalK prims A)) 0) (K Q₀ : Finset (ι))
    (hK : ∀ N k, A N k → prims.streamCell k ∈ K) (hb : (Q₀ ∪ K).card ≤ b) (post : α → Finset
        (ι) → Prop)
    (hpost : ∀ a Q', Q' ⊆ Q₀ ∪ K → post a Q') : ∀ Q, Q ⊆ Q₀ ∪ K → KeyThenP prims b post oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun Q hQ => hpost a Q hQ
  | query_bind t k ih =>
    intro Q hQ
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ SetupBudgets.PartyP (LocalK prims A) t := h.1.resolve_right (lt_irrefl 0)
    rw [keyThenP_query_bind]
    refine ⟨(Finset.card_le_card hQ).trans hb, fun u => ih u
        (by simpa only [ht, ite_false] using h.2 u) _ ?_⟩
    rcases t with (t | _) | _
    · show (if InClass prims .stream t then insert (honestCell prims t) Q else Q) ⊆ Q₀ ∪ K
      split_ifs with hc
      · refine Finset.insert_subset_iff.2 ⟨?_, hQ⟩
        rcases t with _ | q | x
        · exact hc.elim
        · exact absurd hc ht
        · exact Finset.mem_union_right _ (hK _ _ (not_not.1 ht))
      · exact hQ
    · exact hQ
    · exact hQ

/-- A program that adds at most `d` cells from each start with room for them. -/
def KP (b : ℕ) {α : Type} (p : PartyM (RoSpec hs C) C E RealSpec α) (d : ℕ) : Prop :=
  ∀ Q : Finset (ι), Q.card + d ≤ b → KeyThenP prims b (fun _ Q' => Q'.card ≤ Q.card + d) p.run Q

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.mono {b : ℕ} {α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} {d d' : ℕ}
    (h : KP prims b p d) (hd : d ≤ d') : KP prims b p d' :=
  fun Q hQ => KeyThenP.imp b (fun _ Q' h' => by omega) _ (h Q (by omega))

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.of_kOk {b : ℕ} {A : KeyName C → Seed → Prop} {α : Type}
    {p : PartyM (RoSpec hs C) C E RealSpec α} (h : KOk prims A p)
    (K : Finset (ι)) (hK : ∀ N k, A N k → prims.streamCell k ∈ K) : KP prims b p K.card := fun Q hQ
        =>
  keyThenP_of_kOk b _ h K Q hK ((Finset.card_union_le _ _).trans hQ) _
    (fun _ _ hQ' => (Finset.card_le_card hQ').trans (Finset.card_union_le _ _)) Q
        Finset.subset_union_left

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.of_class {b : ℕ} {α : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} (h : ClassBound
    prims (E := E) .stream p 0) :
    KP prims b p 0 := by
  simpa using KP.of_kOk (b := b) (KOk.of_class (S := fun _ _ => False) h) ∅ fun _ _ h => h.elim

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.pure {b : ℕ} {α : Type} (a : α) (d : ℕ) : KP prims b (Pure.pure a : PartyM
    (RoSpec hs C) C E RealSpec α) d :=
  fun Q _ => show Q.card ≤ Q.card + d by omega

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.failure {b : ℕ} {α : Type} (d : ℕ) : KP prims b (failure : PartyM
    (RoSpec hs C) C E RealSpec α) d :=
  fun Q _ => show Q.card ≤ Q.card + d by omega

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.bind {b : ℕ} {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} {d₁ d₂ : ℕ}
    (hp : KP prims b p d₁) (hf : ∀ a, KP prims b (f a) d₂) : KP prims b (p >>= f) (d₁ + d₂) := by
  intro Q hQ
  rw [OptionT.run_bind]
  unfold Option.elimM
  rw [keyThenP_bind]
  refine KeyThenP.imp b (fun o Q' (h' : Q'.card ≤ Q.card + d₁) => ?_) _ (hp Q (by omega))
  rcases o with _ | a
  · show Q'.card ≤ Q.card + (d₁ + d₂)
    omega
  · exact KeyThenP.imp b (fun _ Q'' h'' => by omega) _ (hf a Q' (by omega))

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KP.map {b : ℕ} {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} (g : α → β) {d : ℕ}
    (hp : KP prims b p d) :
    KP prims b (g <$> p) d := by
  simpa using KP.bind hp fun a => KP.pure (b := b) (g a) 0

end Count

section Counters

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

open DigestBudgets (ClassBound StateBound)

/-- A program on the counters with `KOk prims A` from each state. -/
def KOkAt {α : Type} (A : KeyName C → Seed → Prop) (x : StateT (ℕ × ℕ) (StateT ℕ (PartyM
    (RoSpec hs C) C E RealSpec)) α) :
    Prop :=
  ∀ s n, KOk prims A ((x.run s).run n)

/-- A program on the counters that adds at most `d` cells from each state. -/
def KS (b : ℕ) {α : Type} (x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α)
    (d : ℕ) : Prop :=
  ∀ s n, KP prims b ((x.run s).run n) d

variable {A : KeyName C → Seed → Prop} {b : ℕ}

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.bind {α β : Type}
    {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} (hx : KOkAt prims A x)
        (hf : ∀ a, KOkAt prims A (f a)) :
    KOkAt prims A (x >>= f) := fun s n => by
  rw [StateT.run_bind, StateT.run_bind]
  exact KOk.bind (hx s n) fun q => hf q.1.1 q.1.2 q.2

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.pure {α : Type} (a : α) :
    KOkAt prims A (Pure.pure a : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) := fun
        _ _ =>
  isQueryBoundP_pure _ _ _

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOk.map {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} (g : α → β)
    (h : KOk prims A p) : KOk prims A (g <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact KOk.bind h fun _ => isQueryBoundP_pure _ _ _

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.lift {α : Type} {y : PartyM (RoSpec hs C) C E RealSpec α} (h : KOk prims A y) :
    KOkAt prims A (StateT.lift (StateT.lift y) : StateT (ℕ × ℕ) (StateT ℕ (PartyM
        (RoSpec hs C) C E RealSpec)) α) := fun s n => by
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map]
  exact KOk.map _ (KOk.map _ h)

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.get : KOkAt prims A (get : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec))
    (ℕ × ℕ)) := fun _ _ =>
  isQueryBoundP_pure _ _ _

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.set (s' : ℕ × ℕ) : KOkAt prims A (set s' : StateT (ℕ × ℕ) (StateT ℕ (PartyM
    (RoSpec hs C) C E RealSpec)) PUnit) :=
  fun _ _ => isQueryBoundP_pure _ _ _

variable {prims} in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KOkAt.mapM {α β : Type} (f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM
    (RoSpec hs C) C E RealSpec)) β)
    (hf : ∀ a, KOkAt prims A (f a)) : ∀ xs : List α, KOkAt prims A (xs.mapM f)
  | [] => by simpa using KOkAt.pure (A := A) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ => (KOkAt.mapM f hf xs).bind fun _ => KOkAt.pure _

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.mono {α : Type} {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {d d' : ℕ} (h : KS prims b x d)
    (hd : d ≤ d') : KS prims b x d' := fun s n => (h s n).mono hd

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.bind {α β : Type} {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {d₁ d₂ d : ℕ}
        (hx : KS prims b x d₁)
    (hf : ∀ a, KS prims b (f a) d₂) (hd : d₁ + d₂ ≤ d) : KS prims b (x >>= f) d := fun s n => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (KP.bind (hx s n) fun q => hf q.1.1 q.1.2 q.2).mono hd

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.pure {α : Type} (a : α) (d : ℕ) :
    KS prims b (Pure.pure a : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) d := fun _
        _ => KP.pure _ _

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.lift {α : Type} {y : PartyM (RoSpec hs C) C E RealSpec α} {d : ℕ} (h : KP prims b y d) :
    KS prims b (StateT.lift (StateT.lift y) : StateT (ℕ × ℕ) (StateT ℕ (PartyM
        (RoSpec hs C) C E RealSpec)) α) d := fun s n => by
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map]
  exact KP.map _ (KP.map _ h)

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.liftGet : KS prims b (StateT.lift (get : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) ℕ) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) ℕ) 0 := fun s n => by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure]
  exact KP.pure _ _

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.liftSet (m : ℕ) : KS prims b (StateT.lift (set m : StateT ℕ (PartyM
    (RoSpec hs C) C E RealSpec) PUnit) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) PUnit) 0 := fun s n => by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
  exact KP.pure _ _

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem KS.of_kOkAt {α : Type}
    {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α} (h : KOkAt prims A x)
    (K : Finset (ι)) (hK : ∀ N k, A N k → prims.streamCell k ∈ K) : KS prims b x K.card := fun s n =>
  KP.of_kOk (h s n) K hK

/-- The stream cells of the keys of operator `i` under the PRSS keys `prss`. -/
def keyCells (i : C.Party) (prss : PrssKeys C) : Finset (ι) :=
  (Finset.univ.filter fun T : C.Term => i ∈ C.holders T).image (fun T => prims.streamCell (prss.term T)) ∪
    (Finset.univ.filter fun j : C.Party => j ≠ i).image fun j => prims.streamCell (prss.pair j)

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem mem_keyCells (i : C.Party) (prss : PrssKeys C) (N : KeyName C) (k : Seed)
    (h : NameKey i prss N k) :
    prims.streamCell k ∈ keyCells prims i prss := by
  rcases h with ⟨T, hT, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨T, by simpa using hT, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩)

variable {prims} in
omit [∀ t, SampleableType (hs.Range t)] in
theorem card_keyCells (i : C.Party) (prss : PrssKeys C) : (keyCells prims i prss).card ≤ termCount C +
    C.n := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_univ, ThresholdLeanXmssSecurity.card_term C, termCount]
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp

end Counters

section Slots

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C) {b : ℕ}

open DigestBudgets (ClassBound StateBound)

variable (b) in
/-- A step of a slot ceremony that adds no cell. -/
def KQuiet (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α // KS prims b x 0}

/-- The computation of an element of `KQuiet`.
It is irreducible, so that unification never unfolds a deep computation. -/
@[irreducible] def kVal {α : Type} (x : KQuiet (E := E) prims b α) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α :=
  x.1

instance : Monad (KQuiet (E := E) prims b) where
  pure a := ⟨pure a, KS.pure a 0⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, KS.bind x.2 (fun a => (f a).2) (by omega)⟩

instance : LawfulMonad (KQuiet (E := E) prims b) := LawfulMonad.mk'
  (id_map := fun x => Subtype.ext (by
    change (x.1 >>= fun y => pure (id y)) = x.1
    simp))
  (pure_bind := fun x f => Subtype.ext (by
    change (pure x >>= fun y => (f y).1) = (f x).1
    simp))
  (bind_assoc := fun x f g => Subtype.ext (by
    change ((x.1 >>= fun y => (f y).1) >>= fun z => (g z).1) =
      x.1 >>= fun y => ((f y).1 >>= fun z => (g z).1)
    simp))

omit [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree add at most `treeSetups tree * d` cells when each ceremony adds at most
`d` and each hash call adds none. -/
theorem ceremonyOutput_ks (H : Tsig.Hash C (KQuiet (E := E) prims b)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec))
      (Option (List (List Bit)))) (d : ℕ) (hrun : ∀ jobs, KS prims b (run jobs) d) (held : HeldTop)
    (tree : Tree) :
    KS prims b (ceremonyOutput (Reduction.MapMonad.mapHash (kVal prims) H) publicParam run held
      tree) (treeSetups tree * d) := by
  have hq : ∀ {α : Type} (x : KQuiet (E := E) prims b α), KS prims b (kVal prims x) 0 :=
    fun x => by unfold kVal; exact x.2
  have hmap : ∀ {β : Type} (y : β), kVal prims (pure y : KQuiet (E := E) prims b β) = pure y :=
    fun _ => by unfold kVal; rfl
  have hbind : ∀ {β γ : Type} (x : KQuiet (E := E) prims b β) (g : β → KQuiet (E := E) prims b γ),
      kVal prims (x >>= g) = kVal prims x >>= fun y => kVal prims (g y) := fun _ _ => by
    unfold kVal; rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine KS.bind (hrun _) (d₂ := 0) (fun o => ?_) (by simp [treeSetups])
    rcases o with _ | outputs
    · exact KS.pure _ _
    dsimp only
    rw [← topOutputOf_map_monad (m := KQuiet (E := E) prims b) (kVal prims) hmap hbind,
      map_eq_bind_pure_comp]
    exact KS.bind (hq _) (fun _ => KS.pure _ 0) (by omega)
  | bottom b' =>
    unfold ceremonyOutput
    refine KS.bind (hrun _) (d₂ := d) (fun o => ?_) (by simp [treeSetups]; omega)
    rcases o with _ | outputs
    · exact KS.pure _ _
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := KQuiet (E := E) prims b) (kVal prims) hmap
      hbind]
    refine KS.bind (hq _) (d₂ := d) (fun root => ?_) (by omega)
    refine KS.bind (hq (H.lanes _)) (d₂ := d) (fun base => ?_) (by omega)
    rw [show (Reduction.MapMonad.mapHash (kVal prims) H).lanes = fun x => kVal prims (H.lanes x)
      from rfl]
    rw [← findCodeword_map_monad (m := KQuiet (E := E) prims b) (kVal prims) hmap hbind]
    refine KS.bind (hq _) (d₂ := d) (fun found => ?_) (by omega)
    rcases found with _ | ⟨randomizer, x⟩
    · exact KS.pure _ _
    dsimp only
    refine KS.bind (hrun _) (d₂ := 0) (fun out => ?_) (by omega)
    rcases out with _ | values
    · exact KS.pure _ _
    dsimp only
    rw [← heldPath_map_monad (m := KQuiet (E := E) prims b) (kVal prims) hmap hbind]
    refine KS.bind (hq _) (d₂ := 0) (fun path => ?_) (by omega)
    rw [← layerRoot_map_monad (m := KQuiet (E := E) prims b) (kVal prims) hmap hbind]
    refine KS.bind (hq _) (d₂ := 0) (fun topRoot => ?_) (by omega)
    split_ifs
    · exact KS.pure _ _
    · exact KS.pure _ _

omit [∀ t, SampleableType (hs.Range t)] in
theorem ks_localStep {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : GameCount.OnlySign prims oa) :
    KS prims b (counterLift (StateT.lift (Dkg.localStep oa) :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α)) 0 := fun s n => by
  simp only [counterLift, StateT.run_mk, StateT.run_lift, bind_pure_comp]
  exact KP.map _ (KP.map _ (KP.of_class (ClassBound.localStep_zero
    (DigestBudgets.noCall_of_onlySign prims (c := .stream) (by decide) h))))

/-- A local step with calls of `H` off the setup cells, as a step that adds no cell. -/
def ksStep {α : Type} (oa : OracleComp (LocalSpec hs C) α) (h : GameCount.OnlySign prims oa) :
    KQuiet (E := E) prims b α :=
  Subtype.mk (p := fun x => KS prims b x 0)
    (counterLift (StateT.lift (Dkg.localStep oa) :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α)) (ks_localStep prims h)

/-- The hash calls of a slot ceremony with the lanes hash `signLanes`, as steps that add no
cell. -/
def ksHash : Tsig.Hash C (KQuiet (E := E) prims b) where
  lanes x := ksStep prims _ (GameCount.onlySign_signLanes prims x)
  prf seed x := ksStep prims _ ((GameCount.onlySign_iff prims _).2
    ((GameCount.onlyHash prims).prf seed x).2)
  mask key x message J := ksStep prims _ ((GameCount.onlySign_iff prims _).2
    ((GameCount.onlyHash prims).mask key x message J).2)

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [Field E] [Algebra Bit E] [∀ t, SampleableType (hs.Range t)] in
/-- The lanes calls of `ksHash` agree with those of `slotHash` on the arrays of the scheme. -/
theorem slotHash_lanesAgree_ks :
    LanesAgree (slotHash (E := E) prims).lanes
      (Reduction.MapMonad.mapHash (kVal prims) (ksHash (E := E) prims (b := b))).lanes := by
  intro a0 a1 a2 a3 rest hd
  change kVal prims _ = _
  unfold kVal
  change counterLift (StateT.lift (Dkg.localStep (GameCount.signLanes prims _))) =
    counterLift (StateT.lift (Dkg.localStep (prims.hash.lanes _)))
  rw [GameCount.lanesAgree_signLanes prims a0 a1 a2 a3 rest hd]

omit [∀ t, SampleableType (hs.Range t)] in
/-- A slot ceremony adds at most the cells of the keys of its own setup. -/
theorem slotCeremony_ks (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) :
    KS prims b (slotCeremony prims K circuits settings D fresh i keys jobs) (termCount C + C.n) := by
  unfold slotCeremony
  refine KS.bind KS.liftGet (d₂ := termCount C + C.n) (fun c => ?_) (by omega)
  refine KS.bind (KS.liftSet _) (d₂ := termCount C + C.n) (fun _ => ?_) (by omega)
  refine KS.bind (KS.lift (KP.of_class (DigestBudgets.prssSetup_bound prims (c := .stream)
    (by decide) i))) (d₂ := termCount C + C.n) (fun prss => ?_) (by omega)
  refine (KS.of_kOkAt (A := NameKey i (((fresh c).map (prssOverlay D i prss)).getD prss)) ?_ _
    (mem_keyCells i _)).mono (card_keyCells i _)
  unfold batched
  refine KOkAt.bind (KOkAt.mapM _ (fun js => ?_) _) fun _ => KOkAt.pure _
  refine KOkAt.bind KOkAt.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine KOkAt.bind (KOkAt.lift (KOk.of_class ((ClassBound.mapM _ 0 (fun job => ?_) _).mono
    (by simp)))) fun inputs => ?_
  · have h := DigestBudgets.inputShares_bound (E := E) prims
      ⟨i, keys, ((fresh c).map (prssOverlay D i prss)).getD prss⟩ (c := .stream) (by decide) job
    simp only [DigestBudgets.signHash, inputShares_withLanes] at h
    exact h
  refine KOkAt.bind (KOkAt.lift ?_) fun r => ?_
  · have h := runJobs_k K ⟨i, keys, ((fresh c).map (prssOverlay D i prss)).getD prss⟩ settings.mode
      (js.map (circuits keys.publicParam ·.kind)) inputs (prims := prims)
    simp only [realRunBuildingBlocks_withLanes] at h
    exact h _
  rcases r with ⟨outputs, state⟩
  exact KOkAt.bind (KOkAt.set _) fun _ => KOkAt.pure _

omit [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of `tree` adds at most `treeSetups tree * (termCount + n)`
cells. -/
theorem slotProgram_kp (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C) (tree : Tree) :
    KP prims b (slotProgram prims K circuits settings D fresh i operator tree)
      (treeSetups tree * (termCount C + C.n)) := by
  have htree : ∀ keys held, KP prims b (slotTree prims K circuits settings D fresh i keys held tree)
      (treeSetups tree * (termCount C + C.n)) := by
    intro keys held
    have hX := ceremonyOutput_ks prims (b := b) (ksHash prims) keys.publicParam
      (slotCeremony prims K circuits settings D fresh i keys) _
      (fun jobs => slotCeremony_ks prims K circuits settings D fresh i keys jobs) held tree
    unfold slotTree
    rw [← ceremonyOutput_withLanes (slotHash_lanesAgree_ks (E := E) prims (b := b))]
    refine (KP.bind (d₁ := treeSetups tree * (termCount C + C.n)) (d₂ := 0) ?_ fun o => ?_).mono
      (by omega)
    · simp only [StateT.run'_eq, StateT.run_map]
      exact KP.map _ (KP.map _ (hX (0, 0) 0))
    · rcases o with _ | output
      · exact KP.failure _
      · exact KP.pure _ _
  cases tree with
  | top =>
    unfold slotProgram
    rcases operator.keys with _ | keys
    · exact KP.failure _
    · exact htree keys _
  | bottom b' =>
    unfold slotProgram
    rcases operator.keys with _ | keys <;> rcases operator.top with _ | held
    · exact KP.failure _
    · exact KP.failure _
    · exact KP.failure _
    · exact htree keys held

end Slots

end KeyCells

/-! ## The stream cells of the game with a table -/

section CellsGame

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
      (runLimit : ℕ)

attribute [local instance] inhabitedField

open FirstCounts (Within Adds remaining LiftedForgeIn isQueryBoundP_liftStreams_inClass
  isQueryBoundP_forge_liftStreams)

/-- The stream cells of one run of `tree`.
The adversary adds at most `step` in each of the `treeFuel` rounds, and each operator adds at
most one for each key of its names in each setup of the run. -/
def treeCells (step : ℕ) (C : Committee) (tree : Tree) : ℕ :=
  treeFuel circuits settings * step + treeSetups tree * C.n * (termCount C + C.n)

/-- The network phase of one allowed run of `tree` in the game with the table `F` adds at most
`treeCells` stream cells to the public cache of the ideal joint world.
An honest operator draws only with the keys of the setup of the ceremony.
It holds one key for each term that it holds and one for each other operator. -/
def TreeRunCells : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ),
    (∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims .stream) step) →
    ∀ (F : Table C (gameSetups runLimit)) (tree : Tree) (s : RealState C net.State), s.runs tree <
        runLimit →
      ∀ (w : KeyJointState hs C) (k : ℕ), Within prims .stream w.hash k →
        ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false)
            (executePhase worldRoles D net
          (treeFuel circuits settings) s.adversary fun i => slotProgram prims K circuits settings D
            (fun c => (List.map (fun x => tableFresh F (setupsBefore s.runs + x))
              (List.range (treeSetups tree))).getD c none) i (s.operators i) tree)).run w),
          Within prims .stream z.2.hash (k + treeCells circuits settings step C tree)

/-- The program of an honest operator in an allowed run of `tree` of the game with the table `F`
keeps the stream cells of its calls within `treeSetups tree * (termCount + n)` cells.
Each ceremony draws under the keys of its own setup, one for each term that the operator holds
and one for each other operator. -/
def SlotKeys : Prop :=
  ∀ (D : C.Coalition) (F : Table C (gameSetups runLimit)) (tree : Tree)
      (runs : Tree → ℕ), runs tree < runLimit →
    ∀ (i : C.Party) (operator : OperatorState C), i ∉ D.1 →
      KeyThen prims (treeSetups tree * (termCount C + C.n)) (slotProgram prims K circuits settings D
        (fun c => (List.map (fun x => tableFresh F (setupsBefore runs + x))
          (List.range (treeSetups tree))).getD c none) i operator tree).run ∅

omit [Fintype E] [DecidableEq E] in
/-- `TreeRunCells` from the stream cells of the honest programs. -/
theorem treeRunCells_of_slotKeys (hkeys : SlotKeys prims K circuits settings runLimit) :
    TreeRunCells prims K circuits settings runLimit := by
  intro D net step hround F tree s hrun w k hw z hz
  refine (executePhase_cells prims D net _ step hround _ _ _
      (fun i hi => hkeys D F tree s.runs hrun i _ hi)
    w k hw z hz).mono (le_of_eq ?_)
  unfold treeCells
  ring

variable {prims K circuits settings runLimit} {D : C.Coalition} {F : Table C (gameSetups runLimit)}
    {step : ℕ}

omit [Fintype E] [DecidableEq E] in
/-- An allowed run of `tree` keeps the potential. -/
theorem drawTreeRun_cells (hcells : TreeRunCells prims K circuits settings runLimit)
    (net : NetAdversary (RoSpec hs C) C E) (hround : ∀ state sent, IsQueryBoundP
        (net.round state sent) (InClass prims .stream) step)
    (tree : Tree) (k : ℕ) (s : RealState C net.State) (w : KeyJointState hs C)
    (hs : CellPot prims runLimit (fun tree => treeCells circuits settings step C tree + step) k s w)
    (hrun : s.runs tree < runLimit) :
    ∀ z ∈ support ((simulateQ (jointKeyWorld prims D false) ((UsedHit.drawTreeRun prims K circuits
        settings (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net
          tree).run s)).run w),
        CellPot prims runLimit (fun tree => treeCells circuits settings step C tree + step) k z.1.2
          z.2 := by
  intro z hz
  unfold UsedHit.drawTreeRun at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, List.mapM_pure, liftComp_pure, worldRoles_honest,
    ThresholdLeanXmss.Dkg.free_pure] at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, rfl⟩ := hz
  obtain ⟨k₀, hw, hle⟩ := hs
  have h₁ := hcells D net step hround F tree s hrun w k₀ hw y₁ hy₁
  have hmon : IsQueryBoundP (free (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys)
      tree y₁.1.2)) (Adds prims .stream) 0 := by
    have h := GameCount.wrongOutput_noCall prims D (Adds prims .stream) (fun _ ht =>
      FirstCounts.monitorCall_not_adds prims (c := .stream) (by decide) ht) (fun i =>
        (s.operators i).keys) tree y₁.1.2
    rw [worldRoles_honest] at h
    exact (noCall_iff _ _).1 h
  have h₂ := simulateQ_jointWithin prims D _ 0 hmon y₁.2 _ h₁ y₂ hy₂
  have h₃ := simulateQ_jointWithin prims D _ step (FirstCounts.voteRound_adds prims .stream
      (by decide) D net step hround y₁.1.1 _ fun j q hq => by
        obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
        exact FirstCounts.isVote_treeVote prims tree o q ho) y₂.2 _ h₂ y₃ hy₃
  refine ⟨_, h₃, ?_⟩
  have e := FirstCounts.remaining_update runLimit (fun tree => treeCells circuits settings step C
    tree + step) s.runs tree hrun
  simp only [afterRun]
  omega

omit [Fintype E] [DecidableEq E] in
/-- The allowed runs of `tree` keep the potential. -/
theorem drawTreeRuns_cells (hcells : TreeRunCells prims K circuits settings runLimit)
    (net : NetAdversary (RoSpec hs C) C E) (hround : ∀ state sent, IsQueryBoundP
        (net.round state sent) (InClass prims .stream) step)
    (tree : Tree) : ∀ count, JMoves prims D runLimit (fun tree => treeCells circuits settings step
        C tree + step) 0
      (UsedHit.drawTreeRuns prims K circuits settings runLimit (fun slot => pure (tableFresh F slot))
          (wrongOutput prims.hash.toHash D) D net tree count)
  | 0 => jmoves_pure _
  | count + 1 => by
    intro k s w hs z hz
    simp only [UsedHit.drawTreeRuns, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hmay
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact drawTreeRuns_cells hcells net hround tree count k y.1.2 y.2
        (drawTreeRun_cells hcells net hround tree k s w hs (FirstCounts.mayRun_lt runLimit hmay) y
            hy) z hz
    · exact jmoves_pure _ k s w hs z hz

omit [Fintype E] [DecidableEq E] in
theorem drawTreeRequest_cells (hcells : TreeRunCells prims K circuits settings runLimit)
    (net : NetAdversary (RoSpec hs C) C E) (hround : ∀ state sent, IsQueryBoundP
        (net.round state sent) (InClass prims .stream) step)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    JMoves prims D runLimit (fun tree => treeCells circuits settings step C tree + step) 0
        (UsedHit.drawTreeRequest prims K circuits settings runLimit
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net b) := by
  unfold UsedHit.drawTreeRequest
  refine jmoves_bind (n := 0) (l := 0) (drawTreeRuns_cells hcells net hround _ 1) fun _ =>
      jmoves_get_bind fun s => ?_
  split
  · refine jmoves_bind (n := 0) (l := 0) (jmoves_lift ?_) fun _ => jmoves_pure _
    rw [worldRoles_honest]
    exact FirstCounts.free_noAdds prims (c := .stream) (by decide) (FirstCounts.onlySign_F prims _ _)
  · exact jmoves_pure _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A signing request adds no stream cell. -/
theorem signRequest_cells {σ : Type} {cost : Tree → ℕ} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    JMoves prims D runLimit cost 0
      (signRequest worldRoles prims.hash D i leafIndex request : WorldM hs C σ _) := by
  intro k s w hs z hz
  unfold signRequest at hz
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨k₀, hw, hle⟩ := hs
  have h : IsQueryBoundP (worldRoles.honest (heldAnswer prims.hash.toHash D
      (s.operators i) s.log request)) (Adds prims .stream) 0 := by
    rw [worldRoles_honest]
    exact FirstCounts.free_noAdds prims (c := .stream) (by decide)
      (DigestBudgets.onlySign_heldAnswer prims D _ _ _)
  exact ⟨k₀ + 0, simulateQ_jointWithin prims D _ 0 h w k₀ hw y hy, by simpa using hle⟩

omit [Fintype E] [DecidableEq E] in
/-- The signing phase moves the potential by the calls of class `stream` of the forger. -/
theorem drawSigning_cells (hcells : TreeRunCells prims K circuits settings runLimit)
    (A : Adversary (RoSpec hs C) C E)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (InClass prims .stream) step)
    (forge : ℕ)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .stream) forge) :
    JMoves prims D runLimit (fun tree => treeCells circuits settings step C tree + step) forge
        (UsedHit.drawSigning prims K circuits settings runLimit
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D A) := by
  unfold UsedHit.drawSigning
  refine jmoves_get_bind fun s => ?_
  split
  · exact jmoves_mono (jmoves_pure _) (Nat.zero_le _)
  · refine jmoves_mono (jmoves_bind (l := 0) (jmoves_simulateQ _ (LiftedForgeIn prims .stream)
      (fun q => ?_) _ forge (hforge _)) fun forgery => ?_) (by omega)
    · rcases q with t | q | q
      · refine jmoves_lift ?_
        rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
          OracleComp.lift (OracleSpec.query t) from rfl, ThresholdLeanXmssSecurity.adversary_query]
        rw [isQueryBoundP_query_iff]
        split_ifs with ht
        · exact fun _ => Nat.one_pos
        · exact fun h => absurd h ht
      · simp only [LiftedForgeIn, ↓reduceIte]
        rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact jmoves_pure _
        · exact drawTreeRequest_cells hcells A.net hround b
        · exact signRequest_cells _ _ _
        · exact signRequest_cells _ _ _
      · simp only [LiftedForgeIn, ↓reduceIte]
        rcases q with _ | state
        · exact jmoves_map _ jmoves_get
        · exact jmoves_modify (fun s : RealState C A.net.State => { s with adversary := state })
            fun _ => rfl
    · refine jmoves_get_bind fun s' => jmoves_lift ?_
      rw [worldRoles_honest]
      exact FirstCounts.free_noAdds prims (c := .stream) (by decide)
        (ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit.onlySign_checkHeld prims D _ _ _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The stream cells of `runLimit` runs of each tree are the rounds of the adversary in the runs and
their votes and `honestKnownKeys`. -/
theorem remaining_treeCells :
    remaining runLimit (fun tree => treeCells circuits settings step C tree + step) (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * (treeFuel circuits settings + 1) * step + honestKnownKeys
          runLimit C := by
  simp only [remaining, Nat.sub_zero, treeCells, treeSetups, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,
    smul_eq_mul, honestKnownKeys, gameSetups]
  ring

omit [Fintype E] [DecidableEq E] in
/-- The game with the table `F` keeps the stream cells within the budget of the adversary in class
`stream` and `honestKnownKeys`. -/
theorem tableGame_within (hcells : TreeRunCells prims K circuits settings runLimit)
    (A : Adversary (RoSpec hs C) C E)
    (start forge : ℕ) (hstart : IsQueryBoundP A.net.start (InClass prims .stream) start)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (InClass prims .stream) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .stream) forge) :
    ∀ r ∈ support (UsedHit.jointRun prims D
        (UsedHit.tableGame prims K circuits settings runLimit F D A)),
      Within prims .stream r.2.hash (start + setupRounds * step + step +
        remaining runLimit (fun tree => treeCells circuits settings step C tree + step)
            (fun _ => 0) + forge) := by
  intro r hr
  unfold UsedHit.jointRun UsedHit.tableGame UsedHit.drawGame UsedHit.drawRun at hr
  rw [simulateQ_map, StateT.run_map, support_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  rw [← bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr'
  obtain ⟨⟨⟨state, keys⟩, w₁⟩, hy, hr'⟩ := hr'
  have hw₁ := simulateQ_jointWithin prims D _ _ (FirstCounts.isQueryBoundP_add
      (fun _ => FirstCounts.adds_or prims .stream)
    _ _ _ (FirstCounts.ownAdds_realExecution prims .stream D A.net start step hstart hround
      setupRounds (fun i (_ : Unit) =>
        (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) fun _ => ())
    ((GameCount.bound_iff _ _ _).1 (DigestBudgets.seedHonest prims (E := E)
        (c := .stream) (by decide) D A.net)))
    keyJointInitial 0 (FirstCounts.within_empty prims .stream) _ hy
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
  obtain ⟨⟨⟨state, ok⟩, w₂⟩, hv, hr'⟩ := hr'
  have hw₂ := simulateQ_jointWithin prims D _ step (FirstCounts.voteRound_adds prims .stream
      (by decide) D A.net step hround _ _ fun j q hq => by
        obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
        exact FirstCounts.isVote_voteSeed prims _) w₁ _ hw₁ _ hv
  obtain ⟨y, hy₂, rfl⟩ := hr'
  obtain ⟨x, hx, hy₂⟩ := hy₂
  have h₁ := drawTreeRuns_cells (D := D) (F := F) hcells A.net hround .top runLimit _
      (seedState D state keys ok) w₂
    ⟨_, hw₂, le_rfl⟩ x hx
  obtain ⟨k₀, hw, hle⟩ := drawSigning_cells (D := D) (F := F) hcells A hround forge hforge _ x.1.2
      x.2 h₁ y hy₂
  have hruns : (seedState D state keys ok).runs = fun _ => 0 := rfl
  rw [hruns] at hle
  generalize remaining runLimit (fun tree => treeCells circuits settings step C tree + step)
      (fun _ => 0) = R at hle ⊢
  generalize remaining runLimit (fun tree => treeCells circuits settings step C tree + step)
      y.1.2.runs = R' at hle
  generalize setupRounds * step = M at hle ⊢
  exact hw.mono (by omega)

omit [Fintype E] [DecidableEq E] in
/-- `CellsCount` from the stream cells of one network phase of a tree run. -/
theorem cellsCount_of_treeRunCells (hcells : TreeRunCells prims K circuits settings runLimit) :
    UsedHit.CellsCount prims K circuits settings runLimit := by
  intro D A q hq F r hr
  obtain ⟨start, step, forge, hsum, hstart, hround, hforge⟩ :=
    dkgTsigHashBounded_classBounded prims circuits settings runLimit hq .stream
  have hs' : IsQueryBoundP A.liftStreams.net.start (InClass prims .stream) start :=
    isQueryBoundP_liftStreams_inClass prims .stream _ _ hstart
  have hr' : ∀ st sent, IsQueryBoundP (A.liftStreams.net.round st sent) (InClass prims .stream)
      step := fun st sent => isQueryBoundP_liftStreams_inClass prims .stream _ _ (hround st sent)
  have hf' : ∀ out, IsQueryBoundP (A.liftStreams.forge out) (LiftedForgeIn prims .stream) forge :=
    fun out => isQueryBoundP_forge_liftStreams prims .stream A out forge (hforge out)
  refine (streamCells_card_le prims _ _ (tableGame_within (step := step) hcells A.liftStreams start
      forge hs' hr' hf' r hr)).trans ?_
  rw [remaining_treeCells]
  simp only [gameRounds] at hsum
  nlinarith

omit [Fintype E] [DecidableEq E] in
/-- `CellsCount` from the stream cells of the honest programs. -/
theorem cellsCount_of_slotKeys (hkeys : SlotKeys prims K circuits settings runLimit) :
    UsedHit.CellsCount prims K circuits settings runLimit :=
  cellsCount_of_treeRunCells (treeRunCells_of_slotKeys prims K circuits settings runLimit hkeys)

end CellsGame

section CellsEnd

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
      (runLimit : ℕ)

attribute [local instance] inhabitedField

omit [Fintype E] [DecidableEq E] [∀ t, SampleableType (hs.Range t)] in
/-- The program of each honest operator in an allowed run keeps its stream cells within `treeSetups
tree * (termCount + n)` cells. -/
theorem slotKeys : SlotKeys prims K circuits settings runLimit := by
  intro D F tree runs _ i operator _
  have h := KeyCells.slotProgram_kp prims (b := treeSetups tree * (termCount C + C.n)) K circuits
      settings D
    (fun c => (List.map (fun x => tableFresh F (setupsBefore runs + x)) (List.range
        (treeSetups tree))).getD c none)
    i operator tree ∅ (by simp)
  show KeyCells.KeyThenP prims _ (fun _ Q => Q.card ≤ treeSetups tree * (termCount C + C.n)) _ ∅
  exact KeyCells.KeyThenP.imp _ (fun _ Q' hQ' => by simpa using hQ') _ h

omit [Fintype E] [DecidableEq E] in
/-- The public cache at the end of the game with a table has at most `q + honestKnownKeys` stream
cells. -/
theorem cellsCount : UsedHit.CellsCount prims K circuits settings runLimit :=
  cellsCount_of_slotKeys (slotKeys prims K circuits settings runLimit)

end CellsEnd

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
