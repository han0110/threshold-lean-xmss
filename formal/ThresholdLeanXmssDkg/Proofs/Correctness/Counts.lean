module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops
public import ThresholdLeanXmssDkg.Proofs.Correctness.Walk

/-!
# The count of the cells of the first run by class

`Within prims c cache k` states that the cells of class `c` of a hash cache lie in a set of at
most `k` cells.
The module walks `firstRunOf` with a potential `Pot`, where each vote costs `vote`, and counts
the cells of `firstRunWith` by class.
For a run that grows the world, the world of the first bad record is below the final world.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace FirstCounts

open GameCount (CellIn)

attribute [local instance] Classical.propDecidable

/-! ## The cells of a class -/

section Cells

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- The cells of class `c` of the hash cache `cache` lie in a set of at most `k` cells. -/
def Within (c : HashClass) (cache : hs.QueryCache) (k : ℕ) : Prop :=
  ∃ cells : Finset ι, cells.card ≤ k ∧ ∀ x, CellIn prims c x → cache x ≠ none → x ∈ cells

variable {prims}

theorem Within.mono {c : HashClass} {cache : hs.QueryCache} {k l : ℕ} (h : Within prims c cache k)
    (hkl : k ≤ l) :
    Within prims c cache l := by
  obtain ⟨cells, hcard, hcover⟩ := h
  exact ⟨cells, hcard.trans hkl, hcover⟩

variable (prims)

theorem within_empty (c : HashClass) : Within prims c (∅ : hs.QueryCache) 0 :=
  ⟨∅, le_rfl, fun _ _ hx => absurd rfl hx⟩

end Cells

/-! ## The calls that add a cell of a class -/

section Calls

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A call of the world that can add a cell of class `c` to the hash cache.
It is a local call in class `c` on either copy, or a programming call. -/
def Adds (c : HashClass) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => InClass prims c t
  | .inl (.inr _) => True
  | .inr t => InClass prims c t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of a lazy random oracle adds at most the cell of its input. -/
theorem randomOracle_cells {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    [∀ t, SampleableType (spec.Range t)] (q : κ) (s : spec.QueryCache)
    (p : spec.Range q × spec.QueryCache) (hp : p ∈ support ((spec.randomOracle q).run s)) :
    ∀ x, p.2 x ≠ none → s x ≠ none ∨ x = q := by
  obtain ⟨-, -, hother⟩ := randomOracle_support q s p hp
  intro x hx
  by_cases hxq : x = q
  · exact Or.inr hxq
  · exact Or.inl (by rwa [← hother x hxq])

/-- A call of `H` adds at most the cell of its input. -/
theorem hashAnswer_cells (q : ι) (s : hs.QueryCache) (p : hs.Range q × hs.QueryCache)
    (hp : p ∈ support ((prims.hashAnswer q).run s)) : ∀ x, p.2 x ≠ none → s x ≠ none ∨ x = q := by
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hu] at hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact fun x hx => Or.inl hx
  · rw [hashAnswer_of_not_isFixed prims hq] at hp
    exact randomOracle_cells q s p hp

/-- A local call adds at most the cell of its input, and a call of `PRG` the cell of its stream
key. -/
theorem localAnswer_cells (c : HashClass) (t : (LocalSpec hs C).Domain) (s : hs.QueryCache)
    (p : (LocalSpec hs C).Range t × hs.QueryCache)
    (hp : p ∈ support ((prims.localAnswer t).run s)) :
    ∃ key, ∀ x, CellIn prims c x → p.2 x ≠ none → s x ≠ none ∨ (InClass prims c t ∧ x = key) := by
  rcases t with n | q | y
  · change p ∈ support ((unifFwdImpl hs n).run s) at hp
    simp [unifFwdImpl] at hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨prims.setupCell (.copy []), fun x _ hx => Or.inl hx⟩
  · refine ⟨q, fun x hx hpx => ?_⟩
    rcases hashAnswer_cells prims q s p hp x hpx with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨hx, rfl⟩
  · change p ∈ support ((prims.prgAnswer y).run s) at hp
    unfold Primitives.prgAnswer at hp
    rw [StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨p', hp', hp⟩ := hp
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨prims.streamCell y.1.2, fun x hx hpx => ?_⟩
    rcases hashAnswer_cells prims _ s p' hp' x hpx with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨((cellInClass_setupCell prims c _).1 hx).symm, rfl⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- A programming call adds at most one cell. -/
theorem programAnswer_cells (y : (ProgramSpec (RoSpec hs C)).Domain) (s : hs.QueryCache)
    (p : Bool × hs.QueryCache) (hp : p ∈ support ((prims.programAnswer y).run s)) :
    ∃ key, ∀ x, p.2 x ≠ none → s x ≠ none ∨ x = key := by
  obtain ⟨t | z, u⟩ := y
  · refine ⟨t, ?_⟩
    simp only [Primitives.programAnswer, Dkg.programAnswer, StateT.run_bind, StateT.run_get,
      pure_bind] at hp
    split_ifs at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact fun x hx => Or.inl hx
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hp
      subst hp
      intro x hx
      by_cases hxy : x = t
      · exact Or.inr hxy
      · left
        simpa [QueryCache.cacheQuery_of_ne _ _ hxy] using hx
  · refine ⟨prims.setupCell (.copy []), ?_⟩
    simp only [Primitives.programAnswer, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp
    exact fun x hx => Or.inl hx

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onHash_support {α : Type} {m : StateT hs.QueryCache ProbComp α} {w : StreamState hs C}
    {z : α × StreamState hs C} (hz : z ∈ support ((onHash m).run w)) :
    ∃ r ∈ support (m.run w.1), z = (r.1, (r.2, w.2)) := by
  simp only [onHash, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, rfl⟩

/-- A call of `streamWorld` adds at most one cell of class `c` to the hash cache, and only if it is
a call of `Adds prims c`. -/
theorem streamWorld_cells (c : HashClass) (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (w : StreamState hs C) :
    ∀ z ∈ support ((streamWorld prims D t).run w),
      ∃ key, ∀ x, CellIn prims c x → z.2.1 x ≠ none → w.1 x ≠ none ∨ (Adds prims c t ∧ x = key) := by
  have hlocal : ∀ (u : (LocalSpec hs C).Domain), ∀ z ∈ support ((onHash
      (prims.localAnswer u)).run w),
      ∃ key, ∀ x, CellIn prims c x → z.2.1 x ≠ none → w.1 x ≠ none ∨
        (InClass prims c u ∧ x = key) := by
    intro u z hz
    obtain ⟨r, hr, rfl⟩ := onHash_support hz
    exact localAnswer_cells prims c u w.1 r hr
  rcases t with ((u | y) | (u | q | x))
  · exact hlocal u
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := onHash_support hz
    obtain ⟨key, hkey⟩ := programAnswer_cells prims y w.1 r hr
    exact ⟨key, fun x _ hx => (hkey x hx).imp_right fun h => ⟨trivial, h⟩⟩
  · exact hlocal (.inl u)
  · exact hlocal (.inr (.inl q))
  · show ∀ z ∈ support ((if Hidden D x.1.1 then _ else _ : StateT
      (StreamState hs C) ProbComp _).run w), _
    split_ifs
    · intro z hz
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨r, _, rfl⟩ := hz
      exact ⟨prims.setupCell (.copy []), fun x _ hx => Or.inl hx⟩
    · exact hlocal (.inr (.inr x))

/-- One call of `streamWorld` keeps the cells of class `c` within one more cell for a call of
`Adds prims c`. -/
theorem streamWorld_within (c : HashClass) (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (w : StreamState hs C) (k : ℕ) (hw : Within prims c w.1 k) :
    ∀ z ∈ support ((streamWorld prims D t).run w), Within prims c z.2.1
        (k + if Adds prims c t then 1 else 0) := by
  intro z hz
  obtain ⟨key, hkey⟩ := streamWorld_cells prims c D t w z hz
  obtain ⟨cells, hcard, hcover⟩ := hw
  split_ifs with ht
  · refine ⟨insert key cells, (Finset.card_insert_le _ _).trans (by omega), fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem (hcover x hx h)
    · exact Finset.mem_insert_self _ _
  · refine ⟨cells, by omega, fun x hx hzx => ?_⟩
    rcases hkey x hx hzx with h | ⟨h, _⟩
    · exact hcover x hx h
    · exact absurd h ht

/-- A computation of the world with at most `n` calls of `Adds prims c` adds at most `n` cells of
class `c` under `streamWorld`. -/
theorem simulateQ_within (c : HashClass) (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    ∀ n, IsQueryBoundP oa (Adds prims c) n → ∀ w k, Within prims c w.1 k →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) oa).run w), Within prims c z.2.1 (k + n) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ w k hw z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hw.mono (Nat.le_add_right _ _)
  | query_bind t f ih =>
    intro n hn w k hw z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine (ih y.1 _ (hn.2 y.1) y.2 _ (streamWorld_within prims c D t w k hw y hy) z hz).mono ?_
    split_ifs with ht
    · have := hn.1.resolve_left (not_not.2 ht)
      omega
    · omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A count of two kinds of calls gives a count of the calls that are of one of the two kinds. -/
theorem isQueryBoundP_add {κ α : Type} {spec : OracleSpec κ} {p q r : κ → Prop}
    (h : ∀ t, r t → p t ∨ q t)
    (oa : OracleComp spec α) :
    ∀ a b, IsQueryBoundP oa p a → IsQueryBoundP oa q b → IsQueryBoundP oa r (a + b) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro a b _ _; trivial
  | query_bind t k ih =>
    intro a b ha hb
    rw [isQueryBoundP_query_bind_iff] at ha hb ⊢
    refine ⟨?_, fun u => (ih u _ _ (ha.2 u) (hb.2 u)).mono ?_⟩
    · by_cases hr : r t
      · rcases h t hr with hp | hq
        · exact Or.inr (by have := ha.1.resolve_left (not_not.2 hp); omega)
        · exact Or.inr (by have := hb.1.resolve_left (not_not.2 hq); omega)
      · exact Or.inl hr
    · by_cases hr : r t
      · simp only [hr, ↓reduceIte]
        rcases h t hr with hp | hq
        · have := ha.1.resolve_left (not_not.2 hp)
          simp only [hp, ↓reduceIte]
          split_ifs <;> omega
        · have := hb.1.resolve_left (not_not.2 hq)
          simp only [hq, ↓reduceIte]
          split_ifs <;> omega
      · simp only [hr, ↓reduceIte]
        split_ifs <;> omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of the monitor adds no cell of a class other than `signing`. -/
theorem monitorCall_not_adds {c : HashClass} (hc : c ≠ .signing)
    {t : (WorldSpec (RoSpec hs C)).Domain}
    (h : GameCount.MonitorCall prims t) : ¬ Adds prims c t := by
  rcases t with _ | (_ | q | _)
  · exact h.elim
  · exact h.elim
  · rintro (⟨q', hq', -⟩ | ⟨-, -, rfl⟩)
    · exact (h : ∀ q', prims.setupCell q' ≠ q) q' hq'
    · exact hc rfl
  · exact h.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation with calls of `H` off the setup cells only, on the free copy, makes no call of
`Adds prims c` for a class other than `signing`. -/
theorem free_noAdds {c : HashClass} (hc : c ≠ .signing) {α : Type}
    {oa : OracleComp (LocalSpec hs C) α} (h : GameCount.OnlySign prims oa) :
    IsQueryBoundP (free oa) (Adds prims c) 0 :=
  (isQueryBoundP_congr_pred fun _ => not_not).1
    ((isQueryBoundP_zero_iff _ _).2 ((GameCount.allQueries_free prims h).mono
      fun _ ht => monitorCall_not_adds prims hc ht))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `F` calls `H` only off the setup cells. -/
theorem onlySign_F (seeds : C.Term → Seed) (x : Tsig.Point) :
    GameCount.OnlySign prims (Tsig.F prims.hash.toHash seeds x) := by
  unfold Tsig.F
  refine GameCount.onlySign_bind prims (GameCount.onlySign_mapM prims _ _ fun T => ?_) fun _ =>
    GameCount.onlySign_pure prims _
  exact (GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).prf (seeds T) x).2

end Calls

/-! ## The own calls of the phases with the programming calls -/

section Own

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {κ : Type} {G : OracleSpec κ} (prims : Primitives hs C)
    (c : HashClass)

/-- An own call in class `c` or a programming call. -/
def OwnAdds : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => InClass prims c t
  | .inl (.inr _) => True
  | .inr _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem adds_or {t : (WorldSpec (RoSpec hs C)).Domain} (h : Adds prims c t) :
    OwnAdds prims c t ∨ HonestIn prims c t := by
  rcases t with (t | t) | t
  · exact Or.inl h
  · exact Or.inl trivial
  · exact Or.inr h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound on the calls of `OwnAdds` for a computation of the adversary. -/
theorem ownAdds_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa (InClass prims c) n) :
    IsQueryBoundP (worldRoles.adversary oa) (OwnAdds prims c) n :=
  Vote.adversary_isQueryBoundP (OwnAdds prims c) oa n h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A free computation makes no call of `OwnAdds`. -/
theorem ownAdds_free {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    NoCall (OwnAdds prims c) (free oa) := by
  rw [noCall_iff]
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have e : free (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr t)) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u => free (k u) := by
      rw [free_bind]
      rfl
    rw [e]
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl not_false, fun u => by simpa using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound on the calls of `OwnAdds` for one round on the network. -/
theorem ownAdds_stepRound {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims c) step)
    (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E G α) :
    IsQueryBoundP (stepRound worldRoles D A state steps) (OwnAdds prims c) step := by
  unfold stepRound
  refine (isQueryBoundP_bind (ownAdds_adversary prims c _ step (hround _ _)) fun p _ => ?_).mono
      (Nat.add_zero _).le
  rw [← noCall_iff]
  obtain ⟨state', sent⟩ := p
  refine noCall_bind _ (noCall_sequenceFin _ _ fun j => ?_) fun _ => noCall_pure _ _
  split
  · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact ownAdds_free prims c _
  · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound on the calls of `OwnAdds` for the rounds of a phase. -/
theorem ownAdds_executeRounds {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims c) step) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E G α),
      IsQueryBoundP (executeRounds worldRoles D A fuel state steps) (OwnAdds prims c) (fuel * step)
  | 0, state, steps => trivial
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · trivial
    · refine (isQueryBoundP_bind (ownAdds_stepRound prims c D A step hround state steps)
        fun p _ => ?_).mono (by rw [Nat.succ_mul, Nat.add_comm])
      obtain ⟨state', steps', _⟩ := p
      exact ownAdds_executeRounds D A step hround fuel state' steps'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound on the calls of `OwnAdds` for a phase. -/
theorem ownAdds_executePhase {α : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims c) step) (fuel : ℕ)
    (state : A.State) (program : C.Party → PartyM (RoSpec hs C) C E G α) :
    IsQueryBoundP (executePhase worldRoles D A fuel state program) (OwnAdds prims c)
        (fuel * step) := by
  unfold executePhase startSteps
  refine (isQueryBoundP_bind (n := 0) ?_ fun steps _ =>
    ownAdds_executeRounds prims c D A step hround fuel state steps).mono (Nat.zero_add _).le
  rw [← noCall_iff]
  refine noCall_sequenceFin _ _ fun i => ?_
  split_ifs
  · exact noCall_pure _ _
  · exact ownAdds_free prims c _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The bound on the calls of `OwnAdds` for a real execution. -/
theorem ownAdds_realExecution {I O : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (start step : ℕ)
    (hstart : IsQueryBoundP A.start (InClass prims c) start)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (InClass prims c) step) (fuel : ℕ)
    (program : C.Party → I → PartyM (RoSpec hs C) C E RealSpec O) (x : C.Party → I) :
    IsQueryBoundP (realExecution D A fuel program x) (OwnAdds prims c) (start + fuel * step) := by
  unfold realExecution
  exact isQueryBoundP_bind (ownAdds_adversary prims c _ _ hstart) fun state _ =>
    ownAdds_executePhase prims c D A step hround fuel state _

end Own

/-! ## A potential through the game after the PRF hop -/

section Moves

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {σ : Type}
  (I : ℕ → FirstState hs C σ → StreamState hs C → Prop)

/-- A computation of the game that moves the potential `I k` to `I (k + n)`. -/
def Moves {α : Type} (n : ℕ) (m : FirstM hs C σ α) : Prop :=
  ∀ k s w, I k s w → ∀ z ∈ support ((m.run s).run w), I (k + n) z.1.2 z.2

variable {I}

theorem moves_pure {α : Type} (a : α) : Moves I 0 (pure a : FirstM hs C σ α) := by
  intro k s w hs z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

theorem moves_bind {α β : Type} {n l : ℕ} {m : FirstM hs C σ α} {f : α → FirstM hs C σ β}
    (hm : Moves I n m)
    (hf : ∀ a, Moves I l (f a)) : Moves I (n + l) (m >>= f) := by
  intro k s w hs z hz
  simp only [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [← Nat.add_assoc]
  exact hf y.1.1 (k + n) y.1.2 y.2 (hm k s w hs y hy) z hz

theorem moves_mono (hI : ∀ k k' s w, k ≤ k' → I k s w → I k' s w) {α : Type} {n l : ℕ}
    {m : FirstM hs C σ α}
    (h : Moves I n m) (hnl : n ≤ l) : Moves I l m :=
  fun k s w hs z hz => hI _ _ _ _ (by omega) (h k s w hs z hz)

/-- A computation with at most `n` calls of `p` moves the potential by `n` when each call of `p`
moves it by one and each other call by zero. -/
theorem moves_simulateQ (hI : ∀ k k' s w, k ≤ k' → I k s w → I k' s w) {κ : Type}
    {spec : OracleSpec κ}
    (impl : QueryImpl spec (FirstM hs C σ)) (p : κ → Prop)
    (h : ∀ q, Moves I (if p q then 1 else 0) (impl q)) {α : Type} (oa : OracleComp spec α) :
    ∀ n, IsQueryBoundP oa p n → Moves I n (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    rw [simulateQ_pure]
    exact moves_mono hI (moves_pure _) (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map]
    refine moves_mono hI (moves_bind (h q) fun y => ih y _ (hn.2 y)) ?_
    split_ifs with hq
    · have := hn.1.resolve_left (not_not.2 hq)
      omega
    · omega

theorem moves_get_bind {β : Type} {n : ℕ} {f : FirstState hs C σ → FirstM hs C σ β}
    (hf : ∀ s, Moves I n (f s)) :
    Moves I n (get >>= f) := by
  intro k s w hs z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact hf s k s w hs z hz

theorem moves_get : Moves I 0 (get : FirstM hs C σ _) := by
  intro k s w hs z hz
  simp only [StateT.run_get] at hz
  subst hz
  exact hs

theorem moves_modify (f : FirstState hs C σ → FirstState hs C σ)
    (h : ∀ k s w, I k s w → I k (f s) w) :
    Moves I 0 (modify f : FirstM hs C σ Unit) := by
  intro k s w hs z hz
  simp only [StateT.run_modify] at hz
  subst hz
  exact h k s w hs

end Moves

/-! ## The cells of a class through `firstRunWith` -/

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) (c : HashClass) (cost : Tree → ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The budget of the runs that remain, with the cost `cost tree` for each run of `tree`. -/
def remaining (runs : Tree → ℕ) : ℕ :=
  (runLimit - runs .top) * cost .top +
    ∑ b : Fin (2 ^ LAYER_HEIGHT), (runLimit - runs (.bottom b)) * cost (.bottom b)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- One more run of `tree` takes its cost from the budget of the runs that remain. -/
theorem remaining_update (runs : Tree → ℕ) (tree : Tree) (h : runs tree < runLimit) :
    remaining runLimit cost (Function.update runs tree (runs tree + 1)) + cost tree =
      remaining runLimit cost runs := by
  unfold remaining
  cases tree with
  | top =>
    have hb : ∀ b : Fin (2 ^ LAYER_HEIGHT),
        Function.update runs Tree.top (runs .top + 1) (.bottom b) = runs (.bottom b) :=
      fun b => Function.update_of_ne (by simp) _ _
    simp only [Function.update_self, hb]
    have e : runLimit - runs .top = (runLimit - (runs .top + 1)) + 1 := by omega
    rw [e]
    ring
  | bottom b =>
    have ht : Function.update runs (.bottom b) (runs (.bottom b) + 1) .top = runs .top :=
      Function.update_of_ne (by simp) _ _
    rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _
        (Finset.mem_univ b)]
    have he : ∀ b' ∈ Finset.univ.erase b,
        (runLimit - Function.update runs (.bottom b) (runs (.bottom b) + 1) (.bottom b')) * cost
            (.bottom b') =
          (runLimit - runs (.bottom b')) * cost (.bottom b') := by
      intro b' hb'
      rw [Function.update_of_ne]
      intro heq
      exact (Finset.mem_erase.1 hb').1 (Tree.bottom.inj heq)
    rw [Finset.sum_congr rfl he, Function.update_self]
    have e : runLimit - runs (.bottom b) = (runLimit - (runs (.bottom b) + 1)) + 1 := by omega
    rw [e]
    ring

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The potential of the count.
The cells of class `c` lie within `k'`, and `k'` with the budget of the runs that remain is at
most `k`. -/
def Pot {σ : Type} (k : ℕ) (s : FirstState hs C σ) (w : StreamState hs C) : Prop :=
  ∃ k', Within prims c w.1 k' ∧ k' + remaining runLimit cost s.real.runs ≤ k

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem pot_mono {σ : Type} :
    ∀ k k' (s : FirstState hs C σ) w, k ≤ k' → Pot prims runLimit c cost k s w →
      Pot prims runLimit c cost k' s w := by
  rintro k k' s w hkk' ⟨k'', hw, hk⟩
  exact ⟨k'', hw, hk.trans hkk'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The computation of the world of one run of `tree`, which `streamTreeRun` answers by
`streamWorld`. -/
def treeBlock (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) :
    OracleComp (WorldSpec (RoSpec hs C)) ((net.State × (C.Party → Option TreeOutput)) × Bool) := do
  let r ← executePhase worldRoles D net (treeFuel circuits settings) s.adversary fun i =>
    treeProgram prims.hash K circuits settings i (s.operators i) tree
  let bad ← worldRoles.honest
    (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys) tree r.2)
  pure (r, bad)

/-- `streamTreeRun` is the block run of `treeBlock`, with the result of `wrongOutput` as its
event. -/
theorem streamTreeRun_eq_blockRun (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    streamTreeRun prims K circuits settings D net =
      blockRun prims D (treeBlock prims K circuits settings D net) (fun z => z.1)
        (fun _ z _ => z.2) := by
  funext tree s
  refine StateT.ext fun w => ?_
  simp only [blockRun, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, Prod.mk.eta,
      bind_pure]
  rfl

/-- A computation of the world with at most `n` calls of `Adds prims c` moves the potential by
`n`. -/
theorem inStream_moves (D : C.Coalition) {σ β : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) β) (n : ℕ)
    (h : IsQueryBoundP oa (Adds prims c) n) :
    Moves (Pot prims runLimit c cost) n (inStream (σ := σ) prims D oa) := by
  rintro k s w ⟨k', hw, hk⟩ z hz
  simp only [inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨k' + n, simulateQ_within prims c D oa n h w k' hw y hy, ?_⟩
  change k' + n + remaining runLimit cost s.real.runs ≤ k + n
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem mayRun_lt {σ : Type} {D : C.Coalition} {s : RealState C σ} {tree : Tree}
    (h : mayRun runLimit D s tree) :
    s.runs tree < runLimit := by
  cases tree with
  | top => exact h.1
  | bottom b => exact h.2.1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An honest vote: one decoded call of `H` at the cell of a setup input of class `vote`. -/
def IsVote (hashed : OracleComp (LocalSpec hs C) Seed) : Prop :=
  ∃ q, queryClass q = .vote ∧
    hashed = liftStreams (prims.setupEquiv q <$> prims.setupQuery q)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A decoded call of `H` at a setup cell on the free copy makes at most `n` calls of `p` when its
call is one call of `p` only if `0 < n`. -/
theorem isQueryBoundP_free_setup (q : SetupQuery C) (p : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (n : ℕ) (hp : p (.inr (.inr (.inl (prims.setupCell q)))) → 0 < n) :
    IsQueryBoundP (free (liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q))) p n := by
  simp only [free, liftStreams, simulateQ_map, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 hp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Each vote of a tree is an honest vote. -/
theorem isVote_treeVote (tree : Tree) (output : TreeOutput) (hashed : OracleComp (LocalSpec hs C) Seed)
    (h : treeVote prims.hash tree output = some hashed) : IsVote prims hashed := by
  rcases tree with _ | b <;> rcases output with ⟨top, leaves⟩ | bottom <;>
    simp only [treeVote, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact ⟨.voteTop leaves top.root, rfl, by
      change liftStreams (prims.real.voteTop _ _) = _
      rw [prims.voteTop_eq]⟩
  · exact ⟨.voteBottom b bottom, rfl, by
      change liftStreams (prims.real.voteBottom _ _) = _
      rw [prims.voteBottom_eq]⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The vote after the seed generation is an honest vote. -/
theorem isVote_voteSeed (publicParam : PublicParam) :
    IsVote prims (prims.hash.voteSeed publicParam) :=
  ⟨.voteSeed publicParam, rfl, by
    change liftStreams (prims.real.voteSeed _) = _
    rw [prims.voteSeed_eq]⟩

omit [Field E] [Algebra Bit E] in
/-- Each round of honest votes makes at most `vote` calls of `Adds prims c`. -/
def VoteAdds (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (vote : ℕ) : Prop :=
  ∀ state (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
    (∀ j hashed, input j = some hashed → IsVote prims hashed) →
    IsQueryBoundP (voteRound worldRoles D net state input) (Adds prims c) vote

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- For a class other than `vote`, a vote costs one round of the adversary.
The hash call of an honest vote is in the class `vote`. -/
theorem voteRound_adds (hv : c ≠ .vote) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims c) step) :
    VoteAdds prims c D net step :=
  fun state input hinput => Vote.voteRound_isQueryBoundP D net state input
      (Adds prims c) step hround fun j hashed hq => by
    obtain ⟨q, hq', rfl⟩ := hinput j hashed hq
    exact isQueryBoundP_free_setup prims q _ 0 fun h =>
      (hv (hq'.symm.trans ((cellInClass_setupCell prims c q).1 h)).symm).elim

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- For a class other than `vote`, a vote makes no honest call in the class. -/
theorem voteRound_honestIn (hv : c ≠ .vote) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed))
    (hinput : ∀ j hashed, input j = some hashed → IsVote prims hashed) :
    IsQueryBoundP (voteRound worldRoles D net state input) (HonestIn prims c) 0 :=
  Vote.voteRound_isQueryBoundP D net state input _ 0 (fun _ _ =>
    ((isQueryBoundP_zero_iff _ fun _ => True).2 (allQueriesSatisfy_of_forall
        (fun _ => trivial) _)).of_imp
      fun _ => nofun) fun j hashed hq => by
    obtain ⟨q, hq', rfl⟩ := hinput j hashed hq
    exact isQueryBoundP_free_setup prims q _ 0 fun h =>
      (hv (hq'.symm.trans ((cellInClass_setupCell prims c q).1 h)).symm).elim

omit [Field E] [Algebra Bit E] in
/-- A run of `tree` that the game allows keeps the potential with the cost `cost tree + vote` for
each run, when the computation of its world has at most `cost tree` calls of `Adds prims c` and
its vote at most `vote`. -/
theorem firstTreeRun_pot (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree)
    (hblock : ∀ s, GameCount.Bound (Adds prims c) (block tree s) (cost tree)) (vote : ℕ)
    (hvote : VoteAdds prims c D net vote)
    (k : ℕ) (s : FirstState hs C net.State) (w : StreamState hs C)
    (hs : Pot prims runLimit c (fun tree => cost tree + vote) k s w)
    (hrun : s.real.runs tree < runLimit) :
    ∀ z ∈ support (((firstTreeRunOf prims D net (blockRun prims D block out event) ready tree).run
        s).run w),
      Pot prims runLimit c (fun tree => cost tree + vote) k z.1.2 z.2 := by
  intro z hz
  simp only [firstTreeRunOf, blockRun, inStream, StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_lift, bind_assoc, StateT.run_set, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨k', hw, hk⟩ := hs
  have hx' := simulateQ_within prims c D _ _ ((GameCount.bound_iff _ _ _).1
      (hblock s.real)) w k' hw x hx
  refine ⟨k' + cost tree + vote, simulateQ_within prims c D _ vote
      (hvote _ _ fun j hashed hq => ?_) _ _ hx' y hy, ?_⟩
  · obtain ⟨output, -, ho⟩ := Option.bind_eq_some_iff.1 hq
    exact isVote_treeVote prims tree output hashed ho
  have := remaining_update runLimit (fun tree => cost tree + vote) s.real.runs tree hrun
  change k' + cost tree + vote +
    remaining runLimit (fun tree => cost tree + vote) (Function.update s.real.runs tree
        (s.real.runs tree + 1)) ≤ k
  omega

omit [Field E] [Algebra Bit E] in
/-- The answers of the honest operators to the signing requests on the free copy make no call of
`Adds prims c`. -/
def SignQuiet : Prop :=
  ∀ (D : C.Coalition) (operator : OperatorState C) (log : SignLog C) (request : Tsig.Request C),
    IsQueryBoundP (worldRoles.honest (heldAnswer prims.hash.toHash D operator log request))
      (Adds prims c) 0

end Game

/-! ## The walk of the game for a potential -/

section GameWalk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition) (c : HashClass) {σ : Type}
  (I : ℕ → FirstState hs C σ → StreamState hs C → Prop)

attribute [local instance] inhabitedField

/-- A potential of the walk that the free computations with no call of `Adds prims c` keep. -/
def QuietKeeps : Prop :=
  ∀ {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β), IsQueryBoundP oa (Adds prims c) 0 →
    Moves I 0 (inStream (σ := σ) prims D oa)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A potential of the walk that reads only the operators and the run counts of the state. -/
def FrameKeeps : Prop :=
  ∀ k (s s' : FirstState hs C σ) w, s'.real.operators = s.real.operators →
    s'.real.runs = s.real.runs → I k s w → I k s' w

omit [Field E] [Algebra Bit E] in
/-- The runs of `tree` keep the potential when each allowed run keeps it. -/
theorem firstTreeRuns_walk (net : NetAdversary (RoSpec hs C) C E)
    (I : ℕ → FirstState hs C net.State → StreamState hs C → Prop)
    (run : RunOf hs C net.State) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) (htree : ∀ k s w, I k s w → s.real.runs tree < runLimit →
      ∀ z ∈ support (((firstTreeRunOf prims D net run ready tree).run s).run w), I k z.1.2 z.2) :
    ∀ count, Moves I 0 (firstTreeRunsOf prims runLimit D net run ready tree count)
  | 0 => moves_pure _
  | count + 1 => by
    intro k s w hs z hz
    unfold firstTreeRunsOf at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hmay
    · simp only [StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact firstTreeRuns_walk net I run ready tree htree count k y.1.2 y.2
        (htree k s w hs (mayRun_lt runLimit hmay) y hy) z hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs

omit [Field E] [Algebra Bit E] in
theorem firstTreeRequest_walk (net : NetAdversary (RoSpec hs C) C E)
    (I : ℕ → FirstState hs C net.State → StreamState hs C → Prop) (hc : c ≠ .signing)
    (run : RunOf hs C net.State)
    (ready : RealState C net.State → StreamState hs C → Prop)
    (b : Fin (2 ^ LAYER_HEIGHT)) (htree : ∀ k s w, I k s w → s.real.runs (.bottom b) < runLimit →
      ∀ z ∈ support (((firstTreeRunOf prims D net run ready (.bottom b)).run s).run w),
        I k z.1.2 z.2) (hquiet : QuietKeeps prims D c I) :
    Moves I 0 (firstTreeRequestOf prims runLimit D net run ready b) := by
  unfold firstTreeRequestOf
  refine moves_bind (n := 0) (l := 0) (firstTreeRuns_walk prims runLimit D net I run ready _ htree
      1)
    fun _ => moves_get_bind fun s => ?_
  split
  · exact moves_bind (n := 0) (l := 0) (hquiet _ (free_noAdds prims hc (onlySign_F prims _ _)))
      fun _ => moves_pure _
  · exact moves_pure _

omit [Field E] [Algebra Bit E] in
/-- The outcomes of a signing request: the answer of the operator on the free copy from the state
with the closed tree, and then its log. -/
theorem firstSignRequest_run (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C)
    (s : FirstState hs C σ) (w : StreamState hs C) (z) (hz : z ∈ support
      (((firstSignRequest (σ := σ) prims D i leafIndex request).run s).run w)) :
    ∃ y ∈ support ((simulateQ (streamWorld prims D) (worldRoles.honest
        (heldAnswer prims.hash.toHash D (s.real.operators i) s.real.log request))).run w),
      z.1.2 = { s with real := { s.real with
        closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true,
        log := y.1.2 } } ∧ z.2 = y.2 := by
  simp only [firstSignRequest, firstLift, inStream, StateT.run_bind, StateT.run_modify,
    StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hy, rfl, rfl⟩

omit [Field E] [Algebra Bit E] in
theorem firstSignRequest_walk (hsign : SignQuiet prims c) (hquiet : QuietKeeps prims D c I)
    (hframe : FrameKeeps I) (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Moves I 0 (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro k s w hI z hz
  obtain ⟨y, hy, hz₁, hz₂⟩ := firstSignRequest_run prims D i leafIndex request s w z hz
  let s' : FirstState hs C σ := { s with real := { s.real with
    closed := Function.update s.real.closed (Tsig.treeOf leafIndex) true } }
  have h₁ : I k s' w := hframe k s s' w rfl rfl hI
  have h₂ : I (k + 0) s' y.2 := hquiet _ (hsign D (s.real.operators i) s.real.log request) k s' w h₁
    ((y.1, s'), y.2) (by
      simp only [inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
        support_pure, Set.mem_singleton_iff]
      exact ⟨y, hy, rfl⟩)
  rw [hz₁, hz₂]
  exact hframe _ s' _ _ rfl rfl h₂

omit [Field E] [Algebra Bit E] in
/-- The signing phase moves the potential by the calls of `P` of the forger, when each forger call
moves it by one for a call of `P` and the signing oracles keep it. -/
theorem firstSigning_walk (hc : c ≠ .signing) (hsign : SignQuiet prims c)
    (A : Adversary (RoSpec hs C) C E) (run : RunOf hs C A.net.State)
    (I : ℕ → FirstState hs C A.net.State → StreamState hs C → Prop)
    (hmono : ∀ k k' s w, k ≤ k' → I k s w → I k' s w)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (htree : ∀ tree k s w, I k s w → s.real.runs tree < runLimit →
      ∀ z ∈ support (((firstTreeRunOf prims D A.net run ready tree).run s).run w), I k z.1.2 z.2)
    (hquiet : QuietKeeps prims D c I) (hframe : FrameKeeps I)
    (P : ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain → Prop)
    (hP : ∀ q, ¬ P (.inr q))
    (hcall : ∀ t, Moves I (if P (.inl t) then 1 else 0)
      (inStream prims D (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))))
    (forge : ℕ) (hforge : ∀ out, IsQueryBoundP (A.forge out) P forge) :
    Moves I forge (firstSigningOf prims runLimit D A run ready) := by
  unfold firstSigningOf
  refine moves_get_bind fun s => ?_
  split
  · exact moves_mono hmono (moves_pure _) (Nat.zero_le _)
  · refine moves_mono hmono (moves_bind (l := 0) (moves_simulateQ hmono
      _ P (fun q => ?_) _ forge (hforge _)) fun _ => moves_pure _) (by omega)
    rcases q with t | q | q
    · exact hcall t
    · simp only [hP, ↓reduceIte]
      rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
      · exact moves_pure _
      · exact firstTreeRequest_walk prims runLimit D c A.net I hc run ready b (htree _) hquiet
      all_goals exact firstSignRequest_walk prims D c I hsign hquiet hframe i e _
    · simp only [hP, ↓reduceIte]
      rcases q with _ | state
      · change Moves I 0 ((·.real.adversary) <$> get)
        rw [map_eq_bind_pure_comp]
        exact moves_bind (n := 0) (l := 0) moves_get fun _ => moves_pure _
      · exact moves_modify _ fun k s w hs => hframe k s _ w rfl rfl hs

end GameWalk

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) (c : HashClass) (cost : Tree → ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A call of the forger in the world with `PRG` in class `c`, namely a local call in class `c`. -/
def LiftedForgeIn {σ : Type} :
    ((unifSpec + RoSpec hs C) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inl t => InClass prims c t
  | .inr _ => False

omit [Field E] [Algebra Bit E] in
/-- The cells of class `c` at the end of `firstRunOf` for a block run lie within the calls of
`Adds prims c` of the seed generation, of `runLimit` runs of each tree, of one vote after the seed
generation and after each run, and of `forge`. -/
theorem firstRunOf_within (hc : c ≠ .signing) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    {β : Type}
    (block : Tree → RealState C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → A.net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (seed vote forge : ℕ)
    (hseed : GameCount.Bound (Adds prims c) (realExecution D A.net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) seed)
    (hvote : VoteAdds prims c D A.net vote)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims c) forge)
    (hblock : ∀ tree s, GameCount.Bound (Adds prims c) (block tree s) (cost tree))
    (hsign : SignQuiet prims c) :
    ∀ r ∈ support (firstRunOf prims runLimit D A (blockRun prims D block out event) ready),
      Within prims c r.2.1 (seed + vote + remaining runLimit (fun tree => cost tree + vote)
          (fun _ => 0) + forge) := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff, exists_eq_left,
      StateT.run_pure] at hr
  obtain ⟨t, ht, x, ⟨z, hz, hx⟩, rfl⟩ := hr
  have hw : Within prims c world.1 (0 + seed) :=
    simulateQ_within prims c D _ seed ((GameCount.bound_iff _ _ _).1 hseed) (∅, ∅) 0
        (within_empty prims c) _ hy
  have hw' : Within prims c t.2.1 (0 + seed + vote) :=
    simulateQ_within prims c D _ vote (hvote _ _ fun j hashed hq => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact isVote_voteSeed prims _) world _ hw t ht
  let cost' := fun tree => cost tree + vote
  have hstart : Pot prims runLimit c cost' (seed + vote + remaining runLimit cost' (fun _ => 0))
      (⟨seedState D t.1.1 keys t.1.2, if (seedState D t.1.1 keys t.1.2).flag then some
          (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 :=
    ⟨seed + vote, hw'.mono (by omega), le_rfl⟩
  have hquiet : QuietKeeps prims D c (σ := A.net.State) (Pot prims runLimit c cost') :=
    fun oa h => inStream_moves prims runLimit c cost' D oa 0 h
  have hframe : FrameKeeps (hs := hs) (C := C) (σ := A.net.State) (Pot prims runLimit c cost') := by
    rintro k s s' w - hruns ⟨k', hw, hk⟩
    exact ⟨k', hw, by rwa [show s'.real.runs = s.real.runs from hruns]⟩
  have hcall : ∀ t, Moves (σ := A.net.State) (Pot prims runLimit c cost')
      (if LiftedForgeIn prims c (σ := A.net.State) (.inl t) then 1 else 0)
      (inStream prims D (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))) := by
    intro t
    refine inStream_moves prims runLimit c cost' D _ _ ?_
    rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
      OracleComp.lift (OracleSpec.query t) from rfl, adversary_query]
    change IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp
        (WorldSpec (RoSpec hs C)) _) (Adds prims c)
      (if InClass prims c t then 1 else 0)
    rw [isQueryBoundP_query_iff]
    split_ifs with ht
    · exact fun _ => Nat.one_pos
    · exact fun h => absurd h ht
  have htree := fun tree => firstTreeRun_pot prims runLimit c cost D A.net block out event ready
      tree (hblock tree) vote hvote
  obtain ⟨k', hw', hk'⟩ := moves_bind (firstTreeRuns_walk prims runLimit D A.net
    (Pot prims runLimit c cost') _ ready .top (htree .top) runLimit) (fun _ => firstSigning_walk
      prims runLimit D c hc hsign A _ (Pot prims runLimit c cost') (pot_mono prims runLimit c cost')
        ready htree hquiet hframe
      (LiftedForgeIn prims c) (fun _ h => h) hcall forge hforge) _ _ t.2 hstart x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨z, hz, hx⟩)
  exact hw'.mono (by simp only [cost'] at hk'; omega)

omit [Field E] [Algebra Bit E] in
/-- The honest calls of class `c` of the seed generation on the network are at most `seed`. -/
def SeedHonest (seed : ℕ) : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E),
    GameCount.Bound (HonestIn prims c) (realExecution D net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) seed

/-- The honest calls of class `c` of one run of `tree` on the network are at most `honestRun
tree`. -/
def TreeHonest (honestRun : Tree → ℕ) : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
      (s : RealState C net.State),
    GameCount.Bound (HonestIn prims c) (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
        (honestRun tree)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem bound_of_noCall {κ α : Type} {spec : OracleSpec κ} {p : κ → Prop}
    {oa : OracleComp spec α} (h : NoCall p oa) : GameCount.Bound p oa 0 := by
  rw [GameCount.bound_iff, ← noCall_iff]
  exact h

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem seedBlock_bound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (start step seed : ℕ)
    (hstart : IsQueryBoundP net.start (InClass prims c) start)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims c) step)
    (hseed : SeedHonest prims (E := E) c seed) :
    GameCount.Bound (Adds prims c) (realExecution D net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ())
      (start + setupRounds * step + seed) := by
  rw [GameCount.bound_iff]
  exact isQueryBoundP_add (fun _ => adds_or prims c) _ _ _
    (ownAdds_realExecution prims c D net start step hstart hround _ _ _)
    ((GameCount.bound_iff _ _ _).1 (hseed D net))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem treeBlock_bound (hc : c ≠ .signing) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims c) step)
    (honestRun : Tree → ℕ)
    (htree : TreeHonest prims K circuits settings c honestRun) (tree : Tree)
    (s : RealState C net.State) :
    GameCount.Bound (Adds prims c) (treeBlock prims K circuits settings D net tree s)
      (treeFuel circuits settings * step + honestRun tree) := by
  unfold treeBlock
  refine GameCount.bound_mono (GameCount.bound_bind (m := 0) ((GameCount.bound_iff _ _ _).2
    (isQueryBoundP_add (fun _ => adds_or prims c) _ _ _
      (ownAdds_executePhase prims c D net step hround _ _ _)
      ((GameCount.bound_iff _ _ _).1 (htree D net tree s)))) fun r => ?_) (Nat.add_zero _).le
  exact GameCount.bound_mono (GameCount.bound_bind (n := 0) (m := 0) (bound_of_noCall
    (GameCount.wrongOutput_noCall prims D (Adds prims c)
      (fun _ ht => monitorCall_not_adds prims hc ht) _ _ _))
    fun _ => GameCount.bound_pure _ _) le_rfl

/-- The count of class `c` at the end of `firstRunWith`.
For each readiness test, coalition and adversary with the class budget `own`, the final hash
cache has the cells of class `c` within `own c + honest`. -/
def FirstCount [Fintype E] [DecidableEq E] (honest : ℕ) : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (own : HashClass → ℕ),
    DkgTsigClassBounded prims circuits settings runLimit A own →
      ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams ready),
        Within prims c r.2.1 (own c + honest)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A class bound of a computation of the network carries to the world with `PRG`. -/
theorem isQueryBoundP_liftStreams_inClass {α : Type} (oa : OracleComp (unifSpec + hs) α) (n : ℕ)
    (h : IsQueryBoundP oa (NetInClass prims c) n) :
    IsQueryBoundP (liftStreams (C := C) oa) (InClass prims c) n := by
  refine (isQueryBound_simulateQ_iff _ (fun t => match t with
    | .inl k => (.inl k : (LocalSpec hs C).Domain) | .inr x => .inr (.inl x)) _ _ ?_ oa n).2 ?_
  · intro t β k b
    rcases t with _ | _ <;> exact isQueryBound_query_bind_iff _ _ _ _ _
  · refine (isQueryBoundP_congr_pred (p := fun t => InClass prims c (match t with
      | .inl k => (.inl k : (LocalSpec hs C).Domain) | .inr x => .inr (.inl x))) ?_).2 h
    intro t
    rcases t with _ | _ <;> exact Iff.rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A class bound of the forger carries to the world with `PRG`. -/
theorem isQueryBoundP_forge_liftStreams (A : Adversary hs C E) (out : Tsig.PublicOutput) (n : ℕ)
    (h : IsQueryBoundP (A.forge out) (ForgeInClass prims c) n) :
    IsQueryBoundP (A.liftStreams.forge out) (LiftedForgeIn prims c) n := by
  refine (isQueryBound_forge_liftStreams_iff A out _ _ n).2 ?_
  refine (isQueryBoundP_congr_pred (p := fun t => LiftedForgeIn prims c (σ := A.net.State)
    (match t with
      | .inl (.inl k) => .inl (.inl k) | .inl (.inr x) => .inl (.inr (.inl x))
      | .inr t => .inr t)) ?_).2 h
  intro t
  rcases t with (_ | _) | _ <;> exact Iff.rfl

/-- The count of class `c` from the honest calls of the seed generation and of one run of each
tree, and from the answers of the signing requests.
The class is not `vote`, so the honest votes add no cell of class `c`. -/
theorem firstCount_of [Fintype E] [DecidableEq E] (hc : c ≠ .signing) (hv : c ≠ .vote)
    (seed : ℕ) (honestRun : Tree → ℕ)
    (hseed : SeedHonest prims (E := E) c seed)
    (htree : TreeHonest prims K circuits settings c honestRun) (hsign : SignQuiet prims c) :
    FirstCount prims K circuits settings runLimit c
      (seed + runLimit * (honestRun .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), honestRun
          (.bottom b))) := by
  intro D A ready own hA r hr
  obtain ⟨start, step, forge, hsum, hs, hround, hf⟩ := hA c
  have hs' := isQueryBoundP_liftStreams_inClass prims c _ _ hs
  have hround' := fun state sent =>
    isQueryBoundP_liftStreams_inClass prims c _ _ (hround state sent)
  unfold firstRunWith at hr
  rw [streamTreeRun_eq_blockRun] at hr
  have h := firstRunOf_within prims runLimit c
    (fun tree => treeFuel circuits settings * step + honestRun tree) hc D A.liftStreams _ _ _ ready
      (start + setupRounds * step + seed) step forge
      (seedBlock_bound prims c D A.liftStreams.net start step seed hs' hround' hseed)
      (voteRound_adds prims c hv D A.liftStreams.net step hround')
      (fun out => isQueryBoundP_forge_liftStreams prims c A out forge (hf out))
      (treeBlock_bound prims K circuits settings c hc D A.liftStreams.net step hround' honestRun
        htree) hsign r hr
  have e : remaining runLimit (fun tree => treeFuel circuits settings * step + honestRun tree +
      step) (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings * step + runLimit *
          (1 + 2 ^ LAYER_HEIGHT) * step +
        runLimit * (honestRun .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), honestRun (.bottom b)) := by
    simp only [remaining, Nat.sub_zero, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have e' : gameRounds circuits settings runLimit * step =
      setupRounds * step + step + runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings *
          step +
        runLimit * (1 + 2 ^ LAYER_HEIGHT) * step := by
    unfold gameRounds
    ring
  rw [e] at h
  exact h.mono (by omega)

end Game

end FirstCounts

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

namespace RecordedCache

open Ready (Keeps keeps_pure keeps_bind keeps_get_bind keeps_get keeps_modify keeps_lift
  keeps_simulateQ)

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The world of the first bad record of `s` is below `world`. -/
def Below {σ : Type} (s : FirstState hs C σ) (world : StreamState hs C) : Prop :=
  ∀ stage w, s.first = some (stage, w) → w ≤ world

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem below_grow {σ : Type} (s : FirstState hs C σ) (w w' : StreamState hs C) (h : Below s w)
    (hle : w ≤ w') :
    Below s w' :=
  fun stage w₁ hw => le_trans (h stage w₁ hw) hle

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each run of the run `run` grows the world. -/
def GrowsWorld {σ : Type} (run : RunOf hs C σ) : Prop :=
  ∀ tree s world, ∀ x ∈ support ((run tree s).run world), world ≤ x.2

omit [Field E] [Algebra Bit E] in
/-- Each outcome of a block run has an outcome of its block with the same world. -/
theorem blockRun_world {σ β : Type} (D : C.Coalition)
    (block : Tree → RealState C σ → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → σ × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool) (tree : Tree)
    (s : RealState C σ) (world : StreamState hs C) :
    ∀ x ∈ support ((blockRun prims D block out event tree s).run world),
      ∃ y ∈ support ((simulateQ (streamWorld prims D) (block tree s)).run world), x.2 = y.2 := by
  intro x hx
  simp only [blockRun, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

omit [Field E] [Algebra Bit E] in
/-- A block run grows the world, since `streamWorld` answers its block. -/
theorem blockRun_grows {σ β : Type} (D : C.Coalition)
    (block : Tree → RealState C σ → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → σ × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool) :
    GrowsWorld (blockRun prims D block out event) := by
  intro tree s world x hx
  obtain ⟨y, hy, he⟩ := blockRun_world prims D block out event tree s world x hx
  rw [he]
  exact Ready.simulateQ_le prims D _ world y hy

omit [Field E] [Algebra Bit E] in
theorem firstTreeRun_below (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State)
    (hgrow : GrowsWorld run) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) :
    Keeps Below (firstTreeRunOf prims D net run ready tree) := by
  intro s world hs z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      bind_assoc, StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have hvote : x.2 ≤ y.2 := Ready.simulateQ_le prims D _ x.2 y hy
  have hgrow : world ≤ y.2 := le_trans (hgrow tree s.real world x hx) hvote
  intro stage w hw
  change ((s.first <|> if ready s.real world then none
    else some (.unready tree (s.real.runs tree), world)) <|>
      if x.1.2 then some (.run tree (s.real.runs tree), x.2) else none) = some (stage, w) at hw
  cases hfirst : s.first with
  | some v =>
    rw [hfirst, Ready.some_orElse, Ready.some_orElse] at hw
    exact le_trans (hs stage w (hfirst.trans hw)) hgrow
  | none =>
    rw [hfirst, Ready.none_orElse] at hw
    by_cases hready : ready s.real world
    · rw [ite_eq_left hready, Ready.none_orElse] at hw
      split_ifs at hw
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
        exact hvote
    · rw [ite_eq_right hready, Ready.some_orElse] at hw
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      exact hgrow

omit [Field E] [Algebra Bit E] in
theorem inStream_below (D : C.Coalition) {σ β : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    Keeps Below (inStream (σ := σ) prims D oa) :=
  keeps_lift below_grow (Ready.simulateQ_le prims D oa)

omit [Field E] [Algebra Bit E] in
theorem firstTreeRuns_below (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State)
    (hgrow : GrowsWorld run) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) :
    ∀ count, Keeps Below (firstTreeRunsOf prims runLimit D net run ready tree count)
  | 0 => keeps_pure _
  | count + 1 => by
    unfold firstTreeRunsOf
    refine keeps_get_bind fun s => ?_
    split_ifs
    · exact keeps_bind (firstTreeRun_below prims D net run hgrow ready tree) fun _ =>
        firstTreeRuns_below D net run hgrow ready tree count
    · exact keeps_pure _

omit [Field E] [Algebra Bit E] in
theorem firstTreeRequest_below (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State)
    (hgrow : GrowsWorld run) (ready : RealState C net.State → StreamState hs C → Prop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Keeps Below (firstTreeRequestOf prims runLimit D net run ready b) := by
  unfold firstTreeRequestOf
  refine keeps_bind (firstTreeRuns_below prims runLimit D net run hgrow ready _ 1) fun _ =>
    keeps_get_bind fun s => ?_
  split
  · exact keeps_bind (inStream_below prims D _) fun _ => keeps_pure _
  · exact keeps_pure _

omit [Field E] [Algebra Bit E] in
theorem firstSignRequest_below (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Keeps Below (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  intro s w hs z hz
  obtain ⟨y, hy, hz₁, hz₂⟩ := FirstCounts.firstSignRequest_run prims D i leafIndex request s w z hz
  rw [hz₁, hz₂]
  exact below_grow s w y.2 hs (Ready.simulateQ_le prims D _ w y hy)

omit [Field E] [Algebra Bit E] in
theorem firstOracles_below (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State)
    (hgrow : GrowsWorld run) (ready : RealState C net.State → StreamState hs C → Prop)
    (request : Tsig.Request C) :
    Keeps Below (firstOraclesOf prims runLimit D net run ready request) := by
  rcases request with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact keeps_pure _
  · exact firstTreeRequest_below prims runLimit D net run hgrow ready b
  · exact firstSignRequest_below prims D i e _
  · exact firstSignRequest_below prims D i e _

omit [Field E] [Algebra Bit E] in
theorem firstSigning_below (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State)
    (hgrow : GrowsWorld run) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    Keeps Below (firstSigningOf prims runLimit D A run ready) := by
  unfold firstSigningOf
  refine keeps_get_bind fun s => ?_
  split
  · exact keeps_pure _
  · refine keeps_bind (keeps_simulateQ _ (fun q => ?_) _) fun _ => keeps_pure _
    rcases q with t | q | q
    · exact inStream_below prims D _
    · exact firstOracles_below prims runLimit D A.net run hgrow ready q
    · rcases q with _ | state
      · change Keeps Below ((·.real.adversary) <$> get)
        rw [map_eq_bind_pure_comp]
        exact keeps_bind keeps_get fun _ => keeps_pure _
      · exact keeps_modify _ fun s w hs => hs

omit [Field E] [Algebra Bit E] in
/-- Each world that `firstRunOf` records with the first bad event is below the final world, for
each run that grows the world. -/
theorem recordedBelowOf (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State)
    (hgrow : GrowsWorld run) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (firstRunOf prims runLimit D A run ready), ∀ stage w, r.1.first = some
        (stage, w) → w ≤ r.2 := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff, exists_eq_left,
      StateT.run_pure] at hr
  obtain ⟨t, ht, x, ⟨z, hz, hx⟩, rfl⟩ := hr
  have hstart : Below (⟨seedState D t.1.1 keys t.1.2,
      if (seedState D t.1.1 keys t.1.2).flag then some (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    intro stage w hw
    split_ifs at hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact Ready.simulateQ_le prims D _ world t ht
  exact keeps_bind (firstTreeRuns_below prims runLimit D A.net run hgrow ready .top runLimit)
    (fun _ => firstSigning_below prims runLimit D A run hgrow ready) _ t.2 hstart x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨z, hz, hx⟩)

end Game

end RecordedCache

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
