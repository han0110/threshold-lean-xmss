module

public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Setup
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Split

/-!
# The birthday bound of one domain of the hash cache through the game

A cache with at most `k` cells of a domain `P` and no collision in `P` gets a collision with
probability at most `birthdaySum k N = ∑ j < N - k, (k + j) / 2^256`, when the computation adds
at most `N - k` cells of `P`. The module carries this bound through the game after the PRF hop
and gives the bound `(q + H)² / 2^257` at the world of the first bad record, with `H` the honest
budget of the domain.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace Collision

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-! ## The birthday sum -/

/-- The birthday sum `∑ j < N - k, (k + j) / 2^256` of the cells `k` to `N - 1`. -/
def birthdaySum (k N : ℕ) : ℝ≥0∞ := ∑ j ∈ Finset.range (N - k), ((k + j : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- The birthday sum from no cell is at most `N² / 2^257`. -/
theorem birthdaySum_zero_le (N : ℕ) : (birthdaySum 0 N).toReal ≤ ((N ^ 2 : ℕ) : ℝ) / 2 ^ 257 := by
  have hfin : ∀ j ∈ Finset.range N, ((0 + j : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := by
    intros; finiteness
  unfold birthdaySum
  rw [Nat.sub_zero, ENNReal.toReal_sum hfin]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← Finset.sum_div, Nat.zero_add]
  have hsum : ∀ n : ℕ, 2 * (∑ j ∈ Finset.range n, (j : ℝ)) ≤ (n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast at *
      nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h256 : (0 : ℝ) ≤ 2 ^ 256 := by positivity
  have e : (2 : ℝ) ^ 257 = 2 ^ 256 * 2 := pow_succ 2 256
  push_cast
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right (hsum N) h256]

/-! ## The birthday bound of a computation of the world -/

/-- The step of `world_birthday` at a local call on the hash cache. -/
theorem world_local_case (prims : Primitives hs C) (D : C.Coalition) (P : SetupQuery C → Prop)
    {α γ : Type}
    (u : (LocalSpec hs C).Domain) (f : (LocalSpec hs C).Range u → OracleComp (WorldSpec
        (RoSpec hs C)) α) (n : ℕ)
    (G : α → StateT (StreamState hs C) ProbComp γ) (N M : ℕ) (hn : ¬ SplitRegionCounted prims P u ∨ 0 < n)
    (hf : ∀ r, IsQueryBoundP (f r) (WorldRegionCounted prims P) (if SplitRegionCounted prims P u then n - 1
        else n))
    (hp : ∀ r, IsQueryBoundP (f r) WorldProgramQuery 0)
    (ih : ∀ r n', IsQueryBoundP (f r) (WorldRegionCounted prims P) n' → IsQueryBoundP
        (f r) WorldProgramQuery 0 →
      ∀ (G : α → StateT (StreamState hs C) ProbComp γ) (N M : ℕ),
      (∀ a (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
        SplitCacheBound (splitRegionCache prims P cache) k → k + M ≤ N →
        Pr{let z ← (G a).run (cache, hidden)}[DomainCollision prims P z.2.1] ≤ birthdaySum k N) →
      ∀ (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
        SplitCacheBound (splitRegionCache prims P cache) k → k + n' + M ≤ N →
        Pr{let z ← (simulateQ (streamWorld prims D) (f r) >>= G).run (cache, hidden)}[
          DomainCollision prims P z.2.1] ≤ birthdaySum k N)
    (hG : ∀ a (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
      SplitCacheBound (splitRegionCache prims P cache) k → k + M ≤ N →
      Pr{let z ← (G a).run (cache, hidden)}[DomainCollision prims P z.2.1] ≤ birthdaySum k N)
    (cache : hs.QueryCache) (hidden : HiddenCache C) (k : ℕ) (hno : ¬ DomainCollision prims P cache)
    (hk : SplitCacheBound (splitRegionCache prims P cache) k) (hkN : k + n + M ≤ N) :
    Pr{let z ← (onHash (prims.localAnswer u) >>= fun r =>
      simulateQ (streamWorld prims D) (f r) >>= G).run (cache, hidden)}[DomainCollision prims P z.2.1] ≤
      birthdaySum k N := by
  unfold birthdaySum
  refine streamRegion_local_step prims P u _ (N - k) k ?_ cache hidden hno hk ?_
  · rcases hn with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  intro n' k' h1 h2 r s hs hsk
  by_cases hc : SplitRegionCounted prims P u
  · obtain ⟨rfl, rfl⟩ := h1 hc
    have hpos : 0 < n := hn.resolve_left (not_not.2 hc)
    have h := ih r (n - 1) (by simpa [hc] using hf r) (hp r) G N M hG s hidden (k + 1) hs hsk
        (by omega)
    unfold birthdaySum at h
    rwa [Nat.sub_sub]
  · obtain ⟨rfl, rfl⟩ := h2 hc
    exact ih r _ (by simpa [hc] using hf r) (hp r) G N M hG s hidden _ hs hsk hkN

/-- A computation of the world in `streamWorld`, followed by a continuation, keeps the birthday sum.
The computation makes at most `n` calls that add a cell of `P` and no programming call.
The continuation has the birthday sum from each cache with no collision in `P` and with at most
`k` cells of `P`, for `k + M ≤ N`. -/
theorem world_birthday (prims : Primitives hs C) (D : C.Coalition) (P : SetupQuery C → Prop) {α γ : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) : ∀ n, IsQueryBoundP oa (WorldRegionCounted prims P) n →
    IsQueryBoundP oa WorldProgramQuery 0 →
    ∀ (G : α → StateT (StreamState hs C) ProbComp γ) (N M : ℕ),
    (∀ a (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
      SplitCacheBound (splitRegionCache prims P cache) k → k + M ≤ N →
      Pr{let z ← (G a).run (cache, hidden)}[DomainCollision prims P z.2.1] ≤ birthdaySum k N) →
    ∀ (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
      SplitCacheBound (splitRegionCache prims P cache) k → k + n + M ≤ N →
      Pr{let z ← (simulateQ (streamWorld prims D) oa >>= G).run (cache, hidden)}[DomainCollision prims P
          z.2.1] ≤
        birthdaySum k N := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ G N M hG cache hidden k hno hk hkN
    rw [simulateQ_pure, pure_bind]
    exact hG a cache hidden k hno hk (by omega)
  | query_bind t f ih =>
    intro n hn hp G N M hG cache hidden k hno hk hkN
    rw [isQueryBoundP_query_bind_iff] at hn hp
    have hp' : ∀ r, IsQueryBoundP (f r) WorldProgramQuery 0 := fun r => by
      simpa using hp.2 r
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      bind_assoc]
    rcases t with (u | y) | (v | q | x)
    · exact world_local_case prims D P u f n G N M hn.1 hn.2 hp'
        (fun r => ih r) hG cache hidden k hno hk hkN
    · exact absurd hp.1 (by simp [WorldProgramQuery])
    · exact world_local_case prims D P (.inl v) f n G N M hn.1 hn.2 hp'
        (fun r => ih r) hG cache hidden k hno
        hk hkN
    · exact world_local_case prims D P (.inr (.inl q)) f n G N M hn.1 hn.2 hp'
        (fun r => ih r) hG cache hidden
        k hno hk hkN
    · by_cases hx : Hidden D x.1.1
      · rw [show streamWorld prims D (Sum.inr (Sum.inr (Sum.inr x))) = _ from
          ite_eq_left_of_eq_true _ _ (eq_true hx), StateT.run_bind, StateT.run_mk, bind_map_left]
        apply prEvent_bind_le_of_forall_le_of_support
        intro r _
        exact ih r.1 n ((hn.2 r.1).mono (by split_ifs <;> omega))
            (hp' r.1) G N M hG cache r.2 k hno hk hkN
      · rw [show streamWorld prims D (Sum.inr (Sum.inr (Sum.inr x))) =
          onHash (prims.localAnswer (.inr (.inr x))) from ite_eq_right_of_eq_false _ _
              (eq_false hx)]
        exact world_local_case prims D P (.inr (.inr x)) f n G N M hn.1 hn.2 hp'
            (fun r => ih r) hG cache
          hidden k hno hk hkN

/-! ## The birthday bound through the game after the PRF hop -/

section Walk

open FirstCounts (remaining)

variable {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) (P : SetupQuery C → Prop) (cost : Tree → ℕ) (N : ℕ)

/-- From the state `s` of the game and a cache with no collision in `P` and at most `k` cells of
`P`, with `k`, the budget of the runs that remain and `L` at most `N`, the computation `m` gives
a collision in `P` with probability at most `birthdaySum k N`. -/
def SafeFrom {σ β : Type} (L : ℕ) (s : FirstState hs C σ) (m : FirstM hs C σ β) : Prop :=
  ∀ (cache : hs.QueryCache) (hidden : HiddenCache C) k, ¬ DomainCollision prims P cache →
    SplitCacheBound (splitRegionCache prims P cache) k →
      k + remaining runLimit cost s.real.runs + L ≤ N →
    Pr{let z ← (m.run s).run (cache, hidden)}[DomainCollision prims P z.2.1] ≤ birthdaySum k N

/-- The computation `m` keeps the birthday sum from each state, with the room `L`. -/
def Safe {σ β : Type} (L : ℕ) (m : FirstM hs C σ β) : Prop :=
  ∀ s, SafeFrom prims runLimit P cost N L s m

/-- From the state `s`, the computation `m` and then a continuation that keeps the birthday sum with
the room `L` keep it with the room `n + L`.
So `m` adds at most `n` cells of `P` beyond the budget of the runs that remain. -/
def BirthFrom {σ α : Type} (s : FirstState hs C σ) (n : ℕ) (m : FirstM hs C σ α) : Prop :=
  ∀ (β : Type) (F : α → FirstM hs C σ β) (L : ℕ), (∀ a, Safe prims runLimit P cost N L (F a)) →
    SafeFrom prims runLimit P cost N (n + L) s (m >>= F)

/-- `BirthFrom` from each state. -/
def Birth {σ α : Type} (n : ℕ) (m : FirstM hs C σ α) : Prop :=
  ∀ s, BirthFrom prims runLimit P cost N s n m

variable {prims runLimit P cost N}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem safeFrom_mono {σ β : Type} {L L' : ℕ} {s : FirstState hs C σ} {m : FirstM hs C σ β}
    (h : SafeFrom prims runLimit P cost N L s m) (hL : L ≤ L') :
    SafeFrom prims runLimit P cost N L' s m :=
  fun cache hidden k hno hk hkN => h cache hidden k hno hk (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birthFrom_mono {σ α : Type} {s : FirstState hs C σ} {n n' : ℕ} {m : FirstM hs C σ α}
    (h : BirthFrom prims runLimit P cost N s n m) (hn : n ≤ n') :
    BirthFrom prims runLimit P cost N s n' m :=
  fun β F L hF => safeFrom_mono (h β F L hF) (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_mono {σ α : Type} {n n' : ℕ} {m : FirstM hs C σ α}
    (h : Birth prims runLimit P cost N n m) (hn : n ≤ n') :
    Birth prims runLimit P cost N n' m :=
  fun s => birthFrom_mono (h s) hn

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_pure {σ α : Type} (a : α) :
    Birth prims runLimit P cost N 0 (pure a : FirstM hs C σ α) := by
  intro s β F L hF
  rw [pure_bind, Nat.zero_add]
  exact hF a s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birthFrom_bind {σ α β : Type} {s : FirstState hs C σ} {n l : ℕ} {m : FirstM hs C σ α}
    {f : α → FirstM hs C σ β} (hm : BirthFrom prims runLimit P cost N s n m)
    (hf : ∀ a, Birth prims runLimit P cost N l (f a)) :
    BirthFrom prims runLimit P cost N s (n + l) (m >>= f) := by
  intro γ F L hF
  rw [bind_assoc, Nat.add_assoc]
  exact hm γ (fun a => f a >>= F) (l + L) fun a s' => hf a s' γ F L hF

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_bind {σ α β : Type} {n l : ℕ} {m : FirstM hs C σ α} {f : α → FirstM hs C σ β}
    (hm : Birth prims runLimit P cost N n m) (hf : ∀ a, Birth prims runLimit P cost N l (f a)) :
    Birth prims runLimit P cost N (n + l) (m >>= f) :=
  fun s => birthFrom_bind (hm s) hf

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_get_bind {σ β : Type} {n : ℕ} {f : FirstState hs C σ → FirstM hs C σ β}
    (hf : ∀ s, BirthFrom prims runLimit P cost N s n (f s)) :
    Birth prims runLimit P cost N n (get >>= f) := by
  intro s γ F L hF cache hidden k hno hk hkN
  have h := hf s γ F L hF cache hidden k hno hk hkN
  simpa only [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_get {σ : Type} :
    Birth prims runLimit P cost N 0 (get : FirstM hs C σ (FirstState hs C σ)) := by
  intro s β F L hF cache hidden k hno hk hkN
  have h := hF s s cache hidden k hno hk (by omega)
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem birth_modify {σ : Type} (f : FirstState hs C σ → FirstState hs C σ)
    (hf : ∀ s, (f s).real.runs = s.real.runs) :
    Birth prims runLimit P cost N 0 (modify f : FirstM hs C σ Unit) := by
  intro s β F L hF cache hidden k hno hk hkN
  have h := hF () (f s) cache hidden k hno hk (by rw [hf]; omega)
  simpa only [StateT.run_bind, StateT.run_modify, pure_bind] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Setting a state with the same run counts, and then a computation from that state. -/
theorem birthFrom_set_bind {σ β : Type} {l : ℕ} (s s' : FirstState hs C σ)
    (hruns : s'.real.runs = s.real.runs) (g : PUnit → FirstM hs C σ β)
    (hg : BirthFrom prims runLimit P cost N s' l (g ⟨⟩)) :
    BirthFrom prims runLimit P cost N s l (set s' >>= g) := by
  intro γ F L hF cache hidden k hno hk hkN
  have h := hg γ F L hF cache hidden k hno hk (by rw [hruns]; exact hkN)
  simpa only [bind_assoc, StateT.run_bind, StateT.run_set, pure_bind] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation with at most `n` calls of `p` keeps the birthday sum with `n` more cells when each
call of `p` adds at most one cell and each other call none. -/
theorem birth_simulateQ {σ : Type} {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (FirstM hs C σ)) (p : κ → Prop)
    (h : ∀ q, Birth prims runLimit P cost N (if p q then 1 else 0) (impl q)) {α : Type}
    (oa : OracleComp spec α) :
    ∀ n, IsQueryBoundP oa p n → Birth prims runLimit P cost N n (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    rw [simulateQ_pure]
    exact birth_mono (birth_pure _) (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map]
    refine birth_mono (birth_bind (h q) fun y => ih y _ (hn.2 y)) ?_
    split_ifs with hq
    · have := hn.1.resolve_left (not_not.2 hq)
      omega
    · omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem safe_pure {σ β : Type} (L : ℕ) (b : β) : Safe prims runLimit P cost N L
    (pure b : FirstM hs C σ β) := by
  intro s cache hidden k hno _ _
  simp [hno]

variable (prims)

/-- A computation of the world with at most `n` calls that add a cell of `P` and no programming
call keeps the birthday sum with `n` more cells. -/
theorem inStream_birth (D : C.Coalition) {σ α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (n : ℕ) (hn : IsQueryBoundP oa (WorldRegionCounted prims P) n)
    (hp : IsQueryBoundP oa WorldProgramQuery 0) :
    Birth prims runLimit P cost N n (inStream (σ := σ) prims D oa) := by
  intro s β F L hF cache hidden k hno hk hkN
  simp only [inStream, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact world_birthday prims D P oa n hn hp (fun a => (F a).run s) N
      (remaining runLimit cost s.real.runs + L)
    (fun a cache hidden k hno hk hkN => hF a s cache hidden k hno hk
        (by omega)) cache hidden k hno hk
    (by omega)

/-- A computation of the world from the state `s`, and then a computation from the same state. -/
theorem birthFrom_inStream_bind (D : C.Coalition) {σ α β : Type} (s : FirstState hs C σ)
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (n l : ℕ)
    (hn : IsQueryBoundP oa (WorldRegionCounted prims P) n)
    (hp : IsQueryBoundP oa WorldProgramQuery 0) (g : α → FirstM hs C σ β)
    (hg : ∀ a, BirthFrom prims runLimit P cost N s l (g a)) :
    BirthFrom prims runLimit P cost N s (n + l) (inStream prims D oa >>= g) := by
  intro γ F L hF cache hidden k hno hk hkN
  simp only [inStream, bind_assoc, StateT.run_bind, StateT.run_lift, pure_bind]
  exact world_birthday prims D P oa n hn hp (fun a => (g a >>= F).run s) N
      (remaining runLimit cost s.real.runs + (l + L))
    (fun a cache hidden k hno hk hkN => hg a γ F L hF cache hidden k hno hk (by omega))
    cache hidden k hno hk (by omega)

/-- A computation of the state monad, followed by a continuation on its result and its final
state. -/
theorem run_bind_mk {σ α γ : Type} (m : StateT σ ProbComp α) (w : σ) (H : α × σ → ProbComp
    (γ × σ)) :
    (m.run w >>= H) = (m >>= fun a => StateT.mk fun w' => H (a, w')).run w := by
  simp

omit [Field E] [Algebra Bit E] in
/-- The world computation `block tree s` of each run of `tree` makes at most `cost tree` calls that
add a cell of `P` and no programming call. -/
def BlockBound {σ β : Type} (P : SetupQuery C → Prop) (cost : Tree → ℕ)
    (block : Tree → RealState C σ → OracleComp (WorldSpec (RoSpec hs C)) β) (tree : Tree) : Prop :=
  ∀ s : RealState C σ,
    GameCount.Bound (WorldRegionCounted prims P) (block tree s) (cost tree) ∧
      GameCount.Bound WorldProgramQuery (block tree s) 0

omit [Field E] [Algebra Bit E] in
/-- Each round of honest votes makes at most `vote` calls that add a cell of `P` and no
programming call. -/
def VoteBound (P : SetupQuery C → Prop) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (vote : ℕ) : Prop :=
  ∀ state (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed)),
    (∀ j hashed, input j = some hashed → FirstCounts.IsVote prims hashed) →
    IsQueryBoundP (voteRound worldRoles D net state input) (WorldRegionCounted prims P) vote ∧
      IsQueryBoundP (voteRound worldRoles D net state input) WorldProgramQuery 0

omit [Field E] [Algebra Bit E] in
/-- A run of `tree` that the game allows takes its cells and the cells of its vote from the budget
of the runs that remain, with the cost `cost tree + vote` for each run. -/
theorem firstTreeRun_birthFrom (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree)
    (hblock : BlockBound prims P cost block tree)
    (vote : ℕ) (hvote : VoteBound prims P D net vote) (s : FirstState hs C net.State)
    (hrun : s.real.runs tree < runLimit) :
    BirthFrom prims runLimit P (fun tree => cost tree + vote) N s 0
      (firstTreeRunOf prims D net (blockRun prims D block out event) ready tree) := by
  intro γ F L hF cache hidden k hno hk hkN
  unfold firstTreeRunOf blockRun inStream
  simp only [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      StateT.run_set]
  rw [run_bind_mk]
  obtain ⟨h1, h2⟩ := hblock s.real
  have hrem := FirstCounts.remaining_update runLimit (fun tree => cost tree + vote) s.real.runs
      tree hrun
  refine world_birthday prims D P (block tree s.real) (cost tree)
    ((GameCount.bound_iff _ _ _).1 h1) ((GameCount.bound_iff _ _ _).1 h2) _ N
    (vote + remaining runLimit (fun tree => cost tree + vote) (Function.update s.real.runs tree
        (s.real.runs tree + 1)) +
      L) ?_ cache hidden k hno hk (by omega)
  intro a c' h' k' hno' hk' hkN'
  rw [StateT.run_mk]
  dsimp only
  rw [run_bind_mk]
  obtain ⟨h3, h4⟩ := hvote (out a).1 (fun i => ((out a).2 i).bind (treeVote prims.hash tree))
    fun j hashed hq => by
      obtain ⟨output, -, ho⟩ := Option.bind_eq_some_iff.1 hq
      exact FirstCounts.isVote_treeVote prims tree output hashed ho
  refine world_birthday prims D P _ vote h3 h4 _ N
    (remaining runLimit (fun tree => cost tree + vote) (Function.update s.real.runs tree
        (s.real.runs tree + 1)) + L)
    ?_ c' h' k' hno' hk' (by omega)
  intro b c'' h'' k'' hno'' hk'' hkN''
  rw [StateT.run_mk]
  exact hF () _ c'' h'' k'' hno'' hk'' (by
    change k'' + remaining runLimit (fun tree => cost tree + vote) (Function.update s.real.runs tree
      (s.real.runs tree + 1)) + L ≤ N
    omega)

omit [Field E] [Algebra Bit E] in
theorem firstTreeRuns_birth (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree)
    (hblock : BlockBound prims P cost block tree)
    (vote : ℕ) (hvote : VoteBound prims P D net vote) :
    ∀ count, Birth prims runLimit P (fun tree => cost tree + vote) N 0
      (firstTreeRunsOf prims runLimit D net (blockRun prims D block out event) ready tree count)
  | 0 => birth_pure _
  | count + 1 => by
    unfold firstTreeRunsOf
    refine birth_get_bind fun s => ?_
    split_ifs with hmay
    · exact birthFrom_bind (n := 0) (l := 0) (firstTreeRun_birthFrom prims D net block out event
        ready tree hblock vote hvote s (FirstCounts.mayRun_lt runLimit hmay)) fun _ =>
          firstTreeRuns_birth D net block out event ready tree hblock vote hvote count
    · exact birth_pure () s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A local call that adds a cell of `P` is in class `c` when each input of `P` is in class `c`. -/
theorem inClass_of_counted {c : HashClass} (hPc : ∀ q, P q → queryClass q = c)
    {u : (LocalSpec hs C).Domain}
    (h : SplitRegionCounted prims P u) : InClass prims c u := by
  obtain ⟨t, ht, q, hPq, rfl⟩ := h
  rcases u with n | r | x
  · simp [splitLocalHashInput] at ht
  · by_cases hr : IsFixed prims r
    · simp [splitLocalHashInput, hr] at ht
    · simp only [splitLocalHashInput, hr, ↓reduceIte, Option.some.injEq] at ht
      subst ht
      exact (cellInClass_setupCell prims c q).2 (hPc q hPq)
  · simp only [splitLocalHashInput, Option.some.injEq] at ht
    have hq := prims.setupCell_injective ht
    subst hq
    exact (hPc _ hPq).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A call of the world that adds a cell of `P` is a call of `Adds prims c`. -/
theorem adds_of_counted {c : HashClass} (hPc : ∀ q, P q → queryClass q = c)
    {t : (WorldSpec (RoSpec hs C)).Domain}
    (h : WorldRegionCounted prims P t) : FirstCounts.Adds prims c t := by
  rcases t with (u | y) | u
  · exact inClass_of_counted prims hPc h
  · trivial
  · exact inClass_of_counted prims hPc h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A programming call is a call of `Adds prims c`. -/
theorem adds_of_program {c : HashClass} {t : (WorldSpec (RoSpec hs C)).Domain}
    (h : WorldProgramQuery t) :
    FirstCounts.Adds prims c t := by
  rcases t with (u | y) | u
  · exact h.elim
  · trivial
  · exact h.elim

/-- A computation of the world with no call of `Adds prims c` keeps the birthday sum with no more
cell. -/
theorem inStream_birth_zero {c : HashClass} (hPc : ∀ q, P q → queryClass q = c) (D : C.Coalition)
    {σ α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (h : IsQueryBoundP oa (FirstCounts.Adds prims c) 0) :
    Birth prims runLimit P cost N 0 (inStream (σ := σ) prims D oa) :=
  inStream_birth prims D oa 0 (h.of_imp fun _ ht => adds_of_counted prims hPc ht)
    (h.of_imp fun _ ht => adds_of_program prims ht)

omit [Field E] [Algebra Bit E] in
theorem firstTreeRequest_birth {c : HashClass} (hc : c ≠ .signing)
    (hPc : ∀ q, P q → queryClass q = c)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C net.State → StreamState hs C → Prop) (b : Fin (2 ^ LAYER_HEIGHT))
    (hblock : BlockBound prims P cost block (.bottom b)) (vote : ℕ)
    (hvote : VoteBound prims P D net vote) :
    Birth prims runLimit P (fun tree => cost tree + vote) N 0
      (firstTreeRequestOf prims runLimit D net (blockRun prims D block out event) ready b) := by
  unfold firstTreeRequestOf
  refine birth_bind (n := 0) (l := 0) (firstTreeRuns_birth prims D net block out event ready _
      hblock vote hvote 1)
    fun _ => birth_get_bind fun s => ?_
  split
  · exact birth_bind (n := 0) (l := 0) (inStream_birth_zero prims hPc D _
      (FirstCounts.free_noAdds prims hc (FirstCounts.onlySign_F prims _ _)))
      (fun _ => birth_pure _) s
  · exact birth_pure _ s

/-- A signing request adds no cell of `P`.
The answer is `heldAnswer` on the free copy, from the state with the closed tree. -/
theorem firstSignRequest_birth {c : HashClass} (hPc : ∀ q, P q → queryClass q = c)
    (hsign : FirstCounts.SignQuiet prims c) {σ : Type} (D : C.Coalition) (i : C.Party)
    (leafIndex : LeafIndex) (request : Tsig.Request C) :
    Birth prims runLimit P cost N 0 (firstSignRequest (σ := σ) prims D i leafIndex request) := by
  unfold firstSignRequest firstLift
  refine birth_bind (n := 0) (l := 0) (birth_modify _ fun _ => rfl) fun _ =>
    birth_get_bind fun s => ?_
  have h := hsign D (s.real.operators i) s.real.log request
  refine birthFrom_mono (birthFrom_inStream_bind prims D s _ 0 0
    (h.of_imp fun _ ht => adds_of_counted prims hPc ht)
    (h.of_imp fun _ ht => adds_of_program prims ht) _ fun r => ?_) le_rfl
  obtain ⟨answer, log⟩ := r
  dsimp only
  refine birthFrom_set_bind s _ ?_ (fun _ => pure answer) ?_
  · rfl
  · exact birth_pure answer _

omit [Field E] [Algebra Bit E] in
theorem firstSigning_birth {c : HashClass} (hc : c ≠ .signing) (hPc : ∀ q, P q → queryClass q = c)
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → A.net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (forge : ℕ)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (FirstCounts.LiftedForgeIn prims c) forge)
    (hblock : ∀ tree, BlockBound prims P cost block tree) (vote : ℕ)
    (hvote : VoteBound prims P D A.net vote)
    (hsign : FirstCounts.SignQuiet prims c) :
    Birth prims runLimit P (fun tree => cost tree + vote) N forge
      (firstSigningOf prims runLimit D A (blockRun prims D block out event) ready) := by
  unfold firstSigningOf
  refine birth_get_bind fun s => ?_
  split
  · exact birthFrom_mono (birth_pure () s) (Nat.zero_le _)
  · refine birthFrom_mono (birth_bind (l := 0) (birth_simulateQ _
      (FirstCounts.LiftedForgeIn prims c) (fun q => ?_) _ forge (hforge _))
        (fun _ => birth_pure _) s) (by omega)
    rcases q with t | q | q
    · refine inStream_birth prims D _ _ ?_ ?_
      · rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
          OracleComp.lift (OracleSpec.query t) from rfl, adversary_query]
        change IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp
            (WorldSpec (RoSpec hs C)) _)
          (WorldRegionCounted prims P) (if InClass prims c t then 1 else 0)
        rw [isQueryBoundP_query_iff]
        intro ht
        simp only [inClass_of_counted prims hPc ht, ↓reduceIte, Nat.one_pos]
      · rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
          OracleComp.lift (OracleSpec.query t) from rfl, adversary_query, isQueryBoundP_query_iff]
        exact fun h => h.elim
    · simp only [FirstCounts.LiftedForgeIn, ↓reduceIte]
      rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
      · exact birth_pure _
      · exact firstTreeRequest_birth prims hc hPc D A.net block out event ready b
          (hblock _) vote hvote
      all_goals exact firstSignRequest_birth prims hPc hsign D i e _
    · simp only [FirstCounts.LiftedForgeIn, ↓reduceIte]
      rcases q with _ | state
      · change Birth prims runLimit P _ N 0 ((fun x : FirstState hs C A.net.State =>
          x.real.adversary) <$> (get : FirstM hs C A.net.State _))
        rw [map_eq_bind_pure_comp]
        exact birth_bind (n := 0) (l := 0) birth_get fun _ => birth_pure _
      · exact birth_modify _ fun _ => rfl

end Walk

/-! ## The birthday bound of the game -/

section Game

variable {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

omit [Field E] [Algebra Bit E] in
/-- The birthday bound of the domain `P` of class `c ≠ signing` at the end of `firstRunOf` for a
block run. When the seed generation, each run of `tree` and `forge` add at most `seed`, `cost tree`
and `forge` cells of `P` with no programming call, a collision in `P` at the end has probability
at most `birthdaySum 0 N`, with `N` the sum of these counts over the game. -/
theorem firstRun_birthday {c : HashClass} (hc : c ≠ .signing) (P : SetupQuery C → Prop)
    (hPc : ∀ q, P q → queryClass q = c) (cost : Tree → ℕ) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) {β : Type}
    (block : Tree → RealState C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → A.net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (seed vote forge : ℕ)
    (hseed : IsQueryBoundP (realExecution D A.net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) (WorldRegionCounted prims P) seed)
    (hseedProgram : IsQueryBoundP (realExecution D A.net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) WorldProgramQuery 0)
    (hvote : VoteBound prims P D A.net vote)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (FirstCounts.LiftedForgeIn prims c) forge)
    (hblock : ∀ tree, BlockBound prims P cost block tree)
    (hsign : FirstCounts.SignQuiet prims c) :
    Pr{let r ← firstRunOf prims runLimit D A (blockRun prims D block out event) ready}[
        DomainCollision prims P r.2.1] ≤
      birthdaySum 0 (seed + vote + FirstCounts.remaining runLimit (fun tree => cost tree + vote)
          (fun _ => 0) + forge) := by
  unfold firstRunOf
  have hno : ¬ DomainCollision prims P (∅ : hs.QueryCache) := by
    rintro ⟨_, _, _, _, _, h, _⟩
    simp [splitRegionCache] at h
  have hk : SplitCacheBound (splitRegionCache prims P (∅ : hs.QueryCache)) 0 :=
    ⟨∅, le_rfl, fun q hq => by simp [splitRegionCache] at hq⟩
  refine world_birthday prims D P _ seed hseed hseedProgram _ _
    (vote + FirstCounts.remaining runLimit (fun tree => cost tree + vote)
        (fun _ => 0) + forge) ?_ ∅ ∅ 0 hno hk (by omega)
  rintro ⟨state, keys⟩ cache hidden k hno' hk' hkN
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [run_bind_mk]
  obtain ⟨h1, h2⟩ := hvote state (fun i => (keys i).map fun k : Tsig.Keys C =>
      prims.hash.voteSeed k.publicParam) fun j hashed hq => by
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact FirstCounts.isVote_voteSeed prims _
  refine world_birthday prims D P _ vote h1 h2 _ _
    (FirstCounts.remaining runLimit (fun tree => cost tree + vote)
        (fun _ => 0) + forge) ?_ cache hidden k hno' hk'
    (by omega)
  rintro ⟨state', ok⟩ cache' hidden' k' hno'' hk'' hkN'
  rw [StateT.run_mk]
  have hB := birth_bind (N := seed + vote + FirstCounts.remaining runLimit
      (fun tree => cost tree + vote) (fun _ => 0) +
      forge) (firstTreeRuns_birth prims D A.net block out event ready .top
          (hblock .top) vote hvote runLimit)
    (fun _ => firstSigning_birth prims hc hPc D A block out event ready forge hforge hblock vote
        hvote hsign)
    ⟨seedState D state' keys ok, if (seedState D state' keys ok).flag then some (.seeds,
        (cache, hidden)) else none⟩
    Unit pure 0 (fun _ => safe_pure 0 ()) cache' hidden' k' hno'' hk'' (by
      change k' + FirstCounts.remaining runLimit (fun tree => cost tree + vote) (fun _ => 0) +
          (0 + forge + 0) ≤ _
      omega)
  rw [bind_pure] at hB
  simp only [StateT.run_bind] at hB
  simp only [StateT.run_pure, bind_pure_comp]
  rw [prEvent_map]
  exact hB

end Game

/-! ## The network makes no programming call -/

section Program

variable {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_adversary {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    NoCall WorldProgramQuery (worldRoles.adversary oa) := by
  rw [noCall_iff]
  exact Vote.adversary_isQueryBoundP WorldProgramQuery oa 0
    ((isQueryBoundP_congr_pred fun _ => not_not).1 ((isQueryBoundP_zero_iff _ _).2
      (allQueriesSatisfy_of_forall (fun _ h => h) oa)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_free {β : Type} (oa : OracleComp (LocalSpec hs C) β) : NoCall WorldProgramQuery
    (free oa) := by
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
theorem noProgram_stepRound {κ : Type} {G : OracleSpec κ} {α : Type} (D : C.Coalition)
    (A : NetAdversary (RoSpec hs C) C E) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E G α) :
    NoCall WorldProgramQuery (stepRound worldRoles D A state steps) := by
  unfold stepRound
  refine noCall_bind _ (noProgram_adversary _) fun p => ?_
  obtain ⟨state', sent⟩ := p
  refine noCall_bind _ (noCall_sequenceFin _ _ fun j => ?_) fun _ => noCall_pure _ _
  split
  · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact noProgram_free _
  · exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_executeRounds {κ : Type} {G : OracleSpec κ} {α : Type} (D : C.Coalition)
    (A : NetAdversary (RoSpec hs C) C E) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E G α),
      NoCall WorldProgramQuery (executeRounds worldRoles D A fuel state steps)
  | 0, state, steps => noCall_pure _ _
  | fuel + 1, state, steps => by
    unfold executeRounds
    split_ifs
    · exact noCall_pure _ _
    · refine noCall_bind _ (noProgram_stepRound D A state steps) fun p => ?_
      obtain ⟨state', steps', _⟩ := p
      exact noProgram_executeRounds D A fuel state' steps'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_executePhase {κ : Type} {G : OracleSpec κ} {α : Type} (D : C.Coalition)
    (A : NetAdversary (RoSpec hs C) C E) (fuel : ℕ)
    (state : A.State) (program : C.Party → PartyM (RoSpec hs C) C E G α) :
    NoCall WorldProgramQuery (executePhase worldRoles D A fuel state program) := by
  unfold executePhase startSteps
  refine noCall_bind _ (noCall_sequenceFin _ _ fun i => ?_) fun steps =>
    noProgram_executeRounds D A fuel state steps
  split_ifs
  · exact noCall_pure _ _
  · exact noProgram_free _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_voteRound (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (state : A.State) (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed)) :
    NoCall WorldProgramQuery (voteRound worldRoles D A state input) := by
  unfold voteRound
  refine noCall_bind _ (noCall_sequenceFin _ _ fun j => ?_) fun _ =>
    noCall_bind _ (noProgram_adversary _) fun p => ?_
  · split
    · split_ifs
      · exact noCall_pure _ _
      · exact noProgram_free _
    · exact noCall_pure _ _
  · obtain ⟨_, _⟩ := p
    exact noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgram_realExecution {I O : Type} (D : C.Coalition) (A : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (program : C.Party → I → PartyM (RoSpec hs C) C E RealSpec O) (x : C.Party → I) :
    NoCall WorldProgramQuery (realExecution D A fuel program x) := by
  unfold realExecution
  exact noCall_bind _ (noProgram_adversary _) fun state => noProgram_executePhase D A fuel state _

end Program

/-! ## The collision hop from the honest budgets -/

section Hop

variable (prims : Primitives hs C)
variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest call that adds a cell of `P`, namely a call on the free copy. -/
def HonestRegion (P : SetupQuery C → Prop) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr u => SplitRegionCounted prims P u
  | _ => False

omit [Fintype E] [DecidableEq E] in
/-- The honest calls of the seed generation on the network add at most `seed` cells of `P`, and
the honest calls of each run of `tree` at most `honestRun tree`. -/
def HonestBudget (P : SetupQuery C → Prop) (seed : ℕ) (honestRun : Tree → ℕ) : Prop :=
  (∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E),
    GameCount.Bound (HonestRegion prims P) (realExecution D net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) seed) ∧
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
      (s : RealState C net.State),
    GameCount.Bound (HonestRegion prims P) (executePhase worldRoles D net
        (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
        (honestRun tree)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A class budget gives the budget of a domain of the class. -/
theorem honestBudget_of_class {c : HashClass} {P : SetupQuery C → Prop}
    (hPc : ∀ q, P q → queryClass q = c)
    (seed : ℕ) (honestRun : Tree → ℕ) (hseed : FirstCounts.SeedHonest prims (E := E) c seed)
    (htree : FirstCounts.TreeHonest prims K circuits settings c honestRun) :
    HonestBudget prims K circuits settings P seed honestRun := by
  have himp : ∀ t : (WorldSpec (RoSpec hs C)).Domain, HonestRegion prims P t →
      HonestIn prims c t := fun t ht => by
    rcases t with _ | u
    · exact ht.elim
    · exact inClass_of_counted prims hPc ht
  refine ⟨fun D net => ?_, fun D net tree s => ?_⟩
  · have := hseed D net
    rw [GameCount.bound_iff] at this ⊢
    exact this.of_imp himp
  · have := htree D net tree s
    rw [GameCount.bound_iff] at this ⊢
    exact this.of_imp himp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A call that adds a cell of `P` is an own call of class `c` or an honest call that adds a
cell. -/
theorem counted_or {c : HashClass} {P : SetupQuery C → Prop} (hPc : ∀ q, P q → queryClass q = c)
    {t : (WorldSpec (RoSpec hs C)).Domain} (h : WorldRegionCounted prims P t) :
    FirstCounts.OwnAdds prims c t ∨ HonestRegion prims P t := by
  rcases t with (u | y) | u
  · exact Or.inl (inClass_of_counted prims hPc h)
  · exact h.elim
  · exact Or.inr h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The birthday sum grows with its last cell. -/
theorem birthdaySum_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : birthdaySum k N ≤ birthdaySum k M :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

omit [Fintype E] [DecidableEq E] in
/-- The block `block` keeps the honest budgets of the domain `P`.
For each honest budget of the plain runs and each bound `step` on the calls of class `c` of a
round of the network, each run of the block makes at most `treeFuel * step` calls of the network
and the honest calls of the budget that add a cell of `P`, and no programming call. -/
def KeepsBudget (c : HashClass) (P : SetupQuery C → Prop) (net : NetAdversary (RoSpec hs C) C E)
    {β : Type} (block : Tree → RealState C net.State → OracleComp (WorldSpec (RoSpec hs C)) β) :
    Prop :=
  ∀ seed honestRun, HonestBudget prims K circuits settings P seed honestRun → ∀ step,
    (∀ state sent, IsQueryBoundP (net.round state sent) (InClass prims c) step) → ∀ tree,
      BlockBound prims P (fun tree => treeFuel circuits settings * step + honestRun tree) block tree

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The block of `streamTreeRun` keeps the honest budgets of each domain of a class that is not
`signing`.
The monitor `wrongOutput` adds no cell of the domain and makes no programming call. -/
theorem treeBlock_keepsBudget {c : HashClass} (hc : c ≠ .signing) {P : SetupQuery C → Prop}
    (hPc : ∀ q, P q → queryClass q = c) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    KeepsBudget prims K circuits settings c P net
      (FirstCounts.treeBlock prims K circuits settings D net) := by
  intro seed honestRun hbudget step hround tree s
  unfold FirstCounts.treeBlock
  refine ⟨GameCount.bound_mono (GameCount.bound_bind (m := 0) ((GameCount.bound_iff _ _ _).2
    (FirstCounts.isQueryBoundP_add (fun _ => counted_or prims hPc) _ _ _
      (FirstCounts.ownAdds_executePhase prims c D net step hround _ _ _)
      ((GameCount.bound_iff _ _ _).1 (hbudget.2 D net tree s)))) fun r => ?_) (Nat.add_zero _).le,
    GameCount.bound_bind (n := 0) (m := 0) (FirstCounts.bound_of_noCall
      (noProgram_executePhase D net _ _ _)) fun r => ?_⟩
  · exact GameCount.bound_mono (GameCount.bound_bind (n := 0) (m := 0) (FirstCounts.bound_of_noCall
      (GameCount.wrongOutput_noCall prims D (WorldRegionCounted prims P)
        (fun _ ht hw => FirstCounts.monitorCall_not_adds prims hc ht
          (adds_of_counted prims hPc hw)) _ _ _))
      fun _ => GameCount.bound_pure _ _) le_rfl
  · refine GameCount.bound_bind (n := 0) (m := 0) (FirstCounts.bound_of_noCall
      (GameCount.wrongOutput_noCall prims D WorldProgramQuery (fun t ht hp => ?_) _ _ _)) fun _ =>
          GameCount.bound_pure _ _
    rcases t with (u | y) | u
    · exact ht.elim
    · exact ht.elim
    · exact hp.elim

omit [Fintype E] [DecidableEq E] in
/-- The collision hop of a domain `P` of class `c`, neither `signing` nor `vote`, for each block run
that keeps the honest budgets of `P`. At the world of the first bad record, two cells of `P`
collide with probability at most `(q + H)² / 2^257`, with `H` the honest cells of the seed
generation and of `runLimit` runs of each tree. -/
theorem firstCollisionOf_le {c : HashClass} (hc : c ≠ .signing) (hv : c ≠ .vote)
    (P : SetupQuery C → Prop)
    (hPc : ∀ q, P q → queryClass q = c) (seed : ℕ) (honestRun : Tree → ℕ)
    (hbudget : HonestBudget prims K circuits settings P seed honestRun)
    (hsign : FirstCounts.SignQuiet prims c)
    (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop)
    (hA : DkgTsigHashBounded circuits settings runLimit A q)
    {β : Type} (block : Tree → RealState C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
    (out : β → A.net.State × (C.Party → Option TreeOutput))
    (event : StreamState hs C → β → StreamState hs C → Bool)
    (hblock : KeepsBudget prims K circuits settings c P A.liftStreams.net block) :
    (Pr{let r ← firstRunOf prims runLimit D A.liftStreams (blockRun prims D block out event) ready}[
        ∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims P world.1]).toReal ≤
      (((q + (seed + runLimit * (honestRun .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), honestRun
          (.bottom b)))) ^ 2 : ℕ) : ℝ) /
        2 ^ 257 := by
  obtain ⟨start, step, forge, hsum, hst, hround, hf⟩ := dkgTsigHashBounded_classBounded prims
      circuits settings runLimit hA c
  have hs' := FirstCounts.isQueryBoundP_liftStreams_inClass prims c _ _ hst
  have hround' := fun state sent =>
    FirstCounts.isQueryBoundP_liftStreams_inClass prims c _ _ (hround state sent)
  let cost : Tree → ℕ := fun tree => treeFuel circuits settings * step + honestRun tree
  have hseedW : IsQueryBoundP (realExecution D A.liftStreams.net setupRounds
      (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
        (Tsig.Keys C))) fun _ => ()) (WorldRegionCounted prims P)
      (start + setupRounds * step + seed) :=
    FirstCounts.isQueryBoundP_add (fun _ => counted_or prims hPc) _ _ _
      (FirstCounts.ownAdds_realExecution prims c D A.liftStreams.net start step hs' hround' _ _ _)
      ((GameCount.bound_iff _ _ _).1 (hbudget.1 D A.liftStreams.net))
  have hseedP := (noCall_iff _ _).1 (noProgram_realExecution (E := E) D A.liftStreams.net
    setupRounds (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
      (Tsig.Keys C))) fun _ => ())
  have hvote : VoteBound prims P D A.liftStreams.net step := fun state input hinput =>
    ⟨Vote.voteRound_isQueryBoundP D A.liftStreams.net state input _ step
      (fun st sent => (hround' st sent).of_imp fun _ ht => inClass_of_counted prims hPc ht)
      fun j hashed hq => by
        obtain ⟨q', hq', rfl⟩ := hinput j hashed hq
        exact FirstCounts.isQueryBoundP_free_setup prims q' _ 0 fun h =>
          (hv (((cellInClass_setupCell prims c q').1
            (inClass_of_counted prims hPc h)).symm.trans hq')).elim,
      (noCall_iff _ _).1 (noProgram_voteRound D A.liftStreams.net state input)⟩
  have hbirth := firstRun_birthday prims runLimit hc P hPc cost D A.liftStreams block out event
    ready (start + setupRounds * step + seed) step forge hseedW hseedP hvote
      (fun out => FirstCounts.isQueryBoundP_forge_liftStreams prims c A out forge (hf out))
      (hblock seed honestRun hbudget step hround') hsign
  have e : FirstCounts.remaining runLimit (fun tree => cost tree + step) (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings * step + runLimit *
          (1 + 2 ^ LAYER_HEIGHT) * step +
        runLimit * (honestRun .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), honestRun (.bottom b)) := by
    simp only [cost, FirstCounts.remaining, Nat.sub_zero, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have e' : gameRounds circuits settings runLimit * step =
      setupRounds * step + step + runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings *
          step +
        runLimit * (1 + 2 ^ LAYER_HEIGHT) * step := by
    unfold gameRounds
    ring
  set M := q + (seed + runLimit * (honestRun .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), honestRun
      (.bottom b)))
  have hNM : start + setupRounds * step + seed + step +
      FirstCounts.remaining runLimit (fun tree => cost tree + step) (fun _ => 0) + forge ≤ M := by
    have hq : start + gameRounds circuits settings runLimit * step + forge ≤ q := hsum
    rw [e]
    omega
  have hfin : birthdaySum 0 M ≠ ⊤ := by
    unfold birthdaySum
    exact ENNReal.sum_ne_top.2 fun _ _ => by finiteness
  refine (prReal_mono _ _ (fun r => DomainCollision prims P r.2.1)
    fun r hr ⟨stage, world, hfirst, hcoll⟩ =>
      SetupAgree.domainCollision_mono prims (RecordedCache.recordedBelowOf prims runLimit D
        A.liftStreams _ (RecordedCache.blockRun_grows prims D block out event) ready r hr stage
          world hfirst).1 hcoll).trans ?_
  exact (ENNReal.toReal_mono hfin (hbirth.trans (birthdaySum_mono 0 hNM))).trans
      (birthdaySum_zero_le M)

end Hop

end Collision

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
