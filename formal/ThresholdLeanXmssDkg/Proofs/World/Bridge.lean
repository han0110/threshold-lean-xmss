module

public import ThresholdLeanXmssDkg.Proofs.World.Through
public import ThresholdLeanXmssDkg.Proofs.Completeness
public import ThresholdLeanXmssDkg.Proofs.Correctness

/-!
# Proofs: the games of the claims are the games in the world

A run in the world without its count is the lazy run from the table of the fixed inputs.
So each game of the claims has the law of its game in the world, and the budgets of the claims
are the budgets of the world.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The two copies -/

section Copies

variable {n : Type → Type} [Monad n] [LawfulMonad n]

@[simp] theorem free_pure {α : Type} (a : α) : free (hs := hs) (pure a) = pure a :=
  simulateQ_pure _ _

@[simp] theorem free_bind {α β : Type} (oa : OracleComp (unifSpec + hs) α)
    (f : α → OracleComp (unifSpec + hs) β) : free (oa >>= f) = free oa >>= fun a => free (f a) :=
  simulateQ_bind _ _ _

theorem simulateQ_free (I : QueryImpl (SimulatorSpec hs) n) (J : QueryImpl (unifSpec + hs) n)
    {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (I + J) (free oa) = simulateQ J oa := by
  rw [free, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  exact (simulateQ_query _ _).trans (id_map _)

theorem simulateQ_counted (I : QueryImpl (SimulatorSpec hs) n) (J : QueryImpl (unifSpec + hs) n)
    {α : Type} (oa : OracleComp (SimulatorSpec hs) α) :
    simulateQ (I + J) (counted oa) = simulateQ I oa := by
  rw [counted, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  exact (simulateQ_query _ _).trans (id_map _)

theorem simulateQ_ofLocal (J : QueryImpl (unifSpec + hs) n) (P : QueryImpl (ProgramSpec hs) n)
    {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (J + P) (ofLocal oa) = simulateQ J oa := by
  rw [ofLocal, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  exact (simulateQ_query _ _).trans (id_map _)

/-- Both roles of the world through an implementation of the world.
The adversary gets the local oracles of the counted copy, and the honest operators get the free
copy. -/
theorem through_worldRoles_apply (W : QueryImpl (WorldSpec hs) n) :
    (worldRoles (hs := hs)).through W =
      ⟨fun oa => simulateQ (fun t => W (.inl (.inl t))) oa,
        fun oa => simulateQ (fun t => W (.inr t)) oa⟩ := by
  have hH : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
      simulateQ W (free oa) = simulateQ (fun t => W (.inr t)) oa := fun oa => by
    rw [free, ← QueryImpl.simulateQ_compose]
    congr 1
    funext t
    exact (simulateQ_query _ _).trans (id_map _)
  have hA : ∀ {β : Type} (oa : OracleComp (unifSpec + hs) β),
      simulateQ W (counted (ofLocal oa)) = simulateQ (fun t => W (.inl (.inl t))) oa :=
    fun oa => by
      have hC : ∀ {γ : Type} (x : OracleComp (SimulatorSpec hs) γ),
          simulateQ W (counted x) = simulateQ (fun t => W (.inl t)) x := fun x => by
        rw [counted, ← QueryImpl.simulateQ_compose]
        congr 1
        funext t
        exact (simulateQ_query _ _).trans (id_map _)
      rw [hC, ofLocal, ← QueryImpl.simulateQ_compose]
      congr 1
      funext t
      exact (simulateQ_query _ _).trans (id_map _)
  simp only [Roles.through, worldRoles, hA, hH]

/-- Both roles of the world through an implementation of the world that answers the local oracles
of both copies by `J`. -/
theorem through_worldRoles (J : QueryImpl (unifSpec + hs) n) (P : QueryImpl (ProgramSpec hs) n) :
    (worldRoles (hs := hs)).through ((J + P) + J) = publicRoles.through J := by
  rw [through_worldRoles_apply]
  rfl

end Copies

/-! ## The world without its count -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)

theorem fst_map_run_withAddCost {κ : Type} {spec : OracleSpec κ} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (costFn : spec.Domain → ℕ)
    (oa : OracleComp spec α) (s : σ) :
    (fun r => r.1) <$> (simulateQ (impl.withAddCost costFn) oa).run.run' s =
      (simulateQ impl oa).run' s := by
  rw [QueryImpl.withAddCost,
    ← QueryImpl.fst_map_run_withCost impl (fun t => Multiplicative.ofAdd (costFn t)) oa]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- The cost of a call of the adversary on the counted copy.
A call of `H` on an input of the table costs nothing. -/
def hashCharge : (unifSpec + hs).Domain → ℕ
  | .inl _ => 0
  | .inr t => if (fixed t).isSome then 0 else 1

/-- Both roles on one copy of the oracles with the count.
A step of the adversary pays `hashCharge`, and a step of an honest operator pays nothing. -/
def chargedRoles : Roles hs (AddWriterT ℕ (StateT hs.QueryCache ProbComp)) :=
  ⟨fun oa => simulateQ ((localAnswer fixed).withAddCost (hashCharge fixed)) oa,
    fun oa => simulateQ ((localAnswer fixed).withAddCost fun _ => 0) oa⟩

/-- The roles of the world through the world are the roles on one copy with the count. -/
theorem through_worldRoles_world :
    (worldRoles (hs := hs)).through (world fixed) = chargedRoles fixed := by
  rw [through_worldRoles_apply, chargedRoles]
  congr 1
  · funext β oa
    congr 1
    funext t
    rcases t with _ | _ <;>
      · rw [world, QueryImpl.withAddCost_apply, QueryImpl.withAddCost_apply]
        rfl
  · funext β oa
    congr 1
    funext t
    rw [world, QueryImpl.withAddCost_apply, QueryImpl.withAddCost_apply]
    rfl

/-- The cache of a lazy run from the table `fixed`, from the cache `s` of the world. -/
def withTable (s : hs.QueryCache) : hs.QueryCache := QueryCache.ofFn fun t =>
  match fixed t with
  | some u => some u
  | none => s t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem withTable_apply (s : hs.QueryCache) (t : ι) :
    withTable fixed s t = match fixed t with
      | some u => some u
      | none => s t := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem withTable_empty : withTable fixed ∅ = fixed := by
  ext t : 1
  rw [withTable_apply]
  cases fixed t <;> rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem withTable_cacheQuery (s : hs.QueryCache) (t : ι) (u : hs.Range t) (h : fixed t = none) :
    withTable fixed (s.cacheQuery t u) = (withTable fixed s).cacheQuery t u := by
  ext t' : 1
  by_cases ht : t' = t
  · subst ht
    simp [withTable_apply, h]
  · simp only [withTable_apply, QueryCache.cacheQuery_of_ne _ _ ht]

/-- One answer of the lazy random oracle from the table is one answer of the world. -/
theorem run_romImpl_withTable (t : (unifSpec + hs).Domain) (s : hs.QueryCache) :
    (hs.romImpl t).run (withTable fixed s) =
      (fun z => (z.1, withTable fixed z.2)) <$> (localAnswer fixed t).run s := by
  rcases t with k | t
  · change (unifFwdImpl hs k).run (withTable fixed s) =
      (fun z => (z.1, withTable fixed z.2)) <$> (unifFwdImpl hs k).run s
    simp only [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp,
      Functor.map_map]
  · change (hs.randomOracle t).run (withTable fixed s) =
      (fun z => (z.1, withTable fixed z.2)) <$> (hashAnswer fixed t).run s
    rw [randomOracle.run_eq]
    cases hfix : fixed t with
    | some u =>
        have hw : withTable fixed s t = some u := by simp [withTable_apply, hfix]
        simp [hashAnswer, hfix, hw]
    | none =>
        have hw : withTable fixed s t = s t := by simp [withTable_apply, hfix]
        simp only [hashAnswer, hfix, hw, randomOracle.run_eq]
        cases s t with
        | some u => simp
        | none => simp [withTable_cacheQuery fixed s t _ hfix]

/-- A lazy run from the table is a run of the local oracles of the world. -/
theorem run_simulateQ_romImpl_withTable {α : Type} (oa : OracleComp (unifSpec + hs) α)
    (s : hs.QueryCache) :
    (simulateQ hs.romImpl oa).run (withTable fixed s) =
      (fun z => (z.1, withTable fixed z.2)) <$> (simulateQ (localAnswer fixed) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, run_romImpl_withTable, bind_map_left,
        map_bind]
      exact bind_congr fun z => ih z.1 z.2

/-- A run in the lazy model from a table is a lazy run from that table. -/
theorem runIn_lazyFrom {α : Type} (cache : hs.QueryCache) (oa : OracleComp (unifSpec + hs) α) :
    runIn (lazyFrom cache) oa = (simulateQ hs.romImpl oa).run' cache :=
  pure_bind _ _

/-- A run of the local oracles of the world from the empty cache is the run in the lazy model
from the table. -/
theorem run'_simulateQ_localAnswer {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    (simulateQ (localAnswer fixed) oa).run' ∅ = runIn (lazyFrom fixed) oa := by
  have h := run_simulateQ_romImpl_withTable fixed oa ∅
  rw [withTable_empty] at h
  rw [runIn_lazyFrom, StateT.run'_eq, StateT.run'_eq, h, Functor.map_map]

end World

/-! ## The games -/

section Games

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)
  (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)

theorem runIn_lazyFrom_map {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + hs) α) :
    runIn (lazyFrom fixed) (f <$> oa) = f <$> runIn (lazyFrom fixed) oa := by
  rw [runIn_lazyFrom, runIn_lazyFrom, simulateQ_map, StateT.run'_eq, StateT.run'_eq,
    StateT.run_map]
  simp only [Functor.map_map]

variable [Field E] [Algebra Bit E] (K : Constants C E)

end Games

/-! ## The budgets -/

section Budgets

/-- A cost of one for each query of a class is the count of the queries of the class. -/
theorem queryCostAtMost_ite_iff {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type}
    (oa : OracleComp spec α) (p : κ → Prop) [DecidablePred p] (Q : ℕ) :
    QueryCostAtMost oa (fun t => if p t then 1 else 0) Q ↔ IsQueryBoundP oa p Q := by
  have h1 : (fun (t : κ) (b : ℕ) => (if p t then 1 else 0) ≤ b) =
      fun t qb => ¬ p t ∨ 0 < qb := by
    funext t b
    by_cases h : p t <;> simp [h, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have h2 : (fun (t : κ) (b : ℕ) => b - (if p t then 1 else 0)) =
      fun t qb => if p t then qb - 1 else qb := by
    funext t b
    by_cases h : p t <;> simp [h]
  rw [QueryCostAtMost, IsQueryBoundP, h1, h2]

theorem ownCost_eq : (ownCost (hs := hs)) = fun t => if IsNetHash hs t then 1 else 0 := by
  funext t
  rcases t with _ | _ <;> simp [ownCost, IsNetHash]

theorem forgeHashCost_eq {σ : Type} :
    (forgeHashCost (hs := hs) (C := C) (σ := σ)) =
      fun t => if IsForgeHash hs C σ t then 1 else 0 := by
  funext t
  rcases t with (_ | _) | (_ | _) <;> simp [forgeHashCost, IsForgeHash]

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The hash budget of the world is the hash budget of the claims. -/
theorem dkgTsigHashBounded_iff_hashBounded (A : Adversary hs C E) (q : ℕ) :
    DkgTsigHashBounded circuits settings runLimit A q ↔
      HashBounded circuits settings runLimit A q := by
  simp only [DkgTsigHashBounded, HashBounded, ownCost_eq, forgeHashCost_eq,
    queryCostAtMost_ite_iff]

/-- An adversary of joint budget `q` has hash budget `q`. -/
theorem JointBounded.hashBounded {A : Adversary hs C E} {q : ℕ}
    (h : JointBounded circuits settings runLimit A q) :
    HashBounded circuits settings runLimit A q := by
  obtain ⟨start, step, forge, hq, hstart, hstep, hforge⟩ := h
  refine ⟨start, step, forge, hq, hstart, hstep, fun out => (hforge out).of_imp fun t ht => ?_⟩
  rcases t with (_ | _) | (_ | _)
  all_goals first | exact ht.elim | trivial

end Budgets

end ThresholdLeanXmss.Dkg
