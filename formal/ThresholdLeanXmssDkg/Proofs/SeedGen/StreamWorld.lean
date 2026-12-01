module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Coupling
public import ThresholdLeanXmssDkg.Proofs.Mpc.Executor
public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import EthLib.Cryptography.Proofs.EvalDistEq
public import ThresholdLeanXmssDkg.Proofs.SigningSide

/-!
# The worlds of the hidden streams

`streamWorld` answers each free stream under a hidden key with a random function, and `keyWorld`
and `lazyKeyWorld` give each hidden key name its own AES key.
`keyWorld_coupling` bounds the change from the real hidden keys to these AES keys by the
stream-key bad event `probBad_streamKey`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Reduction
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The reduction to `hiddenStreams` on a game of the world.
Each honest stream under a key that `D` lacks comes from the PRF oracle (CDI05). -/
def hiddenPrgReduction (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    PRFScheme.PRFAdversary (StreamInput C) Bit :=
  let lift := fun {α : Type} (oa : StateT hs.QueryCache ProbComp α) =>
    (StateT.mk fun s => liftComp (oa.run s) (StreamSpec C) :
      StateT hs.QueryCache (OracleComp (StreamSpec C)) α)
  let real : QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
    fun t => lift (prims.localAnswer t)
  let honest : QueryImpl (LocalSpec hs C) (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
    fun t => match t with
    | .inr (.inr x) => if Hidden D x.1.1 then
        StateT.lift (query (spec := StreamSpec C) (.inr x))
      else real (.inr (.inr x))
    | t => real t
  let programming : QueryImpl (ProgramSpec (RoSpec hs C))
      (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
    fun x => lift (prims.programAnswer x)
  (simulateQ ((real + programming) + honest) game).run' ∅

/-- The probability that `hiddenPrgReduction` outputs `1` against the real streams. -/
def reductionReal (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let z ← (hiddenStreams (C := C) prims.aes).prfRealExperiment
            (hiddenPrgReduction prims D game)}[z = true]).toReal

/-- The probability that `hiddenPrgReduction` outputs `1` against a random function. -/
def reductionIdeal (D : C.Coalition) (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let z ← PRFScheme.prfIdealExperiment (hiddenPrgReduction prims D game)}[z = true]).toReal

end Reduction

section Fuse
variable {ι κ : Type} {spec : OracleSpec ι} {spec₂ : OracleSpec κ} {σ τ : Type}

theorem run_simulateQ_fuse (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) {α : Type} (oa : OracleComp spec α) (s : σ)
        (t : τ) :
    (simulateQ outer ((simulateQ inner oa).run s)).run t =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (fuse inner outer) oa).run (s, t) := by
  induction oa using OracleComp.inductionOn generalizing s t with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, map_bind]
    simp only [fuse, StateT.run_mk, bind_map_left]
    refine bind_congr fun r => ?_
    exact ih r.1.1 r.1.2 r.2

/-- One handler into a state over the oracles of a stateless outer handler. -/
def fuseStateless (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ ProbComp) :
    QueryImpl spec (StateT σ ProbComp) := fun q => StateT.mk fun s => simulateQ outer
        ((inner q).run s)

theorem simulateQ_run_fuseStateless (inner : QueryImpl spec (StateT σ (OracleComp spec₂)))
    (outer : QueryImpl spec₂ ProbComp) {α : Type} (oa : OracleComp spec α) (s : σ) :
    simulateQ outer ((simulateQ inner oa).run s) = (simulateQ
        (fuseStateless inner outer) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind]
    simp only [fuseStateless, StateT.run_mk]
    exact bind_congr fun r => ih r.1 r.2

end Fuse

attribute [local instance] Classical.propDecidable

section StreamWorld
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The cache of a random function on the streams under the hidden keys. -/
abbrev HiddenCache (C : Committee) := (((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).QueryCache

/-- A handler of the hash cache on the first component. -/
def onHash {α : Type} (m : StateT hs.QueryCache ProbComp α) : StateT
    (hs.QueryCache × HiddenCache C) ProbComp α :=
  StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> m.run st.1

/-- The world where each free stream under a hidden key is a random function. -/
def streamWorld (D : C.Coalition) : QueryImpl (WorldSpec (RoSpec hs C)) (StateT
    (hs.QueryCache × HiddenCache C) ProbComp) :=
  fun t => match t with
  | .inl t => onHash ((prims.localAnswer + prims.programAnswer) t)
  | .inr (.inr (.inr x)) => if Hidden D x.1.1 then StateT.mk fun st =>
        (fun r => (r.1, (st.1, r.2))) <$>
          ((((KeyName C × Seed) × ℕ × ℕ × ℕ) →ₒ Bit).randomOracle x).run st.2
      else onHash (prims.localAnswer (.inr (.inr x)))
  | .inr t => onHash (prims.localAnswer t)

theorem prfIdealExp_prgReduction (D : C.Coalition) (game : OracleComp (WorldSpec
    (RoSpec hs C)) Bool) :
    PRFScheme.prfIdealExperiment (hiddenPrgReduction prims D game) = (simulateQ
        (streamWorld prims D) game).run' (∅, ∅) := by
  unfold PRFScheme.prfIdealExperiment hiddenPrgReduction
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, run_simulateQ_fuse, Functor.map_map]
  have hl : ∀ {β : Type} (ob : ProbComp β), simulateQ PRFScheme.prfIdealQueryImpl
      (liftM ob : OracleComp (StreamSpec C) β) = liftM ob := fun ob =>
    PRFScheme.simulateQ_prfIdealQueryImpl_liftComp ob
  rw [show fuse _ PRFScheme.prfIdealQueryImpl = streamWorld prims D from ?_]
  funext t
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals simp only [fuse, streamWorld, onHash]
  all_goals try split_ifs
  all_goals congr 1
  all_goals funext st
  case pos h =>
    simp only [QueryImpl.add_apply_inr, ite_eq_left h]
    simp [StateT.run_bind]
  case neg h =>
    simp only [QueryImpl.add_apply_inr]
    rw [ite_eq_right h]
    simp [hl, Functor.map_map]
  all_goals simp [hl, Functor.map_map]

/-- The world where each free stream under a hidden key uses its own AES key. -/
def keyWorld (D : C.Coalition) (keys : KeyName C × Seed → BitVec 128) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT hs.QueryCache ProbComp) :=
  fun t => match t with
  | .inl t => (prims.localAnswer + prims.programAnswer) t
  | .inr (.inr (.inr x)) => if Hidden D x.1.1 then pure (prims.aes.eval (keys x.1) x.2)
      else prims.localAnswer (.inr (.inr x))
  | .inr t => prims.localAnswer t

theorem prfRealExp_prgReduction (D : C.Coalition) (game : OracleComp (WorldSpec
    (RoSpec hs C)) Bool) :
    (hiddenStreams (C := C) prims.aes).prfRealExperiment (hiddenPrgReduction prims D game) =
      (hiddenStreams (C := C) prims.aes).keygen >>= fun keys => (simulateQ
          (keyWorld prims D keys) game).run' ∅ := by
  unfold PRFScheme.prfRealExperiment hiddenPrgReduction
  refine bind_congr fun keys => ?_
  simp only [StateT.run'_eq, simulateQ_map, simulateQ_run_fuseStateless]
  have hl : ∀ {β : Type} (ob : ProbComp β), simulateQ ((hiddenStreams
      (C := C) prims.aes).prfRealQueryImpl keys)
      (liftM ob : OracleComp (StreamSpec C) β) = ob := fun ob =>
    PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ _ ob
  rw [show fuseStateless _ (PRFScheme.prfRealQueryImpl _ keys) = keyWorld prims D keys from ?_]
  funext t
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals simp only [fuseStateless, keyWorld]
  all_goals try split_ifs
  case pos h =>
    simp only [QueryImpl.add_apply_inr]
    rw [ite_eq_left h]
    refine StateT.ext fun s => ?_
    simp [StateT.run_lift, hiddenStreams]
  case neg h =>
    simp only [QueryImpl.add_apply_inr]
    rw [ite_eq_right h]
    refine StateT.ext fun s => ?_
    simp [hl]
  all_goals refine StateT.ext fun s => ?_
  all_goals simp [hl]

/-- The cache of a lazy table of AES keys for the hidden key names. -/
abbrev KeyCache (C : Committee) := ((KeyName C × Seed) →ₒ BitVec 128).QueryCache

/-- `keyWorld` with the table of AES keys sampled lazily. -/
def lazyKeyWorld (D : C.Coalition) : QueryImpl (WorldSpec (RoSpec hs C)) (StateT
    (hs.QueryCache × KeyCache C) ProbComp) :=
  fun t => match t with
  | .inl t => StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$>
      ((prims.localAnswer + prims.programAnswer) t).run st.1
  | .inr (.inr (.inr x)) => if Hidden D x.1.1 then StateT.mk fun st =>
        (fun r => (prims.aes.eval r.1 x.2, (st.1, r.2))) <$>
          ((((KeyName C × Seed) →ₒ BitVec 128).randomOracle x.1).run st.2)
      else StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> (prims.localAnswer (.inr
          (.inr x))).run st.1
  | .inr t => StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> (prims.localAnswer t).run st.1

/-- The eager table of AES keys is the lazy one. -/
def KeyTableLazy (D : C.Coalition) : Prop :=
  ∀ game : OracleComp (WorldSpec (RoSpec hs C)) Bool,
    Pr{let z ← ($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun keys =>
        (simulateQ (keyWorld prims D keys) game).run' ∅}[z = true] =
      Pr{let z ← (simulateQ (lazyKeyWorld prims D) game).run' (∅, ∅)}[z = true]

end StreamWorld

end ThresholdLeanXmssSecurity

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

open OracleComp.DeferredSampling

section KeyTable
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A query that both worlds answer with the same step on the hash cache. -/
theorem evalDist_lazyKeyWorld_common (D : C.Coalition) {α : Type} (t : (WorldSpec
    (RoSpec hs C)).Domain)
    (k : (WorldSpec (RoSpec hs C)).Range t → OracleComp (WorldSpec (RoSpec hs C)) α)
        (m : StateT hs.QueryCache ProbComp ((WorldSpec (RoSpec hs C)).Range t))
    (hl : lazyKeyWorld prims D t = StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> m.run st.1)
    (hk : ∀ g, keyWorld prims D g t = m)
    (ih : ∀ u (s : hs.QueryCache) (c : KeyCache C),
      (simulateQ (lazyKeyWorld prims D) (k u)).run' (s, c) =ᵈ
        (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g =>
          (simulateQ (keyWorld prims D (tableExtending c g)) (k u)).run' s))
    (s : hs.QueryCache) (c : KeyCache C) :
    (simulateQ (lazyKeyWorld prims D) ((liftM ((WorldSpec (RoSpec hs C)).query t) : OracleComp
        (WorldSpec (RoSpec hs C)) _) >>= k)).run' (s, c) =ᵈ
      (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g =>
        (simulateQ (keyWorld prims D (tableExtending c g)) ((liftM ((WorldSpec
            (RoSpec hs C)).query t) : OracleComp (WorldSpec (RoSpec hs C)) _) >>= k)).run' s) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map,
    StateT.run'_eq, StateT.run_bind, hl, hk, StateT.run_mk, bind_map_left, map_bind]
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
  refine EvalDistEq.bind_right _ fun r => ?_
  have := ih r.1 r.2 c
  simp only [StateT.run'_eq] at this
  exact this

theorem evalDist_lazyKeyWorld (D : C.Coalition) {α : Type} (game : OracleComp (WorldSpec
    (RoSpec hs C)) α) :
    ∀ (s : hs.QueryCache) (c : KeyCache C),
    (simulateQ (lazyKeyWorld prims D) game).run' (s, c) =ᵈ
      (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g =>
        (simulateQ (keyWorld prims D (tableExtending c g)) game).run' s) := by
  induction game using OracleComp.inductionOn with
  | pure a =>
    intro s c
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro s c
    rcases t with ((u | q | x) | p) | (u | q | x)
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · exact evalDist_lazyKeyWorld_common prims D _ k _ rfl (fun _ => rfl) ih s c
    · by_cases h : Hidden D x.1.1
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map,
          StateT.run'_eq, StateT.run_bind]
        simp only [lazyKeyWorld, keyWorld, ite_eq_left h, StateT.run_mk, bind_map_left,
            StateT.run_pure, pure_bind]
        rcases hc : c x.1 with _ | u
        · rw [QueryImpl.withCaching_run_none _ hc]
          set y := x.1 with hy
          let Ψ : (KeyName C × Seed → BitVec 128) → ProbComp α := fun g =>
            (fun x => x.1) <$> (simulateQ (keyWorld prims D (tableExtending c g))
              (k (prims.aes.eval (tableExtending c g y) x.2))).run s
          have step : ∀ u, ((fun x => x.1) <$> (simulateQ (lazyKeyWorld prims D)
              (k (prims.aes.eval u x.2))).run (s, QueryCache.cacheQuery c y u)) =ᵈ
              (($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun g => Ψ (Function.update g y u)) := by
            intro u
            have := ih (prims.aes.eval u x.2) s (QueryCache.cacheQuery c y u)
            simp only [StateT.run'_eq] at this
            refine this.trans ?_
            refine EvalDistEq.bind_right _ fun g => ?_
            simp only [Ψ]
            rw [tableExtending_cacheQuery, tableExtending_update_of_none c g hc]
            have e : tableExtending c (Function.update g y u) y = u := by simp [tableExtending, hc]
            rw [e]
          rw [bind_map_left, map_bind]
          exact (EvalDistEq.bind_right _ step).trans (evalDistEq_uniformSample_bind_update y Ψ)
        · rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
          have := ih (prims.aes.eval u x.2) s c
          simp only [StateT.run'_eq] at this
          refine this.trans ?_
          have e : ∀ g : KeyName C × Seed → BitVec 128, tableExtending c g
              x.1 = u := fun g => by
            simp [tableExtending, hc]
          simp only [e, EvalDistEq.refl]
      · exact evalDist_lazyKeyWorld_common prims D _ k (prims.localAnswer (.inr (.inr x)))
          (by simp only [lazyKeyWorld, ite_eq_right h]; rfl)
          (fun _ => by simp only [keyWorld, ite_eq_right h]) ih s c

theorem keyTableLazy (D : C.Coalition) : KeyTableLazy prims D := by
  intro game
  have h := evalDist_lazyKeyWorld prims D game ∅ ∅
  simp only [tableExtending_empty] at h
  exact (h.prEvent_eq (· = true)).symm

end KeyTable

end ThresholdLeanXmssSecurity

section FreshStreams
set_option backward.isDefEq.respectTransparency false
namespace ThresholdLeanXmssSecurity
open OracleComp.DeferredSampling
attribute [local instance] Classical.propDecidable

/-- Cache a finite table at the queried addresses, in query order. -/
def cacheFin {D R : Type} [DecidableEq D] : ∀ {n : ℕ},
    (Fin n → D) → (Fin n → R) → (D →ₒ R).QueryCache → (D →ₒ R).QueryCache
  | 0, _, _, c => c
  | _ + 1, addr, vals, c => cacheFin (fun i => addr i.succ) (fun i => vals i.succ)
      (c.cacheQuery (addr 0) (vals 0))

/-- Distinct fresh queries can be sampled first, with their exact final cache retained. -/
theorem randomOracle_sequenceFin_fresh {D R : Type} [DecidableEq D] [SampleableType R] :
    ∀ {n : ℕ} (addr : Fin n → D) (_ha : Function.Injective addr) (c : (D →ₒ R).QueryCache)
      (_hc : ∀ i, c (addr i) = none),
      (OverPermutation.sequenceFin fun i => (D →ₒ R).randomOracle (addr i)).run c =
        (fun vals => (vals, cacheFin addr vals c)) <$>
          OverPermutation.sequenceFin (fun _ : Fin n => ($ᵗ R))
  | 0, addr, ha, c, hc => by simp [OverPermutation.sequenceFin, cacheFin]
  | n + 1, addr, ha, c, hc => by
    simp only [OverPermutation.sequenceFin, StateT.run_bind]
    rw [QueryImpl.withCaching_run_none _ (hc 0), bind_map_left]
    simp only [map_bind]
    refine bind_congr fun a => ?_
    rw [randomOracle_sequenceFin_fresh (fun i : Fin n => addr i.succ)
      (ha.comp (Fin.succ_injective n)) _ (fun i => ?_)]
    · simp only [bind_map_left, StateT.run_pure, map_pure, cacheFin]
      rfl
    · rw [QueryCache.cacheQuery_of_ne]
      · exact hc i.succ
      · exact fun h => Fin.succ_ne_zero i (ha h)

end ThresholdLeanXmssSecurity

namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable

/-- Independent uniform samples at finite coordinates are a uniform function table. -/
theorem evalDist_sequenceFin_uniform {R : Type} [SampleableType R] (n : ℕ) :
    OverPermutation.sequenceFin (fun _ : Fin n => ($ᵗ R)) =ᵈ $ᵗ (Fin n → R) := by
  classical
  let : MeasurableSpace (Fin n → R) := ⊤
  let oa : OracleComp (Fin n →ₒ R) (Fin n → R) :=
    OverPermutation.sequenceFin fun i => (OracleComp.lift (OracleSpec.query (spec := Fin n →ₒ R) i))
  have he : ∀ g : Fin n → R, evalWithAnswerFn (QueryImpl.ofFn g) oa = g := by
    intro g
    simp only [evalWithAnswerFn, oa, simulateQ_sequenceFin, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, id_map, QueryImpl.ofFn_apply]
    exact congrArg Id.run (sequenceFin_pure g)
  have h := evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable oa
  simp only [he, bind_pure] at h
  rw [show (simulateQ randomOracle oa).run' ∅ =
      OverPermutation.sequenceFin (fun _ : Fin n => ($ᵗ R)) from ?_] at h
  · exact evalDistEq_iff_evalDist_eq.mpr h
  · simp only [oa, simulateQ_sequenceFin, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, id_map, StateT.run'_eq]
    change Prod.fst <$> (OverPermutation.sequenceFin fun i : Fin n =>
        (Fin n →ₒ R).randomOracle i).run ∅ = _
    erw [randomOracle_sequenceFin_fresh (R := R) (fun i : Fin n => i) Function.injective_id ∅
        (fun _ => rfl)]
    simp only [Functor.map_map]
    exact id_map _

end ThresholdLeanXmssSecurity

namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable

/-- Inserting a finite table leaves every other coordinate unchanged. -/
theorem cacheFin_of_not_mem {D R : Type} [DecidableEq D] : ∀ {n : ℕ}
    (addr : Fin n → D) (vals : Fin n → R) (c : (D →ₒ R).QueryCache) (x : D)
    (_hx : ∀ i, x ≠ addr i), cacheFin addr vals c x = c x
  | 0, addr, vals, c, x, hx => rfl
  | n + 1, addr, vals, c, x, hx => by
    rw [cacheFin, cacheFin_of_not_mem _ _ _ x (fun i => hx i.succ)]
    exact QueryCache.cacheQuery_of_ne c (vals 0) (hx 0)

/-- Every sampled entry is retained in the final cache. -/
theorem cacheFin_at {D R : Type} [DecidableEq D] : ∀ {n : ℕ}
    (addr : Fin n → D) (_ha : Function.Injective addr) (vals : Fin n → R)
    (c : (D →ₒ R).QueryCache) (i : Fin n), cacheFin addr vals c (addr i) = some (vals i)
  | 0, addr, ha, vals, c, i => i.elim0
  | n + 1, addr, ha, vals, c, i => by
    cases i using Fin.cases with
    | zero =>
      rw [cacheFin, cacheFin_of_not_mem _ _ _ _ (fun j h => Fin.succ_ne_zero j (ha h).symm)]
      exact QueryCache.cacheQuery_self _ _ _
    | succ i =>
      exact cacheFin_at (fun j : Fin n => addr j.succ) (ha.comp (Fin.succ_injective n)) _ _ i

end ThresholdLeanXmssSecurity

end FreshStreams

section SequentialExecution
set_option backward.isDefEq.respectTransparency false
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable

section RoundComposition
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R Ia α : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable (Ro : Roles (RoSpec hs C) m) (D : C.Coalition) (A : HybridAdversary (RoSpec hs C) C E L R)
variable (F : Functionality (RoSpec hs C) C I O L R)

/-- The round runner before projecting its pending programs to outputs. -/
def executeSteps : ℕ → A.State → (C.Party → Step (RoSpec hs C) C E (CallSpec I O) α) →
    m (A.State × (C.Party → Step (RoSpec hs C) C E (CallSpec I O) α))
  | 0, state, steps => pure (state, steps)
  | fuel + 1, state, steps =>
    if ∀ i, i ∉ D.1 → (steps i).isDone then pure (state, steps) else do
      let (state, steps, _) ← hybridStepRound Ro D A F state steps
      executeSteps fuel state steps

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `hybridExecuteRounds` is the output projection of the runner that retains pending programs. -/
theorem executeRounds_eq_executeSteps (fuel : ℕ) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E (CallSpec I O) α) :
    hybridExecuteRounds Ro D A F fuel state steps =
      (fun p => (p.1, fun i => (p.2 i).output)) <$> executeSteps Ro D A F fuel state steps := by
  induction fuel generalizing state steps with
  | zero => simp [hybridExecuteRounds, executeSteps]
  | succ fuel ih =>
    simp only [hybridExecuteRounds, executeSteps]
    split_ifs
    · simp
    · rw [map_bind]
      exact bind_congr fun p => ih p.1 p.2.1

end RoundComposition

section Continuations
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E α β : Type} {κ : Type}
    {G : OracleSpec κ}

/-- Continue a suspended program, without running past its next interaction. -/
def continueStep (k : α → PartyM (RoSpec hs C) C E G β) : Step (RoSpec hs C) C E G α → OracleComp
    (LocalSpec hs C) (Step (RoSpec hs C) C E G β)
  | .done none => pure (.done none)
  | .done (some a) => advance (k a).run
  | .wait outbox resume => pure (.wait outbox fun inbox =>
      (OptionT.mk (resume inbox) >>= k).run)
  | .call input resume => pure (.call input fun response =>
      (OptionT.mk (resume response) >>= k).run)

/-- Advancing a sequential program first advances its prefix and then attaches the continuation. -/
theorem advance_bind (p : PartyM (RoSpec hs C) C E G α) (k : α → PartyM (RoSpec hs C) C E G β) :
    advance (p >>= k).run = advance p.run >>= continueStep k := by
  simp only [OptionT.run_bind, Option.elimM]
  change advance (p.run >>= fun a => a.elim (pure none) (fun a => (k a).run)) = _
  generalize p.run = oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    change advance (a.elim (pure none) (fun a => (k a).run)) = pure (.done a) >>= continueStep k
    rw [pure_bind]
    cases a <;> rfl
  | query_bind q f ih =>
    rcases q with (q | mail) | input
    · simp only [bind_assoc]
      change (OracleComp.lift (OracleSpec.query q) >>= fun r =>
        advance (f r >>= fun a => a.elim (pure none) (fun a => (k a).run))) =
        (OracleComp.lift (OracleSpec.query q) >>= fun r => advance (f r)) >>= continueStep k
      simp only [bind_assoc]
      exact bind_congr ih
    · rw [bind_assoc]
      change pure (.wait mail (fun response => f response >>= fun a =>
        a.elim (pure none) (fun a => (k a).run))) = pure (.wait mail f) >>= continueStep k
      simp only [pure_bind, continueStep, OptionT.run_bind, OptionT.run_mk, Option.elimM]
    · rw [bind_assoc]
      change pure (.call input (fun response => f response >>= fun a =>
        a.elim (pure none) (fun a => (k a).run))) = pure (.call input f) >>= continueStep k
      simp only [pure_bind, continueStep, OptionT.run_bind, OptionT.run_mk, Option.elimM]

end Continuations

end ThresholdLeanXmssSecurity

end SequentialExecution

section GoodOutputCoupling
open scoped ENNReal
open OracleComp.ProgramLogic.Relational
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable

section BadCoupling
variable {ι σ α : Type} {spec : OracleSpec ι}

/-- A step may first set the flag and return different answers.
Only its good outputs must agree. -/
theorem simulateQ_probOutput_good_eq (I J : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (hstep : ∀ t s r, ¬ bad r.2 → Pr{let z ← (I t).run s}[z = r] = Pr{let z ← (J t).run s}[z = r])
    (hI : ∀ t s, bad s → ∀ r ∈ support ((I t).run s), bad r.2)
    (hJ : ∀ t s, bad s → ∀ r ∈ support ((J t).run s), bad r.2)
    (game : OracleComp spec α) (s : σ) (r : α × σ) (hr : ¬ bad r.2) :
    Pr{let z ← (simulateQ I game).run s}[z = r] = Pr{let z ← (simulateQ J game).run s}[z = r] := by
  induction game using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun p => ?_
    by_cases hp : bad p.2
    · have hzI : Pr{let z ← (simulateQ I (k p.1)).run p.2}[z = r] = 0 :=
        prEvent_eq_zero_of_not_mem_support _
          fun hm => hr (ThresholdLeanXmss.Dkg.simulateQ_sticky I bad hI (k p.1) p.2 hp r hm)
      have hzJ : Pr{let z ← (simulateQ J (k p.1)).run p.2}[z = r] = 0 :=
        prEvent_eq_zero_of_not_mem_support _
          fun hm => hr (ThresholdLeanXmss.Dkg.simulateQ_sticky J bad hJ (k p.1) p.2 hp r hm)
      rw [hzI, hzJ, mul_zero, mul_zero]
    · rw [hstep t s p hp, ih]

/-- The two simulations assign the same total mass to the monotone bad event. -/
theorem simulateQ_probBad_eq (I J : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (hstep : ∀ t s r, ¬ bad r.2 → Pr{let z ← (I t).run s}[z = r] = Pr{let z ← (J t).run s}[z = r])
    (hI : ∀ t s, bad s → ∀ r ∈ support ((I t).run s), bad r.2)
    (hJ : ∀ t s, bad s → ∀ r ∈ support ((J t).run s), bad r.2)
    (game : OracleComp spec α) (s : σ) :
    Pr{let z ← (simulateQ I game).run s}[(bad ∘ Prod.snd) z] =
      Pr{let z ← (simulateQ J game).run s}[(bad ∘ Prod.snd) z] := by
  have hg : Pr{let r ← (simulateQ I game).run s}[¬ bad r.2] =
      Pr{let r ← (simulateQ J game).run s}[¬ bad r.2] := by
    rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite]
    refine tsum_congr fun r => ?_
    split_ifs with hr
    · rfl
    · exact simulateQ_probOutput_good_eq I J bad hstep hI hJ game s r hr
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ I game).run s) (fun r => bad r.2)
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ J game).run s) (fun r => bad r.2)
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  rw [hg] at h₁
  exact (ENNReal.add_left_inj (prEvent_ne_top _)).mp (h₁.trans h₂.symm)

/-- Identical until bad, allowing the triggering query itself to have different bad outputs. -/
theorem tvDist_simulateQ_le_probBad_of_good_outputs
    (I J : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (hstep : ∀ t s r, ¬ bad r.2 → Pr{let z ← (I t).run s}[z = r] = Pr{let z ← (J t).run s}[z = r])
    (hI : ∀ t s, bad s → ∀ r ∈ support ((I t).run s), bad r.2)
    (hJ : ∀ t s, bad s → ∀ r ∈ support ((J t).run s), bad r.2)
    (game : OracleComp spec α) (s : σ) :
    letI : MeasurableSpace α := ⊤
    measureTVDist ((simulateQ I game).run' s) ((simulateQ J game).run' s) ≤
      Pr{let z ← (simulateQ I game).run s}[(bad ∘ Prod.snd) z].toReal := by
  let : MeasurableSpace α := ⊤
  have hgood : ∀ p : α × σ → Prop, Pr{let z ← (simulateQ I game).run s}[p z ∧ ¬ bad z.2] =
      Pr{let z ← (simulateQ J game).run s}[p z ∧ ¬ bad z.2] := by
    intro p
    rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite]
    refine tsum_congr fun z => ?_
    by_cases hz : p z ∧ ¬ bad z.2
    · rw [ite_eq_left hz, ite_eq_left hz, simulateQ_probOutput_good_eq I J bad hstep hI hJ game s z
        hz.2]
    · rw [ite_eq_right hz, ite_eq_right hz]
  have h := measureETVDist_map_le_prEvent_of_agree ((simulateQ I game).run s)
      ((simulateQ J game).run s)
    Prod.fst (fun z => bad z.2) hgood (simulateQ_probBad_eq I J bad hstep hI hJ game s).ge
  rw [StateT.run'_eq, StateT.run'_eq, measureTVDist_eq_toReal_measureETVDist]
  exact ENNReal.toReal_mono (prEvent_ne_top _) h

end BadCoupling
end ThresholdLeanXmssSecurity
end GoodOutputCoupling

section KeyJointCoupling
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable

/-- Full hash outputs for hidden named stream keys.
The low half is the AES key. -/
abbrev FullKeyCache (C : Committee) := ((KeyName C × Seed) →ₒ Seed).QueryCache

/-- A public hash cache and deferred private stream-key answers, with their first owners. -/
structure KeyJointState {ι : Type} (hs : OracleSpec ι) (C : Committee) where
  hash : hs.QueryCache
  keys : FullKeyCache C
  used : Seed → Option (KeyName C)
  bad : Bool

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- The AES key of a stream from the seed of its key. -/
def aesKey (v : Seed) : BitVec 128 := keyOfDigest (halfOf 0 v)

def KeyJointState.privateHash (s : KeyJointState hs C) (k : Seed) : Option Seed :=
  (s.used k).bind fun name => s.keys (name, k)

/-- The private answer at the stream-key cell `t`, as an answer of `t`. -/
def KeyJointState.privateCell (prims : Primitives hs C) (s : KeyJointState hs C) (t : ι) :
    Option (hs.Range t) :=
  if h : ∃ k, prims.streamCell k = t then
    (s.privateHash h.choose).map fun v =>
      cast (congrArg hs.Range h.choose_spec) ((prims.setupEquiv (.streamKey h.choose)).symm v)
  else none

/-- Whether the key of the stream-key cell `t` has a first owner. -/
def KeyJointState.usedCell (prims : Primitives hs C) (s : KeyJointState hs C) (t : ι) : Bool :=
  if h : ∃ k, prims.streamCell k = t then (s.used h.choose).isSome else false

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem streamCell_injective (prims : Primitives hs C) : Function.Injective prims.streamCell :=
  fun _ _ h => by cases prims.setupCell_injective h; rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem privateCell_streamCell (prims : Primitives hs C) (s : KeyJointState hs C) (k : Seed) :
    s.privateCell prims (prims.streamCell k) =
      (s.privateHash k).map (prims.setupEquiv (.streamKey k)).symm := by
  have h : ∃ k', prims.streamCell k' = prims.streamCell k := ⟨k, rfl⟩
  have key : ∀ k' (e : prims.streamCell k' = prims.streamCell k),
      (s.privateHash k').map
          (fun v => cast (congrArg hs.Range e) ((prims.setupEquiv (.streamKey k')).symm v)) =
        (s.privateHash k).map (prims.setupEquiv (.streamKey k)).symm := by
    intro k' e
    obtain rfl := streamCell_injective prims e
    rfl
  rw [KeyJointState.privateCell, dite_eq_left h]
  exact key _ h.choose_spec

omit [∀ t, SampleableType (hs.Range t)] in
theorem privateCell_of_not (prims : Primitives hs C) (s : KeyJointState hs C) {t : ι}
    (h : ¬ ∃ k, prims.streamCell k = t) : s.privateCell prims t = none := by
  rw [KeyJointState.privateCell, dite_eq_right h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem usedCell_streamCell (prims : Primitives hs C) (s : KeyJointState hs C) (k : Seed) :
    s.usedCell prims (prims.streamCell k) = (s.used k).isSome := by
  have h : ∃ k', prims.streamCell k' = prims.streamCell k := ⟨k, rfl⟩
  rw [KeyJointState.usedCell, dite_eq_left h, streamCell_injective prims h.choose_spec]

omit [∀ t, SampleableType (hs.Range t)] in
theorem usedCell_of_not (prims : Primitives hs C) (s : KeyJointState hs C) {t : ι}
    (h : ¬ ∃ k, prims.streamCell k = t) : s.usedCell prims t = false := by
  rw [KeyJointState.usedCell, dite_eq_right h]

def onJointHash {α : Type} (m : StateT hs.QueryCache ProbComp α) :
    StateT (KeyJointState hs C) ProbComp α := StateT.mk fun s =>
  (fun r => (r.1, { s with hash := r.2 })) <$> m.run s.hash

/-- A public hash query either exposes a deferred real answer or uses the public cache. -/
def jointHash (prims : Primitives hs C) (real : Bool) (q : ι) :
    StateT (KeyJointState hs C) ProbComp (hs.Range q) := StateT.mk fun s =>
  if real then (match s.hash q, s.privateCell prims q with
    | none, some v => pure (v, { s with hash := s.hash.cacheQuery q v })
    | _, _ => (onJointHash (prims.hashAnswer q)).run s)
  else (onJointHash (prims.hashAnswer q)).run s

/-- A fresh private answer of the stream-key cell of `k`, as a seed. -/
def freshKey (prims : Primitives hs C) (k : Seed) : ProbComp Seed :=
  prims.setupEquiv (.streamKey k) <$> ($ᵗ hs.Range (prims.streamCell k))

/-- The named private answer.
The real variant reuses an already existing hash of the key. -/
def jointHidden (prims : Primitives hs C) (real : Bool) (x : KeyName C × Seed) :
    StateT (KeyJointState hs C) ProbComp Seed := StateT.mk fun s =>
  match s.keys x with
  | some v => pure (v, s)
  | none => do
    let v ← if real then
        (match (s.hash (prims.streamCell x.2)).map (prims.setupEquiv (.streamKey x.2)) <|>
          s.privateHash x.2 with
        | some v => pure v
        | none => freshKey prims x.2)
      else freshKey prims x.2
    pure (v, { s with
      keys := s.keys.cacheQuery x v
      used := if (s.used x.2).isSome then s.used else Function.update s.used x.2 (some x.1) })

/-- Whether a programming query is at the stream-key cell of a key with a private answer. -/
def KeyJointState.privateProgram (prims : Primitives hs C) (s : KeyJointState hs C)
    (x : (ProgramSpec (RoSpec hs C)).Domain) : Bool :=
  Sum.elim (fun t => (s.privateCell prims t).isSome) (fun _ => false) x.1

def jointProgram (prims : Primitives hs C) (real : Bool) (x : (ProgramSpec (RoSpec hs C)).Domain) :
    StateT (KeyJointState hs C) ProbComp Bool := StateT.mk fun s =>
  if real && s.privateProgram prims x then pure (false, s)
  else (onJointHash (prims.programAnswer x)).run s

def jointLocal (prims : Primitives hs C) (real : Bool) :
    QueryImpl (LocalSpec hs C) (StateT (KeyJointState hs C) ProbComp) :=
  fun q => match q with
  | .inl u => onJointHash ((unifFwdImpl hs) u)
  | .inr (.inl q) => jointHash prims real q
  | .inr (.inr x) => do
      let h ← jointHash prims real (prims.streamCell x.1.2)
      pure (prims.aes.eval (prims.decode x.1.2 h) x.2)

/-- The three bad events: public use of a private key, an already cached first use, and reuse of one
hidden key under another name. -/
def keyJointRisk (prims : Primitives hs C) (D : C.Coalition) (q : (WorldSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) : Bool :=
  match q with
  | .inl (.inr ⟨.inl t, _⟩) => s.usedCell prims t
  | .inl (.inl (.inr (.inl q))) => s.usedCell prims q
  | .inl (.inl (.inr (.inr x))) => (s.used x.1.2).isSome
  | .inr (.inr (.inl q)) => s.usedCell prims q
  | .inr (.inr (.inr x)) =>
    if Hidden D x.1.1 then
      !(s.keys x.1).isSome &&
        ((s.hash (prims.streamCell x.1.2)).isSome || (s.used x.1.2).isSome)
    else (s.used x.1.2).isSome
  | _ => false

/-- The common monitored state representation of the real and independently keyed worlds. -/
def jointKeyWorldCore (prims : Primitives hs C) (D : C.Coalition) (real : Bool) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (KeyJointState hs C) ProbComp) := fun q =>
  match q with
  | .inl (.inl q) => jointLocal prims real q
  | .inl (.inr x) => jointProgram prims real x
  | .inr (.inr (.inr x)) =>
    if Hidden D x.1.1 then do
      let h ← jointHidden prims real x.1
      pure (prims.aes.eval (aesKey h) x.2)
    else jointLocal prims real (.inr (.inr x))
  | .inr q => jointLocal prims real q

def jointKeyWorld (prims : Primitives hs C) (D : C.Coalition) (real : Bool) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (KeyJointState hs C) ProbComp) := fun q =>
  StateT.mk fun s =>
    (fun r => (r.1, { r.2 with bad := s.bad || keyJointRisk prims D q s })) <$>
      (jointKeyWorldCore prims D real q).run s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
@[simp] theorem privateHash_eq_none (s : KeyJointState hs C) (k : Seed)
    (h : s.used k = none) : s.privateHash k = none := by simp [KeyJointState.privateHash, h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem privateCell_eq_none_of_unused (prims : Primitives hs C) (s : KeyJointState hs C) (q : ι)
    (h : ∀ k, q = prims.streamCell k → s.used k = none) : s.privateCell prims q = none := by
  by_cases hq : ∃ k, prims.streamCell k = q
  · obtain ⟨k, rfl⟩ := hq
    rw [privateCell_streamCell, privateHash_eq_none s k (h k rfl), Option.map_none]
  · exact privateCell_of_not prims s hq

theorem jointHash_eq_of_unused (prims : Primitives hs C) (q : ι) (s : KeyJointState hs C)
    (h : ∀ k, q = prims.streamCell k → s.used k = none) :
    (jointHash prims true q).run s = (jointHash prims false q).run s := by
  have hp := privateCell_eq_none_of_unused prims s q h
  simp only [jointHash, StateT.run_mk, ite_true, Bool.false_eq_true, ite_false, hp]
  cases s.hash q <;> rfl

omit [DecidableEq ι] in
theorem jointHidden_eq_of_fresh (prims : Primitives hs C) (x : KeyName C × Seed)
    (s : KeyJointState hs C)
    (h : s.keys x = none → s.hash (prims.streamCell x.2) = none ∧ s.used x.2 = none) :
    (jointHidden prims true x).run s = (jointHidden prims false x).run s := by
  cases hk : s.keys x with
  | some v => simp [jointHidden, hk]
  | none =>
    obtain ⟨hh, hu⟩ := h hk
    simp only [jointHidden, StateT.run_mk, hk, hh, privateHash_eq_none s x.2 hu]
    rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem privateProgram_eq_false (prims : Primitives hs C)
    (x : (ProgramSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (h : ∀ t, x.1 = .inl t → ∀ k, t = prims.streamCell k → s.used k = none) :
    s.privateProgram prims x = false := by
  rcases x with ⟨t | y, u⟩
  · have hp := privateCell_eq_none_of_unused prims s t (h t rfl)
    rw [KeyJointState.privateProgram, Sum.elim_inl, hp]
    rfl
  · rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem jointProgram_eq_of_unused (prims : Primitives hs C)
    (x : (ProgramSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (h : ∀ t, x.1 = .inl t → ∀ k, t = prims.streamCell k → s.used k = none) :
    (jointProgram prims true x).run s = (jointProgram prims false x).run s := by
  simp only [jointProgram, StateT.run_mk, privateProgram_eq_false prims x s h, Bool.and_false,
    Bool.false_and]

omit [∀ t, SampleableType (hs.Range t)] in
theorem usedCell_eq_false (prims : Primitives hs C) (s : KeyJointState hs C) (q : ι)
    (h : s.usedCell prims q = false) : ∀ k, q = prims.streamCell k → s.used k = none := by
  rintro k rfl
  rw [usedCell_streamCell] at h
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

theorem jointKeyWorldCore_eq_of_no_risk (prims : Primitives hs C) (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (h : keyJointRisk prims D q s = false) :
    (jointKeyWorldCore prims D true q).run s = (jointKeyWorldCore prims D false q).run s := by
  rcases q with ((u | q | x) | p) | (u | q | x)
  · rfl
  · exact jointHash_eq_of_unused prims q s (usedCell_eq_false prims s q h)
  · simp only [jointKeyWorldCore, jointLocal, StateT.run_bind]
    rw [jointHash_eq_of_unused prims (prims.streamCell x.1.2) s (by
      intro k hk
      obtain rfl := streamCell_injective prims hk
      simpa [keyJointRisk] using h)]
  · exact jointProgram_eq_of_unused prims p s (by
      intro t ht
      rcases p with ⟨t' | y, u⟩
      · cases ht
        exact usedCell_eq_false prims s t h
      · cases ht)
  · rfl
  · exact jointHash_eq_of_unused prims q s (usedCell_eq_false prims s q h)
  · by_cases hh : Hidden D x.1.1
    · simp only [jointKeyWorldCore, ite_eq_left hh, StateT.run_bind]
      rw [jointHidden_eq_of_fresh prims x.1 s (by
        intro hk
        simpa [keyJointRisk, hh, hk] using h)]
    · simp only [jointKeyWorldCore, ite_eq_right hh, jointLocal, StateT.run_bind]
      rw [jointHash_eq_of_unused prims (prims.streamCell x.1.2) s (by
        intro k hk
        obtain rfl := streamCell_injective prims hk
        simpa [keyJointRisk, hh] using h)]

/-- The flag is absorbing, and also records a risk at the current query. -/
theorem jointKeyWorld_bad (prims : Primitives hs C) (D : C.Coalition) (real : Bool)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (r : (WorldSpec (RoSpec hs C)).Range q × KeyJointState hs C)
    (hr : r ∈ support ((jointKeyWorld prims D real q).run s)) :
    r.2.bad = (s.bad || keyJointRisk prims D q s) := by
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, _, rfl⟩ := hr
  rfl

/-- The monitored worlds assign identical mass to every good answer and successor state. -/
theorem jointKeyWorld_good (prims : Primitives hs C) (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (r : (WorldSpec (RoSpec hs C)).Range q × KeyJointState hs C) (hr : r.2.bad ≠ true) :
    Pr{let z ← (jointKeyWorld prims D true q).run s}[z = r] =
      Pr{let z ← (jointKeyWorld prims D false q).run s}[z = r] := by
  by_cases h : keyJointRisk prims D q s = false
  · simp only [jointKeyWorld, StateT.run_mk, jointKeyWorldCore_eq_of_no_risk prims D q s h]
  · have hz (real : Bool) : Pr{let z ← (jointKeyWorld prims D real q).run s}[z = r] = 0 := by
      refine prEvent_eq_zero_of_not_mem_support _ fun hm => ?_
      have hb := jointKeyWorld_bad prims D real q s r hm
      have ht : keyJointRisk prims D q s = true := Bool.eq_true_of_not_eq_false h
      exact hr (hb.trans (by simp [ht]))
    rw [hz true, hz false]

/-- The full adaptive computation differs by at most the monitored stream-key bad event. -/
theorem jointKeyWorld_coupling (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    (game : OracleComp (WorldSpec (RoSpec hs C)) α) (s : KeyJointState hs C) :
    letI : MeasurableSpace α := ⊤
    measureTVDist ((simulateQ (jointKeyWorld prims D true) game).run' s)
      ((simulateQ (jointKeyWorld prims D false) game).run' s) ≤
      Pr{let r ← (simulateQ (jointKeyWorld prims D true) game).run s}[r.2.bad = true].toReal := by
  refine tvDist_simulateQ_le_probBad_of_good_outputs _ _ (fun s => s.bad = true) ?_ ?_ ?_ game s
  · exact fun q s r hr => jointKeyWorld_good prims D q s r hr
  · intro q s hs r hr
    rw [jointKeyWorld_bad prims D true q s r hr, hs]
    rfl
  · intro q s hs r hr
    rw [jointKeyWorld_bad prims D false q s r hr, hs]
    rfl



end ThresholdLeanXmssSecurity
end KeyJointCoupling

section KeyIdealProjection
namespace ThresholdLeanXmssSecurity
open OracleComp.DeferredSampling
attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

theorem lanes2_keyOfDigest (d : Digest) : Tsig.lanes2 (keyOfDigest d) = d := by
  rcases d with ⟨lo, hi⟩
  simp only [Tsig.lanes2, keyOfDigest]
  congr 1
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]

theorem keyOfDigest_lanes2 (v : BitVec 128) : keyOfDigest (Tsig.lanes2 v) = v := by
  simp only [Tsig.lanes2, keyOfDigest, UInt64.toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h]
  · simp only [h]
    rw [BitVec.getLsbD_extractLsb']
    have : i - 64 < 64 := by omega
    simp [this, show 64 + (i - 64) = i by omega]

/-- A seed as the AES keys of its two halves. -/
def seedKeys : Seed ≃ BitVec 128 × BitVec 128 where
  toFun v := (aesKey v, keyOfDigest (halfOf 1 v))
  invFun p := ⟨(Tsig.lanes2 p.1).lo, (Tsig.lanes2 p.1).hi, (Tsig.lanes2 p.2).lo,
    (Tsig.lanes2 p.2).hi⟩
  left_inv v := by
    rcases v with ⟨w0, w1, w2, w3⟩
    simp only [aesKey, halfOf]
    simp [lanes2_keyOfDigest]
  right_inv p := by
    rcases p with ⟨a, b⟩
    exact Prod.ext (keyOfDigest_lanes2 a) (keyOfDigest_lanes2 b)

omit [DecidableEq ι] in
/-- The AES key of a fresh stream-key answer is uniform. -/
theorem evalDist_aesKey_freshKey (prims : Primitives hs C) (k : Seed) :
    (aesKey <$> freshKey prims k) =ᵈ ($ᵗ BitVec 128 : ProbComp (BitVec 128)) := by
  have h1 : (aesKey <$> freshKey prims k) =ᵈ (aesKey <$> ($ᵗ Seed : ProbComp Seed)) :=
    (prims.setupEquiv_uniform (.streamKey k)).map aesKey
  have h2 : (aesKey <$> ($ᵗ Seed : ProbComp Seed)) =
      Prod.fst <$> (seedKeys <$> ($ᵗ Seed : ProbComp Seed)) := by
    simp [Functor.map_map, seedKeys]
  refine h1.trans ?_
  rw [h2]
  refine ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    seedKeys.bijective).map Prod.fst).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure]
  exact (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _).trans
    (by rw [bind_pure])

def truncateKeyCache (c : FullKeyCache C) : KeyCache C := QueryCache.ofFn fun x =>
    (c x).map aesKey

theorem truncateKeyCache_cacheQuery (c : FullKeyCache C) (x : KeyName C × Seed) (v : Seed) :
    truncateKeyCache (c.cacheQuery x v) = (truncateKeyCache c).cacheQuery x (aesKey v) := by
  refine QueryCache.ext fun y => ?_
  by_cases h : y = x
  · subst y; simp [truncateKeyCache]
  · simp [truncateKeyCache, QueryCache.cacheQuery_of_ne, h]

def keyJointIdealProjection (s : KeyJointState hs C) : hs.QueryCache × KeyCache C :=
  (s.hash, truncateKeyCache s.keys)

theorem jointHash_false (prims : Primitives hs C) (q : ι) :
    jointHash prims false q = onJointHash (prims.hashAnswer q) := by
  apply StateT.ext; intro s; rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem jointProgram_false (prims : Primitives hs C) (x : (ProgramSpec (RoSpec hs C)).Domain) :
    jointProgram prims false x = onJointHash (prims.programAnswer x) := by
  apply StateT.ext; intro s; rfl

theorem jointLocal_false (prims : Primitives hs C) (q : (LocalSpec hs C).Domain) :
    jointLocal prims false q = onJointHash (prims.localAnswer q) := by
  rcases q with u | q | x
  · rfl
  · exact jointHash_false prims q
  · apply StateT.ext; intro s
    simp only [jointLocal, jointHash_false, onJointHash, StateT.run_mk, bind_pure_comp,
      Primitives.localAnswer, QueryImpl.add_apply_inr, Primitives.prgAnswer, StateT.run_map,
      Functor.map_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onJointHash_idealProjection {α : Type} (m : StateT hs.QueryCache ProbComp α)
    (s : KeyJointState hs C) :
    Prod.map id keyJointIdealProjection <$> (onJointHash m).run s =
      (fun r => (r.1, (r.2, truncateKeyCache s.keys))) <$> m.run s.hash := by
  simp [onJointHash, Functor.map_map, keyJointIdealProjection]

omit [DecidableEq ι] in
theorem jointHidden_false_projection (prims : Primitives hs C) (x : KeyName C × Seed)
    (s : KeyJointState hs C) :
    ((fun r => (aesKey r.1, keyJointIdealProjection r.2)) <$> (jointHidden prims false x).run s) =ᵈ
      ((fun r => (r.1, (s.hash, r.2))) <$>
        ((((KeyName C × Seed) →ₒ BitVec 128).randomOracle x).run (truncateKeyCache s.keys))) := by
  cases hc : s.keys x with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ (show truncateKeyCache s.keys x = some (aesKey v) by
      simp [truncateKeyCache, hc])]
    simp [jointHidden, hc, keyJointIdealProjection]
  | none =>
    rw [QueryImpl.withCaching_run_none _ (show truncateKeyCache s.keys x = none by
      simp [truncateKeyCache, hc])]
    simp only [jointHidden, StateT.run_mk, hc, Bool.false_eq_true, ite_false,
      bind_pure_comp, Functor.map_map]
    simp only [keyJointIdealProjection, truncateKeyCache_cacheQuery]
    have h := (evalDist_aesKey_freshKey prims x.2).map
      (fun v => (v, (s.hash, (truncateKeyCache s.keys).cacheQuery x v)))
    simpa only [Functor.map_map, Function.comp_def, uniformSampleImpl] using h

theorem jointKeyWorld_false_query_projection (prims : Primitives hs C) (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) :
    (Prod.map id keyJointIdealProjection <$> (jointKeyWorld prims D false q).run s) =ᵈ
      (lazyKeyWorld prims D q).run (keyJointIdealProjection s) := by
  have hf : Prod.map id keyJointIdealProjection <$> (jointKeyWorld prims D false q).run s =
      Prod.map id keyJointIdealProjection <$> (jointKeyWorldCore prims D false q).run s := by
    simp [jointKeyWorld, Functor.map_map, keyJointIdealProjection, Prod.map]
    rfl
  rw [hf]
  rcases q with ((u | q | x) | p) | (u | q | x)
  all_goals simp only [jointKeyWorldCore]
  all_goals simp only [jointLocal_false, jointProgram_false, onJointHash_idealProjection,
    lazyKeyWorld, StateT.run_mk, keyJointIdealProjection]
  all_goals try rfl
  case inr.inr.inr =>
    by_cases hh : Hidden D x.1.1
    · simp only [ite_eq_left hh, bind_pure_comp, StateT.run_map,
        Functor.map_map]
      have h := (jointHidden_false_projection prims x.1 s).map
        (fun r : BitVec 128 × hs.QueryCache × KeyCache C => (prims.aes.eval r.1 x.2, r.2))
      simpa only [Functor.map_map, Function.comp_def, Prod.map, id_eq, StateT.run_mk,
        keyJointIdealProjection] using h
    · simp only [ite_eq_right hh, onJointHash_idealProjection, StateT.run_mk]
      rfl

/-- The ideal monitored handler projects to `lazyKeyWorld`. -/
theorem jointKeyWorld_false_projection (prims : Primitives hs C) (D : C.Coalition) {α : Type}
    (game : OracleComp (WorldSpec (RoSpec hs C)) α) (s : KeyJointState hs C) :
    (simulateQ (jointKeyWorld prims D false) game).run' s =ᵈ
      (simulateQ (lazyKeyWorld prims D) game).run' (keyJointIdealProjection s) := by
  have h := evalDist_simulateQ_state_projection (jointKeyWorld prims D false) (lazyKeyWorld prims D)
    keyJointIdealProjection (jointKeyWorld_false_query_projection prims D) game s
  have hp := h.map Prod.fst
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id_eq] using hp

end ThresholdLeanXmssSecurity
end KeyIdealProjection

section KeyRealProjection
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The real hash cache contains both the public and deferred private answers. -/
def KeyJointState.realCache (s : KeyJointState hs C) : hs.QueryCache :=
  QueryCache.ofFn fun q => s.hash q <|> s.privateCell prims q

/-- Names for one hidden key agree, and a public copy agrees with its private copy. -/
def KeyJointState.Coherent (s : KeyJointState hs C) : Prop :=
  (∀ x v, s.keys x = some v → s.privateHash x.2 = some v) ∧
  (∀ k v, s.privateHash k = some v → s.hash (prims.streamCell k) = none ∨
    s.hash (prims.streamCell k) = some ((prims.setupEquiv (.streamKey k)).symm v)) ∧
  (∀ k, (s.used k).isSome = (s.privateHash k).isSome)

/-- Register the first name of a key and its full private hash answer. -/
def keyJointInsert (s : KeyJointState hs C) (x : KeyName C × Seed) (v : Seed) :
    KeyJointState hs C :=
  { s with
    keys := s.keys.cacheQuery x v
    used := if (s.used x.2).isSome then s.used else Function.update s.used x.2 (some x.1) }

variable {prims}

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_streamCell (s : KeyJointState hs C) (k : Seed) :
    s.realCache prims (prims.streamCell k) = (s.hash (prims.streamCell k) <|>
      (s.privateHash k).map (prims.setupEquiv (.streamKey k)).symm) := by
  simp [KeyJointState.realCache, privateCell_streamCell]

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_of_not (s : KeyJointState hs C) {q : ι} (h : ¬ ∃ k, prims.streamCell k = q) :
    s.realCache prims q = s.hash q := by
  simp [KeyJointState.realCache, privateCell_of_not prims s h]

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_private (s : KeyJointState hs C) (hco : s.Coherent prims) (k : Seed) (v : Seed)
    (h : s.privateHash k = some v) :
    s.realCache prims (prims.streamCell k) = some ((prims.setupEquiv (.streamKey k)).symm v) := by
  rw [realCache_streamCell]
  rcases hco.2.1 k v h with hh | hh <;> simp [h, hh]

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_keys (s : KeyJointState hs C) (hco : s.Coherent prims) (x : KeyName C × Seed)
    (v : Seed) (h : s.keys x = some v) :
    s.realCache prims (prims.streamCell x.2) =
      some ((prims.setupEquiv (.streamKey x.2)).symm v) :=
  realCache_private s hco x.2 v (hco.1 x v h)

omit [∀ t, SampleableType (hs.Range t)] in
theorem privateHash_keyJointInsert (s : KeyJointState hs C) (hco : s.Coherent prims)
    (x : KeyName C × Seed) (v : Seed)
    (hv : s.realCache prims (prims.streamCell x.2) = none ∨
      s.realCache prims (prims.streamCell x.2) = some ((prims.setupEquiv (.streamKey x.2)).symm v)) :
    (keyJointInsert s x v).privateHash = Function.update s.privateHash x.2 (some v) := by
  have hp : s.privateHash x.2 = none ∨ s.privateHash x.2 = some v := by
    cases hc : s.privateHash x.2 with
    | none => exact Or.inl rfl
    | some w =>
      have hfull := realCache_private s hco x.2 w hc
      rcases hv with hv | hv
      · rw [hfull] at hv; contradiction
      · rw [hfull] at hv
        exact Or.inr (congrArg some ((prims.setupEquiv _).symm.injective (Option.some.inj hv)))
  funext k
  by_cases hk : k = x.2
  · subst k
    cases hu : s.used x.2 with
    | none => simp [keyJointInsert, KeyJointState.privateHash, hu]
    | some name =>
      have hsome : (s.privateHash x.2).isSome = true := by simpa [hu] using (hco.2.2 x.2).symm
      have hpv : s.privateHash x.2 = some v := by
        rcases hp with hp | hp
        · simp [hp] at hsome
        · exact hp
      have hkey : s.keys (name, x.2) = some v := by
        simpa [KeyJointState.privateHash, hu] using hpv
      by_cases hn : name = x.1
      · subst name; simp [keyJointInsert, KeyJointState.privateHash, hu]
      · have hnx : (name, x.2) ≠ x := fun he => hn (congrArg Prod.fst he)
        simp [keyJointInsert, KeyJointState.privateHash, hu, QueryCache.cacheQuery_of_ne, hnx, hkey]
  · have hn : ∀ name, (name, k) ≠ x := by intro name h; exact hk (congrArg Prod.snd h)
    simp only [keyJointInsert, KeyJointState.privateHash]
    split_ifs
    · cases hu : s.used k <;> simp [Function.update_of_ne hk, QueryCache.cacheQuery_of_ne, hn,
        KeyJointState.privateHash, hu]
    · simp only [Function.update_of_ne hk]
      cases hu : s.used k <;> simp [QueryCache.cacheQuery_of_ne, hn, KeyJointState.privateHash, hu]

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_keyJointInsert (s : KeyJointState hs C) (hco : s.Coherent prims)
    (x : KeyName C × Seed) (v : Seed)
    (hv : s.realCache prims (prims.streamCell x.2) = none ∨
      s.realCache prims (prims.streamCell x.2) = some ((prims.setupEquiv (.streamKey x.2)).symm v)) :
    (keyJointInsert s x v).realCache prims =
      (s.realCache prims).cacheQuery (prims.streamCell x.2)
        ((prims.setupEquiv (.streamKey x.2)).symm v) := by
  have hp := privateHash_keyJointInsert s hco x v hv
  have hh : s.hash (prims.streamCell x.2) = none ∨
      s.hash (prims.streamCell x.2) = some ((prims.setupEquiv (.streamKey x.2)).symm v) := by
    cases hc : s.hash (prims.streamCell x.2) with
    | none => exact Or.inl rfl
    | some w =>
      have hf : s.realCache prims (prims.streamCell x.2) = some w := by
        rw [realCache_streamCell, hc]; rfl
      rcases hv with hv | hv
      · rw [hf] at hv; contradiction
      · rw [hf] at hv; cases hv; exact Or.inr rfl
  refine QueryCache.ext fun q => ?_
  by_cases hq : ∃ k, prims.streamCell k = q
  · obtain ⟨k, rfl⟩ := hq
    rw [realCache_streamCell]
    change (s.hash (prims.streamCell k) <|>
      ((keyJointInsert s x v).privateHash k).map (prims.setupEquiv (.streamKey k)).symm) = _
    rw [hp]
    by_cases hk : k = x.2
    · subst k
      rcases hh with hh | hh <;> simp [hh]
    · have hne : prims.streamCell k ≠ prims.streamCell x.2 :=
        fun e => hk (streamCell_injective prims e)
      simp [hk, hne, realCache_streamCell]
  · have hne : q ≠ prims.streamCell x.2 := fun e => hq ⟨x.2, e.symm⟩
    rw [realCache_of_not _ hq, QueryCache.cacheQuery_of_ne _ _ hne, realCache_of_not _ hq]
    rfl

omit [∀ t, SampleableType (hs.Range t)] in
theorem coherent_keyJointInsert (s : KeyJointState hs C) (hco : s.Coherent prims)
    (x : KeyName C × Seed) (v : Seed)
    (hv : s.realCache prims (prims.streamCell x.2) = none ∨
      s.realCache prims (prims.streamCell x.2) = some ((prims.setupEquiv (.streamKey x.2)).symm v)) :
    (keyJointInsert s x v).Coherent prims := by
  have hp := privateHash_keyJointInsert s hco x v hv
  refine ⟨?_, ?_, ?_⟩
  · intro y w hw
    change (s.keys.cacheQuery x v) y = some w at hw
    rw [hp]
    by_cases hy : y = x
    · subst y; simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hw
      subst w; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ hy] at hw
      by_cases hk : y.2 = x.2
      · have hfull := realCache_keys s hco y w hw
        rw [hk] at hfull
        rcases hv with hv | hv
        · rw [hfull] at hv; contradiction
        · rw [hfull] at hv
          have := (prims.setupEquiv _).symm.injective (Option.some.inj hv)
          subst this; simp [hk]
      · simpa [Function.update_of_ne hk] using hco.1 y w hw
  · intro k w hw
    rw [hp] at hw
    by_cases hk : k = x.2
    · subst k; simp only [Function.update_self, Option.some.injEq] at hw
      subst w
      change s.hash (prims.streamCell x.2) = none ∨
        s.hash (prims.streamCell x.2) = some ((prims.setupEquiv (.streamKey x.2)).symm v)
      cases hh : s.hash (prims.streamCell x.2) with
      | none => exact Or.inl rfl
      | some a =>
        have hf : s.realCache prims (prims.streamCell x.2) = some a := by
          rw [realCache_streamCell, hh]; rfl
        rcases hv with hv | hv
        · rw [hf] at hv; contradiction
        · rw [hf] at hv; cases hv; exact Or.inr rfl
    · rw [Function.update_of_ne hk] at hw
      exact hco.2.1 k w hw
  · intro k
    rw [hp]
    change ((if (s.used x.2).isSome then s.used else Function.update s.used x.2
        (some x.1)) k).isSome = _
    by_cases hk : k = x.2
    · subst k
      cases hu : s.used x.2 <;> simp [hu]
    · split_ifs
      · simpa [Function.update_of_ne hk] using hco.2.2 k
      · simpa [Function.update_of_ne hk] using hco.2.2 k

omit [∀ t, SampleableType (hs.Range t)] in
theorem coherent_hashInsert (s : KeyJointState hs C) (hco : s.Coherent prims) (q : ι)
    (v : hs.Range q) (hv : s.realCache prims q = none ∨ s.realCache prims q = some v) :
    ({ s with hash := s.hash.cacheQuery q v } : KeyJointState hs C).Coherent prims := by
  refine ⟨hco.1, ?_, hco.2.2⟩
  intro k w hw
  change s.privateHash k = some w at hw
  change (s.hash.cacheQuery q v) (prims.streamCell k) = none ∨ (s.hash.cacheQuery q v)
      (prims.streamCell k) = some ((prims.setupEquiv (.streamKey k)).symm w)
  by_cases hk : prims.streamCell k = q
  · subst q
    have hf := realCache_private s hco k w hw
    rcases hv with hv | hv
    · rw [hf] at hv; contradiction
    · rw [hf] at hv; cases hv; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ hk]
    exact hco.2.1 k w hw

omit [∀ t, SampleableType (hs.Range t)] in
theorem realCache_hashInsert (s : KeyJointState hs C) (q : ι) (v : hs.Range q) :
    ({ s with hash := s.hash.cacheQuery q v } : KeyJointState hs C).realCache prims =
      (s.realCache prims).cacheQuery q v := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : t = q
  · subst t
    simp [KeyJointState.realCache, QueryCache.cacheQuery_self]
  · simp [KeyJointState.realCache, QueryCache.cacheQuery_of_ne, ht, KeyJointState.privateCell,
      KeyJointState.privateHash]

omit [∀ t, SampleableType (hs.Range t)] in
theorem map_privateHash_orElse (s : KeyJointState hs C) (k : Seed) :
    ((s.hash (prims.streamCell k)).map (prims.setupEquiv (.streamKey k)) <|> s.privateHash k) =
      (s.realCache prims (prims.streamCell k)).map (prims.setupEquiv (.streamKey k)) := by
  rw [realCache_streamCell]
  cases s.hash (prims.streamCell k) <;> cases s.privateHash k <;> simp

omit [∀ t, SampleableType (hs.Range t)] in
theorem cacheQuery_of_cached {t : ι} (c : hs.QueryCache) {u : hs.Range t} (h : c t = some u) :
    c.cacheQuery t u = c := by
  refine QueryCache.ext fun q => ?_
  by_cases hq : q = t
  · subst q; simp [h]
  · simp [QueryCache.cacheQuery_of_ne _ _ hq]

theorem jointHidden_true_projection (x : KeyName C × Seed) (s : KeyJointState hs C)
    (hco : s.Coherent prims) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointHidden prims true x).run s =
      (fun r => (prims.setupEquiv (.streamKey x.2) r.1, r.2)) <$>
        ((hs.randomOracle (prims.streamCell x.2)).run (s.realCache prims)) := by
  cases hk : s.keys x with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ (realCache_keys s hco x v hk)]
    simp [jointHidden, hk, Prod.map]
  | none =>
    simp only [jointHidden, StateT.run_mk, hk, ite_true, map_privateHash_orElse]
    change Prod.map id (KeyJointState.realCache prims) <$>
      ((match (s.realCache prims (prims.streamCell x.2)).map (prims.setupEquiv (.streamKey x.2)) with
        | some v => pure v
        | none => freshKey prims x.2) >>= fun v => pure (v, keyJointInsert s x v)) = _
    cases hc : s.realCache prims (prims.streamCell x.2) with
    | some u =>
      rw [QueryImpl.withCaching_run_some _ hc]
      simp only [Option.map_some, pure_bind, map_pure, Prod.map, id_eq]
      rw [realCache_keyJointInsert s hco x _ (Or.inr (by rw [hc, Equiv.symm_apply_apply]))]
      rw [Equiv.symm_apply_apply, cacheQuery_of_cached _ hc]
    | none =>
      rw [QueryImpl.withCaching_run_none _ hc]
      simp only [Option.map_none, freshKey, bind_map_left, map_bind, map_pure, Prod.map, id_eq,
        Functor.map_map]
      rw [map_eq_bind_pure_comp]
      apply bind_congr
      intro u
      rw [realCache_keyJointInsert s hco x _ (Or.inl hc), Equiv.symm_apply_apply]
      rfl

theorem jointHidden_true_coherent (x : KeyName C × Seed) (s : KeyJointState hs C)
    (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointHidden prims true x).run s), r.2.Coherent prims := by
  cases hk : s.keys x with
  | some v => simpa [jointHidden, hk] using hco
  | none =>
    simp only [jointHidden, StateT.run_mk, hk, ite_true, map_privateHash_orElse]
    change ∀ r ∈ support ((match (s.realCache prims (prims.streamCell x.2)).map
        (prims.setupEquiv (.streamKey x.2)) with
        | some v => pure v
        | none => freshKey prims x.2) >>= fun v => pure (v, keyJointInsert s x v)),
          r.2.Coherent prims
    cases hc : s.realCache prims (prims.streamCell x.2) with
    | some u =>
      simp only [Option.map_some, pure_bind, support_pure, Set.mem_singleton_iff]
      rintro r rfl
      exact coherent_keyJointInsert s hco x _ (Or.inr (by rw [hc, Equiv.symm_apply_apply]))
    | none =>
      intro r hr
      simp only [Option.map_none, support_bind, Set.mem_iUnion, exists_prop, support_pure,
          Set.mem_singleton_iff] at hr
      obtain ⟨v, _, rfl⟩ := hr
      exact coherent_keyJointInsert s hco x v (Or.inl hc)

theorem onJointHash_randomOracle_projection (q : ι) (s : KeyJointState hs C)
    (heq : s.realCache prims q = s.hash q) :
    Prod.map id (KeyJointState.realCache prims) <$>
        (onJointHash (hs.randomOracle q)).run s =
      ((hs.randomOracle q).run (s.realCache prims)) := by
  cases hc : s.hash q with
  | some v =>
    simp only [onJointHash, StateT.run_mk]
    rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ (heq.trans hc)]
    simp
  | none =>
    simp only [onJointHash, StateT.run_mk]
    rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ (heq.trans hc)]
    simp only [Functor.map_map]
    congr 1
    funext v
    simp only [Prod.map, id_eq]
    rw [realCache_hashInsert]

theorem onJointHash_randomOracle_coherent (q : ι) (s : KeyJointState hs C)
    (hco : s.Coherent prims) (heq : s.realCache prims q = s.hash q) :
    ∀ r ∈ support ((onJointHash (hs.randomOracle q)).run s), r.2.Coherent prims := by
  cases hc : s.hash q with
  | some v =>
    simp only [onJointHash, StateT.run_mk]
    rw [QueryImpl.withCaching_run_some _ hc]
    simpa using hco
  | none =>
    simp only [onJointHash, StateT.run_mk]
    rw [QueryImpl.withCaching_run_none _ hc]
    intro r hr
    simp only [Functor.map_map, support_map, Set.mem_image] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact coherent_hashInsert s hco q v (Or.inl (heq.trans hc))

theorem onJointHash_hashAnswer_projection (q : ι) (s : KeyJointState hs C)
    (heq : s.realCache prims q = s.hash q) :
    Prod.map id (KeyJointState.realCache prims) <$> (onJointHash (prims.hashAnswer q)).run s =
      (prims.hashAnswer q).run (s.realCache prims) := by
  cases hf : prims.fixed q with
  | some u => simp [Dkg.hashAnswer, hf, onJointHash, Prod.map]
  | none =>
    simp only [Dkg.hashAnswer, hf]
    exact onJointHash_randomOracle_projection q s heq

theorem onJointHash_hashAnswer_coherent (q : ι) (s : KeyJointState hs C)
    (hco : s.Coherent prims) (heq : s.realCache prims q = s.hash q) :
    ∀ r ∈ support ((onJointHash (prims.hashAnswer q)).run s), r.2.Coherent prims := by
  cases hf : prims.fixed q with
  | some u => simpa [Dkg.hashAnswer, hf, onJointHash] using hco
  | none =>
    simp only [Dkg.hashAnswer, hf]
    exact onJointHash_randomOracle_coherent q s hco heq

omit [∀ t, SampleableType (hs.Range t)] in
theorem fixed_of_privateCell (s : KeyJointState hs C) {q : ι} {v : hs.Range q}
    (h : s.privateCell prims q = some v) : prims.fixed q = none := by
  by_cases hq : ∃ k, prims.streamCell k = q
  · obtain ⟨k, rfl⟩ := hq
    exact prims.fixed_setupCell _
  · rw [privateCell_of_not prims s hq] at h; cases h

theorem jointHash_true_projection (q : ι) (s : KeyJointState hs C) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointHash prims true q).run s =
      (prims.hashAnswer q).run (s.realCache prims) := by
  cases hh : s.hash q with
  | some v =>
    simp only [jointHash, StateT.run_mk, ite_true, hh]
    exact onJointHash_hashAnswer_projection q s (by simp [KeyJointState.realCache, hh])
  | none =>
    cases hp : s.privateCell prims q with
    | none =>
      simp only [jointHash, StateT.run_mk, ite_true, hh, hp]
      exact onJointHash_hashAnswer_projection q s (by simp [KeyJointState.realCache, hh, hp])
    | some v =>
      have hr : s.realCache prims q = some v := by simp [KeyJointState.realCache, hh, hp]
      simp only [jointHash, StateT.run_mk, ite_true, hh, hp, map_pure, Prod.map, id_eq,
        Dkg.hashAnswer, fixed_of_privateCell s hp]
      rw [QueryImpl.withCaching_run_some _ hr, realCache_hashInsert, cacheQuery_of_cached _ hr]

theorem jointHash_true_coherent (q : ι) (s : KeyJointState hs C) (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointHash prims true q).run s), r.2.Coherent prims := by
  cases hh : s.hash q with
  | some v =>
    simp only [jointHash, StateT.run_mk, ite_true, hh]
    exact onJointHash_hashAnswer_coherent q s hco (by simp [KeyJointState.realCache, hh])
  | none =>
    cases hp : s.privateCell prims q with
    | none =>
      simp only [jointHash, StateT.run_mk, ite_true, hh, hp]
      exact onJointHash_hashAnswer_coherent q s hco (by simp [KeyJointState.realCache, hh, hp])
    | some v =>
      have hr : s.realCache prims q = some v := by simp [KeyJointState.realCache, hh, hp]
      simp only [jointHash, StateT.run_mk, ite_true, hh, hp, support_pure, Set.mem_singleton_iff]
      rintro r rfl
      exact coherent_hashInsert s hco q v (Or.inr hr)

omit [∀ t, SampleableType (hs.Range t)] in
theorem onJointHash_program_projection (x : (ProgramSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) (heq : ∀ t, x.1 = .inl t → s.realCache prims t = s.hash t) :
    Prod.map id (KeyJointState.realCache prims) <$> (onJointHash (prims.programAnswer x)).run s =
      (prims.programAnswer x).run (s.realCache prims) := by
  rcases x with ⟨t | y, u⟩
  · have ht := heq t rfl
    simp only [onJointHash, Primitives.programAnswer, Dkg.programAnswer, StateT.run_mk,
      StateT.run_bind, StateT.run_get, pure_bind, ht]
    split_ifs
    · rfl
    · simp [Prod.map, realCache_hashInsert]
  · simp [onJointHash, Primitives.programAnswer, Prod.map]

omit [∀ t, SampleableType (hs.Range t)] in
theorem onJointHash_program_coherent (x : (ProgramSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) (hco : s.Coherent prims)
    (heq : ∀ t, x.1 = .inl t → s.realCache prims t = s.hash t) :
    ∀ r ∈ support ((onJointHash (prims.programAnswer x)).run s), r.2.Coherent prims := by
  rcases x with ⟨t | y, u⟩
  · have ht := heq t rfl
    simp only [onJointHash, Primitives.programAnswer, Dkg.programAnswer, StateT.run_mk,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with h
    · simpa using hco
    · have hc : s.hash t = none := by simpa using (not_or.mp h).2
      simpa using coherent_hashInsert s hco t u (Or.inl (ht.trans hc))
  · simpa [onJointHash, Primitives.programAnswer] using hco

omit [∀ t, SampleableType (hs.Range t)] in
theorem jointProgram_true_projection (x : (ProgramSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointProgram prims true x).run s =
      (prims.programAnswer x).run (s.realCache prims) := by
  rcases x with ⟨t | y, u⟩
  · cases hp : s.privateCell prims t with
    | none =>
      have hpp : s.privateProgram prims ⟨.inl t, u⟩ = false := by
        unfold KeyJointState.privateProgram
        dsimp only
        rw [Sum.elim_inl, hp]
        rfl
      have heq : s.realCache prims t = s.hash t := by simp [KeyJointState.realCache, hp]
      rw [jointProgram, StateT.run_mk, hpp]
      exact onJointHash_program_projection _ s fun t' ht => by
        obtain rfl : t = t' := Sum.inl.inj ht
        exact heq
    | some w =>
      have hc : (s.realCache prims t).isSome = true := by
        simp [KeyJointState.realCache, hp]
      have hpp : s.privateProgram prims ⟨.inl t, u⟩ = true := by
        unfold KeyJointState.privateProgram
        dsimp only
        rw [Sum.elim_inl, hp]
        rfl
      rw [jointProgram, StateT.run_mk, hpp]
      change Prod.map id (KeyJointState.realCache prims) <$> (pure (false, s) : ProbComp _) = _
      rw [map_pure]
      change _ = (Dkg.programAnswer prims.fixed ⟨t, u⟩).run (s.realCache prims)
      simp only [Dkg.programAnswer, StateT.run_bind, StateT.run_get, pure_bind, hc, or_true,
        ite_true, StateT.run_pure, Prod.map, id_eq]
  · exact onJointHash_program_projection _ s (fun t ht => by cases ht)

omit [∀ t, SampleableType (hs.Range t)] in
theorem jointProgram_true_coherent (x : (ProgramSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointProgram prims true x).run s), r.2.Coherent prims := by
  rcases x with ⟨t | y, u⟩
  · cases hp : s.privateCell prims t with
    | none =>
      have hpp : s.privateProgram prims ⟨.inl t, u⟩ = false := by
        unfold KeyJointState.privateProgram
        dsimp only
        rw [Sum.elim_inl, hp]
        rfl
      have heq : s.realCache prims t = s.hash t := by simp [KeyJointState.realCache, hp]
      rw [jointProgram, StateT.run_mk, hpp]
      exact onJointHash_program_coherent _ s hco fun t' ht => by
        obtain rfl : t = t' := Sum.inl.inj ht
        exact heq
    | some w =>
      have hpp : s.privateProgram prims ⟨.inl t, u⟩ = true := by
        unfold KeyJointState.privateProgram
        dsimp only
        rw [Sum.elim_inl, hp]
        rfl
      rw [jointProgram, StateT.run_mk, hpp]
      intro r hr
      change r ∈ support (pure (false, s) : ProbComp _) at hr
      rw [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact hco
  · exact onJointHash_program_coherent _ s hco (fun t ht => by cases ht)

theorem jointLocal_true_projection (q : (LocalSpec hs C).Domain) (s : KeyJointState hs C) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointLocal prims true q).run s =
      (prims.localAnswer q).run (s.realCache prims) := by
  rcases q with u | q | x
  · simp [jointLocal, Primitives.localAnswer, onJointHash, unifFwdImpl, Functor.map_map,
      Prod.map]
  · exact jointHash_true_projection q s
  · have h := congrArg (fun p => (fun r : hs.Range (prims.streamCell x.1.2) × hs.QueryCache =>
      (prims.aes.eval (prims.decode x.1.2 r.1) x.2, r.2)) <$> p)
      (jointHash_true_projection (prims := prims) (prims.streamCell x.1.2) s)
    simpa [jointLocal, Primitives.localAnswer, Primitives.prgAnswer, bind_pure_comp,
      StateT.run_map, Functor.map_map, Function.comp_def, Prod.map] using h

theorem jointLocal_true_coherent (q : (LocalSpec hs C).Domain) (s : KeyJointState hs C)
    (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointLocal prims true q).run s), r.2.Coherent prims := by
  rcases q with u | q | x
  · simp [jointLocal, onJointHash, unifFwdImpl, Functor.map_map, hco]
  · exact jointHash_true_coherent q s hco
  · intro r hr
    simp only [jointLocal, bind_pure_comp, StateT.run_map, support_map, Set.mem_image] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    exact jointHash_true_coherent (prims.streamCell x.1.2) s hco p hp

theorem jointKeyWorldCore_true_projection (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) (hco : s.Coherent prims) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointKeyWorldCore prims D true q).run s =
      (prims.worldAnswer q).run (s.realCache prims) := by
  rcases q with ((u | q | x) | p) | (u | q | x)
  · exact jointLocal_true_projection (.inl u) s
  · exact jointLocal_true_projection (.inr (.inl q)) s
  · exact jointLocal_true_projection (.inr (.inr x)) s
  · exact jointProgram_true_projection p s
  · exact jointLocal_true_projection (.inl u) s
  · exact jointLocal_true_projection (.inr (.inl q)) s
  · by_cases hh : Hidden D x.1.1
    · simp only [jointKeyWorldCore, ite_eq_left hh, bind_pure_comp, StateT.run_map,
        Functor.map_map]
      have h := congrArg (fun p => (fun r : Seed × hs.QueryCache =>
          (prims.aes.eval (aesKey r.1) x.2, r.2)) <$> p)
        (jointHidden_true_projection x.1 s hco)
      simpa [Primitives.localAnswer, Primitives.prgAnswer, Dkg.hashAnswer, prims.fixed_setupCell,
        bind_pure_comp, StateT.run_map, Functor.map_map, Function.comp_def, Prod.map,
        aesKey, Primitives.decode, halfOf] using h
    · simp only [jointKeyWorldCore, ite_eq_right hh]
      exact jointLocal_true_projection (.inr (.inr x)) s

theorem jointKeyWorldCore_true_coherent (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointKeyWorldCore prims D true q).run s), r.2.Coherent prims := by
  rcases q with ((u | q | x) | p) | (u | q | x)
  · exact jointLocal_true_coherent (.inl u) s hco
  · exact jointLocal_true_coherent (.inr (.inl q)) s hco
  · exact jointLocal_true_coherent (.inr (.inr x)) s hco
  · exact jointProgram_true_coherent p s hco
  · exact jointLocal_true_coherent (.inl u) s hco
  · exact jointLocal_true_coherent (.inr (.inl q)) s hco
  · by_cases hh : Hidden D x.1.1
    · intro r hr
      simp only [jointKeyWorldCore, ite_eq_left hh, bind_pure_comp, StateT.run_map, support_map,
          Set.mem_image] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      exact jointHidden_true_coherent x.1 s hco p hp
    · simp only [jointKeyWorldCore, ite_eq_right hh]
      exact jointLocal_true_coherent (.inr (.inr x)) s hco

theorem jointKeyWorld_true_query_projection (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) (hco : s.Coherent prims) :
    Prod.map id (KeyJointState.realCache prims) <$> (jointKeyWorld prims D true q).run s =
      (prims.worldAnswer q).run (s.realCache prims) := by
  rw [← jointKeyWorldCore_true_projection D q s hco]
  simp only [jointKeyWorld, StateT.run_mk, Functor.map_map]
  rfl

theorem jointKeyWorld_true_coherent (D : C.Coalition)
    (q : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C) (hco : s.Coherent prims) :
    ∀ r ∈ support ((jointKeyWorld prims D true q).run s), r.2.Coherent prims := by
  intro r hr
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact jointKeyWorldCore_true_coherent D q s hco p hp

/-- Merging the public and private caches gives exactly the real world, including after bad. -/
theorem jointKeyWorld_true_projection (D : C.Coalition) {α : Type}
    (game : OracleComp (WorldSpec (RoSpec hs C)) α) (s : KeyJointState hs C)
    (hco : s.Coherent prims) :
    (simulateQ (jointKeyWorld prims D true) game).run' s =
      (simulateQ (prims.worldAnswer) game).run' (s.realCache prims) :=
  run'_simulateQ_eq_of_query_map_eq_inv' _ _ (KeyJointState.Coherent prims)
    (KeyJointState.realCache prims) (jointKeyWorld_true_coherent D)
    (jointKeyWorld_true_query_projection D) game s hco

end ThresholdLeanXmssSecurity
end KeyRealProjection

section KeyWorldBound
namespace ThresholdLeanXmssSecurity
attribute [local instance] Classical.propDecidable
variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- No hash queries, no used private keys, and no bad event at the start. -/
def keyJointInitial : KeyJointState hs C := ⟨∅, ∅, fun _ => none, false⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keyJointInitial_coherent (prims : Primitives hs C) :
    (keyJointInitial (hs := hs) (C := C)).Coherent prims := by
  simp [KeyJointState.Coherent, keyJointInitial, KeyJointState.privateHash]

theorem jointKeyWorld_true_accepts (prims : Primitives hs C) (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    (Pr{let z ← (simulateQ (jointKeyWorld prims D true) game).run' keyJointInitial}[z =
        true]).toReal =
      prims.accepts game := by
  rw [jointKeyWorld_true_projection D game keyJointInitial (keyJointInitial_coherent prims)]
  have hi : (keyJointInitial (hs := hs) (C := C)).realCache prims = ∅ := by
    refine QueryCache.ext fun q => ?_
    simp [KeyJointState.realCache, keyJointInitial, KeyJointState.privateCell,
      KeyJointState.privateHash]
  rw [hi, ← Primitives.fst_map_runWorld prims game]
  simp [Primitives.accepts]

theorem jointKeyWorld_false_probability (prims : Primitives hs C) (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    Pr{let z ← (simulateQ (jointKeyWorld prims D false) game).run' keyJointInitial}[z = true] =
      Pr{let z ← ($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun keys =>
        (simulateQ (keyWorld prims D keys) game).run' ∅}[z = true] := by
  have h := jointKeyWorld_false_projection prims D game (keyJointInitial (hs := hs) (C := C))
  have he : keyJointIdealProjection (keyJointInitial (hs := hs) (C := C)) = (∅, ∅) := rfl
  rw [he] at h
  exact (h.prEvent_eq (· = true)).trans (keyTableLazy prims D game).symm

/-- The monitored stream-key bad event in the original real world. -/
def probBad_streamKey (prims : Primitives hs C) (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let r ← (simulateQ (jointKeyWorld prims D true) game).run keyJointInitial}[r.2.bad =
      true]).toReal

/-- The same bad-event probability can be bounded in the independent-key world. -/
theorem probBad_streamKey_eq_ideal (prims : Primitives hs C) (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    probBad_streamKey prims D game =
      (Pr{let r ← (simulateQ (jointKeyWorld prims D false) game).run keyJointInitial}[r.2.bad =
          true]).toReal := by
  unfold probBad_streamKey
  congr 1
  refine simulateQ_probBad_eq _ _ (fun s => s.bad = true) ?_ ?_ ?_ game keyJointInitial
  · exact fun q s r hr => jointKeyWorld_good prims D q s r hr
  · intro q s hs r hr
    rw [jointKeyWorld_bad prims D true q s r hr, hs]
    rfl
  · intro q s hs r hr
    rw [jointKeyWorld_bad prims D false q s r hr, hs]
    rfl

/-- Replacing the real hidden keys by independently sampled AES keys costs at most the single
stream-key bad event. -/
theorem keyWorld_coupling (prims : Primitives hs C) (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    |prims.accepts game -
      (Pr{let z ← ($ᵗ (KeyName C × Seed → BitVec 128)) >>= fun keys =>
        (simulateQ (keyWorld prims D keys) game).run' ∅}[z = true]).toReal| ≤ probBad_streamKey
            prims D game := by
  let : MeasurableSpace Bool := ⊤
  have h := (abs_prEvent_toReal_sub_le_measureTVDist
      ((simulateQ (jointKeyWorld prims D true) game).run' keyJointInitial)
      ((simulateQ (jointKeyWorld prims D false) game).run' keyJointInitial)
          (· = true) measurable_from_top).trans
    (jointKeyWorld_coupling prims D game keyJointInitial)
  rw [jointKeyWorld_true_accepts, jointKeyWorld_false_probability] at h
  exact h

end ThresholdLeanXmssSecurity
end KeyWorldBound
