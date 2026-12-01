module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.JointSetup
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops

/-!
# A call of the monitor commutes in `jointKeyWorld`

A call of the monitor is a free call of `H` off the setup cells. In `jointKeyWorld prims D false`
it reads and writes one hash cell that is no stream key, so it commutes with each call that is no
programming call. It keeps `privateView`, the part of the state that `UsedHit` reads.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

open UsedHit (HashForm jointKeyWorld_hashForm jointLocal_false_eq)
open GameCount (MonitorCall)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- The part of the state of `jointKeyWorld` that `UsedHit` reads.
It is the private answers, the names of the used keys and the cells of the stream keys. -/
def privateView (s : KeyJointState hs C) :
    FullKeyCache C × (Seed → Option (KeyName C)) × ((k : Seed) → Option (hs.Range
        (prims.streamCell k))) :=
  (s.keys, s.used, fun k => s.hash (prims.streamCell k))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem usedHit_iff_view {s s' : KeyJointState hs C} (h : privateView prims s = privateView prims
    s') :
    UsedHit prims D s ↔ UsedHit prims D s' := by
  simp only [privateView, Prod.mk.injEq] at h
  obtain ⟨hk, hu, hh⟩ := h
  have hh' : ∀ k, s.hash (prims.streamCell k) = s'.hash (prims.streamCell k) := fun k => congrFun
      hh k
  simp only [UsedHit, hk, hu, hh']

/-- A counted answer of `jointKeyWorld` is its local answer on the hash cache. -/
theorem jointKeyWorld_hashForm_counted (t : (LocalSpec hs C).Domain) :
    HashForm (jointKeyWorld prims D false (.inl (.inl t))) (prims.localAnswer t)
      (keyJointRisk prims D (.inl (.inl t))) := by
  intro s
  have hcore : (jointKeyWorldCore prims D false (.inl (.inl t))).run s =
      (onJointHash (prims.localAnswer t)).run s := by
    rw [← jointLocal_false_eq]
    rfl
  simp only [jointKeyWorld, StateT.run_mk, hcore, onJointHash, Functor.map_map]
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
/-- The risk of a call reads no cell of the hash cache besides the cells of the stream keys, and not
the flag. -/
theorem keyJointRisk_hash (t : (WorldSpec (RoSpec hs C)).Domain) (s : KeyJointState hs C)
    (c : hs.QueryCache) (b : Bool) (hc : ∀ k, c (prims.streamCell k) = s.hash
        (prims.streamCell k)) :
    keyJointRisk prims D t { s with hash := c, bad := b } = keyJointRisk prims D t s := by
  rcases t with ((u | q | x) | ⟨q | q, v⟩) | (u | q | x)
  all_goals first
    | rfl
    | simp only [keyJointRisk, hc]

/-- A call of `H` off the setup cells keeps each cell of a stream key. -/
theorem hashAnswer_streamKey {t : ι} (ht : ∀ q, prims.setupCell q ≠ t) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer t).run c), ∀ k,
      z.2 (prims.streamCell k) = c (prims.streamCell k) := by
  classical
  intro z hz k
  have hne : prims.streamCell k ≠ t := ht _
  by_cases hf : IsFixed prims t
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hf
    rw [hashAnswer_of_isFixed prims hu] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · rw [hashAnswer_of_not_isFixed prims hf] at hz
    exact (randomOracle_support t c z hz).2.2 _ hne

/-- The monitor call as an answer on the hash cache with no risk. -/
theorem jointKeyWorld_monitor_run {t : ι} (ht : ∀ q, prims.setupCell q ≠ t)
    (s : KeyJointState hs C) :
    (jointKeyWorld prims D false (.inr (.inr (.inl t)))).run s =
      (fun z => (z.1, { s with hash := z.2 })) <$> (prims.hashAnswer t).run s.hash := by
  rw [jointKeyWorld_hashForm prims D (.inr (.inl t)) (fun ⟨x, e, _⟩ => by simp at e) s]
  have hr : keyJointRisk prims D (.inr (.inr (.inl t))) s = false :=
    usedCell_of_not prims s fun ⟨k, hk⟩ => ht _ hk
  rw [hr, Bool.or_false]
  rfl

/-- A call of the monitor keeps `privateView`. -/
theorem jointKeyWorld_monitorView (t : (WorldSpec (RoSpec hs C)).Domain) (ht : MonitorCall prims t)
    (s : KeyJointState hs C) :
    ∀ r ∈ support ((jointKeyWorld prims D false t).run s), privateView prims r.2 = privateView
        prims s := by
  rcases t with (_ | _) | (_ | q | _)
  all_goals try exact (ht : False).elim
  have hq : ∀ q', prims.setupCell q' ≠ q := ht
  intro r hr
  rw [jointKeyWorld_monitor_run prims D hq, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  simp only [privateView]
  congr 2
  funext k
  exact hashAnswer_streamKey prims hq s.hash z hz k

/-- A call of the monitor commutes with an answer on the hash cache whose risk reads no cell of the
hash cache besides the cells of the stream keys. -/
theorem commutes_monitor_hashForm {t : ι} (ht : ∀ q, prims.setupCell q ≠ t) {β : Type}
    {y : StateT (KeyJointState hs C) ProbComp β} {m : StateT hs.QueryCache ProbComp β}
    {g : KeyJointState hs C → Bool} (hy : HashForm y m g) (hm : IsAtom m)
    (hg : ∀ s c, (∀ k, c (prims.streamCell k) = s.hash (prims.streamCell k)) →
      g { s with hash := c } = g s) :
    Commutes (jointKeyWorld prims D false (.inr (.inr (.inl t)))) y := by
  unfold HashForm at hy
  intro s
  have key := (commutes_of_isAtom (isAtom_hashAnswer prims t) hm s.hash).map
    (fun p : (hs.Range t × β) × hs.QueryCache =>
      (p.1, ({ s with hash := p.2, bad := s.bad || g s } : KeyJointState hs C)))
  simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure] at key
  simp only [StateT.run_bind, StateT.run_pure, jointKeyWorld_monitor_run prims D ht, hy,
    bind_map_left]
  refine EvalDistEq.trans ?_ (key.trans ?_)
  · refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    rw [hg s z.2 (hashAnswer_streamKey prims ht s.hash z hz)]
  · exact EvalDistEq.rfl

/-- The draw of a hidden answer on the private answers and the names of the used keys. -/
def hiddenDraw (x : KeyName C × Seed) (keys : FullKeyCache C)
    (used : Seed → Option (KeyName C)) :
    ProbComp (Seed × FullKeyCache C × (Seed → Option (KeyName C))) :=
  match keys x with
  | some v => pure (v, keys, used)
  | none => (fun v => (v, keys.cacheQuery x v,
      if (used x.2).isSome then used else Function.update used x.2 (some x.1))) <$>
        freshKey prims x.2

omit [DecidableEq ι] in
theorem jointHidden_run (x : KeyName C × Seed) (s : KeyJointState hs C) :
    (jointHidden prims false x).run s =
      (fun r => (r.1, { s with keys := r.2.1, used := r.2.2 })) <$>
        hiddenDraw prims x s.keys s.used := by
  simp only [jointHidden, StateT.run_mk, hiddenDraw]
  rcases s.keys x with _ | v
  · simp [map_eq_bind_pure_comp]
  · simp

/-- A hidden call of `PRG` on the free copy is a draw on the private answers. -/
theorem jointKeyWorld_hidden_run (x : PrgInput C) (hx : Hidden D x.1.1) (s : KeyJointState hs C) :
    (jointKeyWorld prims D false (.inr (.inr (.inr x)))).run s =
      (fun r => (prims.aes.eval (aesKey r.1) x.2,
        ({ s with
            keys := r.2.1
            used := r.2.2
            bad := s.bad || keyJointRisk prims D (.inr (.inr (.inr x))) s } :
          KeyJointState hs C))) <$> hiddenDraw prims x.1 s.keys s.used := by
  simp only [jointKeyWorld, StateT.run_mk, jointKeyWorldCore, hx, ite_true, StateT.run_bind,
    jointHidden_run, StateT.run_pure, bind_map_left, map_bind, map_pure]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- A call of the monitor commutes with a hidden call of `PRG` on the free copy. -/
theorem commutes_monitor_hidden {t : ι} (ht : ∀ q, prims.setupCell q ≠ t) (x : PrgInput C)
    (hx : Hidden D x.1.1) :
    Commutes (jointKeyWorld prims D false (.inr (.inr (.inl t))))
      (jointKeyWorld prims D false (.inr (.inr (.inr x)))) := by
  intro s
  simp only [StateT.run_bind, StateT.run_pure, jointKeyWorld_monitor_run prims D ht,
    jointKeyWorld_hidden_run prims D x hx, bind_map_left]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _)
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hr := keyJointRisk_hash prims D (.inr (.inr (.inr x))) s z.2 s.bad
    (hashAnswer_streamKey prims ht s.hash z hz)
  rw [hr]

/-- A call of the monitor commutes in `jointKeyWorld prims D false` with each call that is no
programming call. -/
theorem jointKeyWorld_monitorCommute (t t' : (WorldSpec (RoSpec hs C)).Domain)
    (ht : MonitorCall prims t) (ht' : ¬ WorldProgramQuery t') :
    Commutes (jointKeyWorld prims D false t) (jointKeyWorld prims D false t') := by
  rcases t with (_ | _) | (_ | q | _)
  all_goals try exact (ht : False).elim
  have hq : ∀ q', prims.setupCell q' ≠ q := ht
  have hg : ∀ t'' : (WorldSpec (RoSpec hs C)).Domain, ∀ (s : KeyJointState hs C)
      (c : hs.QueryCache), (∀ k, c (prims.streamCell k) = s.hash (prims.streamCell k)) →
        keyJointRisk prims D t'' { s with hash := c } = keyJointRisk prims D t'' s :=
    fun t'' s c hc => keyJointRisk_hash prims D t'' s c s.bad hc
  rcases t' with ((u | q' | x) | p) | (u | q' | x)
  · exact commutes_monitor_hashForm prims D hq (jointKeyWorld_hashForm_counted prims D _)
      (isAtom_localAnswer prims _) (hg _)
  · exact commutes_monitor_hashForm prims D hq (jointKeyWorld_hashForm_counted prims D _)
      (isAtom_localAnswer prims _) (hg _)
  · exact commutes_monitor_hashForm prims D hq (jointKeyWorld_hashForm_counted prims D _)
      (isAtom_localAnswer prims _) (hg _)
  · exact absurd trivial ht'
  · exact commutes_monitor_hashForm prims D hq
      (jointKeyWorld_hashForm prims D _ (fun ⟨_, e, _⟩ => by simp at e))
      (isAtom_localAnswer prims _) (hg _)
  · exact commutes_monitor_hashForm prims D hq
      (jointKeyWorld_hashForm prims D _ (fun ⟨_, e, _⟩ => by simp at e))
      (isAtom_localAnswer prims _) (hg _)
  · by_cases hx : Hidden D x.1.1
    · exact commutes_monitor_hidden prims D hq x hx
    · exact commutes_monitor_hashForm prims D hq (jointKeyWorld_hashForm prims D _
        (fun ⟨_, e, h⟩ => by
          simp only [Sum.inr.injEq] at e
          exact hx (e ▸ h)))
        (isAtom_localAnswer prims _) (hg _)

end ThresholdLeanXmssSecurity.DkgSecurityProof
