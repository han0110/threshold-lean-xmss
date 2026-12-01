module

public import ThresholdLeanXmssDkg.Proofs.SeedGen.PrssRand
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenSecurity

/-!
# The real PRSS streams with hidden keys

`streamWorld` answers each free stream call under a hidden name from a lazy uniform table.
A computation with no such call runs in `streamWorld` as in `worldAnswer`.
The stream-key event of each game is bounded by `UsedHit` at the end of the ideal joint world.
`KeysAgree` and `PairKeysAgree` state that two honest operators hold the same key of each common
term and of their pair, and dealt keys agree in this sense.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

/-! ## Free stream calls -/

section Predicate

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-- A free stream call under a hidden name. -/
def FreeHiddenStream (D : C.Coalition) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr (.inr (.inr x)) => Hidden D x.1.1
  | _ => False

/-- A free call that reads the hash cell of a stream key, namely a free hash of a stream key or a
free `PRG` call. -/
def FreeStreamKey (prims : Primitives hs C) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr (.inr (.inl t)) => ∃ k, prims.streamCell k = t
  | .inr (.inr (.inr _)) => True
  | _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A free stream call under a hidden name reads the hash cell of a stream key. -/
theorem freeStreamKey_of_freeHiddenStream (prims : Primitives hs C) (D : C.Coalition)
    (t : (WorldSpec (RoSpec hs C)).Domain) (h : FreeHiddenStream D t) : FreeStreamKey prims t := by
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals first | exact h.elim | trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The steps of the adversary and of the distinguisher are on the counted copy.
So they make no free call, for each computation. -/
theorem isQueryBoundP_adversary_noStreamKey (prims : Primitives hs C) {β : Type}
    (oa : OracleComp (LocalSpec hs C) β) (n : ℕ) :
    IsQueryBoundP (worldRoles.adversary oa) (FreeStreamKey prims) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    have e : worldRoles.adversary (liftM (OracleSpec.query t) >>= k) =
        worldRoles.adversary (OracleComp.lift (OracleSpec.query t)) >>= fun u =>
            worldRoles.adversary (k u) := by
      simp only [worldRoles, counted]
      exact simulateQ_bind _ _ _
    rw [e, adversary_query]
    exact ⟨Or.inl not_false, fun u => ih u _⟩

end Predicate

/-! ## The stream world on a computation with no hidden call -/

section Bridge

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

theorem streamWorld_apply_of_not (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ FreeHiddenStream D t) :
    streamWorld prims D t = onHash (prims.worldAnswer t) := by
  rcases t with ((u | q | x) | p) | (u | q | x)
  all_goals try rfl
  simp only [FreeHiddenStream] at ht
  simp only [streamWorld, ht, ↓reduceIte]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem onHash_run {α : Type} (m : StateT hs.QueryCache ProbComp α) (h : hs.QueryCache)
    (hc : HiddenCache C) :
    (onHash m).run (h, hc) = (fun r => (r.1, (r.2, hc))) <$> m.run h := rfl

/-- A computation with no free stream call under a hidden name runs in the stream world as in the
ordinary world, and the hidden table does not change. -/
theorem streamWorld_run_of_noHidden {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (hoa : IsQueryBoundP oa (FreeHiddenStream D) 0) (h : hs.QueryCache) (hc : HiddenCache C) :
    (simulateQ (streamWorld prims D) oa).run (h, hc) =
      (fun r => (r.1, (r.2, hc))) <$> (simulateQ (prims.worldAnswer) oa).run h := by
  induction oa using OracleComp.inductionOn generalizing h with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬ FreeHiddenStream D t := by
      rcases hoa.1 with h' | h'
      · exact h'
      · exact absurd h' (lt_irrefl 0)
    have hk : ∀ u, IsQueryBoundP (k u) (FreeHiddenStream D) 0 := fun u => by
      simpa only [ht, ↓reduceIte] using hoa.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, streamWorld_apply_of_not prims D t ht, onHash_run, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 (hk r.1) r.2

end Bridge

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-! ## The frame of a phase -/

section Frame

variable {κ : Type} {G : OracleSpec κ} {α : Type}

/-- A local call of an operator program that is a free call in `Q` on the world. -/
def PartyFree (Q : (WorldSpec (RoSpec hs C)).Domain → Prop) : (PartySpec
    (RoSpec hs C) C E G).Domain → Prop
  | .inl (.inl t) => Q (.inr t)
  | _ => False

/-- The rest of a stopped program makes no local call in `Q`. -/
def StepFree (Q : (WorldSpec (RoSpec hs C)).Domain → Prop) : Step (RoSpec hs C) C E G α → Prop
  | .done _ => True
  | .wait _ k => ∀ inbox, IsQueryBoundP (k inbox) (PartyFree (E := E) (G := G) Q) 0
  | .call _ k => ∀ out, IsQueryBoundP (k out) (PartyFree (E := E) (G := G) Q) 0

/-- If a continuation makes no call in `Q` on each value in `S`, then `oa` with that continuation
makes no call in `Q`. -/
def BindFree (Q : (WorldSpec (RoSpec hs C)).Domain → Prop) {β : Type} (S : β → Prop)
    (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    Prop :=
  ∀ (γ : Type) (k : β → OracleComp (WorldSpec (RoSpec hs C)) γ), (∀ b, S b → IsQueryBoundP
      (k b) Q 0) →
    IsQueryBoundP (oa >>= k) Q 0

variable (Q : (WorldSpec (RoSpec hs C)).Domain → Prop) (hQ : ∀ t, ¬ Q (.inl (.inl t)))

include hQ in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The steps of the adversary are on the counted copy. -/
theorem isQueryBoundP_adversary_free {β : Type} (oa : OracleComp (LocalSpec hs C) β) :
    IsQueryBoundP (worldRoles.adversary oa) Q 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    have hq : (liftM (OracleSpec.query t) : OracleComp (LocalSpec hs C) _) = OracleComp.lift
        (OracleSpec.query t) := rfl
    rw [hq, adversary_bind, adversary_query, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hQ t), fun u => by simpa only [hQ t, ite_false] using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bindFree_pure {β : Type} (S : β → Prop) (b : β) (hb : S b) : BindFree Q S (pure b) :=
  fun _ k hk => by rw [pure_bind]; exact hk b hb

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Advancing a program on the free copy keeps the bound of its rest. -/
theorem bindFree_free_advance (oa : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α))
    (h : IsQueryBoundP oa (PartyFree (E := E) (G := G) Q) 0) :
    BindFree Q (StepFree (E := E) (G := G) Q) (free (advance oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro γ k hk
    rw [advance_pure, free_pure, pure_bind]
    exact hk _ trivial
  | query_bind t f ih =>
    intro γ k hk
    rw [isQueryBoundP_query_bind_iff] at h
    rcases t with (q | outbox) | input
    · have hq : ¬ Q (.inr q) := h.1.resolve_right (lt_irrefl 0)
      have e : free (advance (liftM (OracleSpec.query (Sum.inl (Sum.inl q))) >>= f)) =
          (liftM ((WorldSpec (RoSpec hs C)).query (.inr q)) : OracleComp (WorldSpec
              (RoSpec hs C)) _) >>= fun u => free (advance (f u)) := by
        rw [show (liftM (OracleSpec.query (Sum.inl (Sum.inl q))) : OracleComp (PartySpec
            (RoSpec hs C) C E G) _) =
          OracleComp.lift (OracleSpec.query (spec := PartySpec (RoSpec hs C) C E G) (Sum.inl
              (Sum.inl q))) from rfl,
          advance_query_bind, free_bind]
        rfl
      rw [e, bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl hq, fun u => by
        simpa only [hq, ite_false] using
          ih u (by simpa only [PartyFree, hq, ite_false] using h.2 u) _ k hk⟩
    · change IsQueryBoundP (free (pure (Step.wait outbox f)) >>= k) Q 0
      rw [free_pure, pure_bind]
      exact hk _ fun inbox => by simpa only [Nat.zero_sub, ite_self] using h.2 inbox
    · change IsQueryBoundP (free (pure (Step.call input f)) >>= k) Q 0
      rw [free_pure, pure_bind]
      exact hk _ fun out => by simpa only [Nat.zero_sub, ite_self] using h.2 out

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bindFree_sequenceFin {β : Type} (S : β → Prop) : ∀ {N : ℕ} (ms : Fin N → OracleComp
    (WorldSpec (RoSpec hs C)) β),
    (∀ i, BindFree Q S (ms i)) → BindFree Q (fun bs => ∀ i, S (bs i))
        (OverPermutation.sequenceFin ms)
  | 0, ms, _ => by
    intro γ k hk
    simp only [OverPermutation.sequenceFin, pure_bind]
    exact hk _ fun i => Fin.elim0 i
  | N + 1, ms, h => by
    intro γ k hk
    simp only [OverPermutation.sequenceFin, bind_assoc, pure_bind]
    exact h 0 _ _ fun b0 hb0 => bindFree_sequenceFin S (fun i : Fin N => ms i.succ)
        (fun i => h i.succ) _ _
      fun bs hbs => hk _ fun i => Fin.cases hb0 hbs i

variable {L R O : Type} (D : C.Coalition) (A : HybridAdversary (RoSpec hs C) C E L R)
    (F : Functionality (RoSpec hs C) C PEmpty O L R)

include hQ in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bindFree_stepRound (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E
    (CallSpec PEmpty O) α)
    (h : ∀ j, StepFree Q (steps j)) :
    BindFree Q (fun r => ∀ j, StepFree Q (r.2.1 j)) (hybridStepRound worldRoles D A F state
        steps) := by
  intro γ k hk
  have hcall : ¬ ((∃ i, i ∉ D.1 ∧ (steps i).callInput.isSome) ∧
      ∀ i, i ∉ D.1 → (steps i).callInput.isSome ∨ (steps i).isDone) := by
    rintro ⟨⟨i, -, hi⟩, -⟩
    cases hs : steps i with
    | done out => simp [hs, Step.callInput] at hi
    | wait out resume => simp [hs, Step.callInput] at hi
    | call input resume => exact input.elim
  unfold hybridStepRound
  rw [ite_eq_right hcall]
  simp only [bind_assoc]
  refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_adversary_free Q hQ _) fun result => ?_
  refine bindFree_sequenceFin Q (StepFree Q) _ (fun j => ?_) _ _ fun sts hsts => by
    rw [pure_bind]
    exact hk _ hsts
  have hj := h j
  split
  · exact bindFree_pure Q (StepFree Q) (Step.done _) trivial
  · rename_i resume hs
    rw [hs] at hj
    by_cases hD : j ∈ D.1
    · rw [ite_eq_left hD]
      exact bindFree_pure Q (StepFree Q) (Step.done _) trivial
    · rw [ite_eq_right hD, worldRoles_honest]
      exact bindFree_free_advance Q _ (hj _)
  · exact bindFree_pure Q (StepFree Q) (Step.done _) trivial

include hQ in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem executeRounds_free : ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step
    (RoSpec hs C) C E (CallSpec PEmpty O) α),
    (∀ j, StepFree Q (steps j)) → IsQueryBoundP (hybridExecuteRounds worldRoles D A F fuel state
        steps) Q 0
  | 0, _, _, _ => isQueryBoundP_pure _ _ _
  | fuel + 1, state, steps, h => by
    unfold hybridExecuteRounds
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact bindFree_stepRound Q hQ D A F state steps h _ _ fun ⟨st, sts, _⟩ hr =>
        executeRounds_free fuel st sts hr

include hQ in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase on the real network makes no free call in `Q`, when no honest program makes a local call
in `Q`. -/
theorem executePhase_free (fuel : ℕ) (state : A.State) (program : C.Party → PartyM
    (RoSpec hs C) C E (CallSpec PEmpty O) α)
    (hp : ∀ i, i ∉ D.1 → IsQueryBoundP (program i).run (PartyFree (E := E)
        (G := CallSpec PEmpty O) Q) 0) :
    IsQueryBoundP (hybridExecutePhase worldRoles D A F fuel state program) Q 0 := by
  unfold hybridExecutePhase startSteps
  refine bindFree_sequenceFin Q (StepFree Q) _ (fun i => ?_) _ _ fun sts hsts =>
    executeRounds_free Q hQ D A F fuel state sts hsts
  by_cases hi : i ∈ D.1
  · rw [ite_eq_left hi]
    exact bindFree_pure Q (StepFree Q) (Step.done _) trivial
  · rw [ite_eq_right hi, worldRoles_honest]
    exact bindFree_free_advance Q _ (hp i hi)

end Frame

/-! ## The program of the PRSS setup -/

section Program

variable {κ : Type} {G : OracleSpec κ}

section Closure

variable (p : (PartySpec (RoSpec hs C) C E G).Domain → Prop)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_partyBind {β γ : Type} (x : PartyM (RoSpec hs C) C E G β) (f : β → PartyM
    (RoSpec hs C) C E G γ)
    (hx : IsQueryBoundP x.run p 0) (hf : ∀ b, IsQueryBoundP (f b).run p 0) :
    IsQueryBoundP (x >>= f).run p 0 := by
  rw [OptionT.run_bind, Option.elimM]
  refine isQueryBoundP_bind_zero _ _ hx fun o => ?_
  cases o with
  | none => exact isQueryBoundP_pure _ _ _
  | some b => exact hf b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_partyPure {β : Type} (b : β) : IsQueryBoundP (pure b : PartyM
    (RoSpec hs C) C E G β).run p 0 := by
  rw [OptionT.run_pure]
  exact isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_require (condition : Prop) :
    IsQueryBoundP (require condition : PartyM (RoSpec hs C) C E G Unit).run p 0 := by
  unfold require
  split_ifs
  · exact isQueryBoundP_partyPure p ()
  · exact isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_exchange (hp : ∀ outbox, ¬ p (.inl (.inr outbox))) (outbox : Mail C E) :
    IsQueryBoundP (exchange outbox : PartyM (RoSpec hs C) C E G (Mail C E)).run p 0 := by
  unfold exchange
  refine isQueryBoundP_partyBind p _ _ ?_ fun inbox => ?_
  · rw [OptionT.run_lift]
    exact ⟨Or.inl (hp outbox), fun _ => trivial⟩
  · split_ifs
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_partyPure p inbox

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem isQueryBoundP_localStep {β : Type} (oa : OracleComp (LocalSpec hs C) β)
    (h : IsQueryBoundP oa (fun t => p (.inl (.inl t))) 0) :
    IsQueryBoundP (localStep oa : PartyM (RoSpec hs C) C E G β).run p 0 := by
  unfold localStep
  rw [OptionT.run_lift]
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind]
    refine isQueryBoundP_bind_zero _ _ ?_ fun u =>
      ih u (by simpa only [Nat.zero_sub, ite_self] using h.2 u)
    rcases t with n | x | x <;> exact ⟨h.1, fun _ => trivial⟩

end Closure

theorem isQueryBoundP_mapM_zero {κ β : Type} {S : OracleSpec κ} (r : κ → Prop) {δ : Type}
    (f : δ → OracleComp S β)
    (l : List δ) (h : ∀ x ∈ l, IsQueryBoundP (f x) r 0) : IsQueryBoundP (l.mapM f) r 0 := by
  simpa using queryBound_mapM r f 0 l h

end Program

end ThresholdLeanXmssSecurity

end

noncomputable section

set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

section Invariant

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The final state of the ideal joint world shows the stream-key event.
A used key has its stream key in the cache, or one key has a private answer under two hidden
names. -/
def UsedHit (D : C.Coalition) (s : KeyJointState hs C) : Prop :=
  (∃ k n, s.used k = some n ∧ s.hash (prims.streamCell k) ≠ none) ∨
    ∃ n n' k, Hidden D n ∧ Hidden D n' ∧ n ≠ n' ∧ s.keys (n, k) ≠ none ∧ s.keys (n', k) ≠ none

/-- Each used key has a private answer under its hidden name, and a raised flag comes with
`UsedHit`. -/
def FreeInv (D : C.Coalition) (s : KeyJointState hs C) : Prop :=
  (∀ k n, s.used k = some n → Hidden D n ∧ s.keys (n, k) ≠ none) ∧
    (s.bad = true → UsedHit prims D s)

/-- The state `s'` keeps every entry of `s`. -/
def Extends (s s' : KeyJointState hs C) : Prop :=
  s.hash ≤ s'.hash ∧ (∀ x, s.keys x ≠ none → s'.keys x ≠ none) ∧
    ∀ k n, s.used k = some n → s'.used k = some n

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Extends.refl (s : KeyJointState hs C) : Extends s s :=
  ⟨le_rfl, fun _ h => h, fun _ _ h => h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Extends.trans {s s' s'' : KeyJointState hs C} (h : Extends s s')
    (h' : Extends s' s'') : Extends s s'' :=
  ⟨h.1.trans h'.1, fun x hx => h'.2.1 x (h.2.1 x hx), fun k n hk => h'.2.2 k n (h.2.2 k n hk)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cache_ne_none_of_le {h h' : hs.QueryCache} (hle : h ≤ h') {q : ι}
    (hq : h q ≠ none) : h' q ≠ none := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hq
  rw [hle hu]
  exact Option.some_ne_none u

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem UsedHit.mono {D : C.Coalition} {s s' : KeyJointState hs C}
    (h : Extends s s') : UsedHit prims D s → UsedHit prims D s' := by
  rintro (⟨k, n, hn, hc⟩ | ⟨n, n', k, hn, hn', hne, hk, hk'⟩)
  · exact Or.inl ⟨k, n, h.2.2 k n hn, cache_ne_none_of_le h.1 hc⟩
  · exact Or.inr ⟨n, n', k, hn, hn', hne, h.2.1 _ hk, h.2.1 _ hk'⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step that only grows the public cache keeps the invariant, when its risk comes with
`UsedHit`. -/
theorem freeInv_of_hash {D : C.Coalition} {s : KeyJointState hs C} (hinv : FreeInv prims D s)
    (h' : hs.QueryCache) (hle : s.hash ≤ h') (b : Bool)
    (hb : b = true → ∃ k n, s.used k = some n ∧ h' (prims.streamCell k) ≠ none) :
    FreeInv prims D { s with hash := h', bad := s.bad || b } ∧ Extends s
        { s with hash := h', bad := s.bad || b } := by
  have he : Extends s { s with hash := h', bad := s.bad || b } :=
    ⟨hle, fun _ h => h, fun _ _ h => h⟩
  refine ⟨⟨hinv.1, fun hbad => ?_⟩, he⟩
  simp only [Bool.or_eq_true] at hbad
  rcases hbad with h | h
  · exact UsedHit.mono prims he (hinv.2 h)
  · obtain ⟨k, n, hn, hc⟩ := hb h
    exact Or.inl ⟨k, n, hn, hc⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem used_of_isSome {s : KeyJointState hs C} {k : Seed} (hk : (s.used k).isSome = true) :
    ∃ n, s.used k = some n :=
  Option.isSome_iff_exists.mp hk

omit [∀ t, SampleableType (hs.Range t)] in
/-- A cell whose key has a first owner is the stream-key cell of that key. -/
theorem exists_of_usedCell {s : KeyJointState hs C} {q : ι} (h : s.usedCell prims q = true) :
    ∃ k, q = prims.streamCell k ∧ (s.used k).isSome = true := by
  by_cases hq : ∃ k, prims.streamCell k = q
  · obtain ⟨k, rfl⟩ := hq
    exact ⟨k, rfl, by rwa [usedCell_streamCell] at h⟩
  · rw [usedCell_of_not prims s hq] at h
    exact absurd h Bool.false_ne_true

/-- A hash keeps the invariant. -/
theorem freeInv_hash {D : C.Coalition} {s : KeyJointState hs C}
    (hinv : FreeInv prims D s) (q : ι)
    (z : hs.Range q × hs.QueryCache) (hz : z ∈ support ((prims.hashAnswer q).run s.hash)) (b : Bool)
    (hb : b = true → ∃ k, q = prims.streamCell k ∧ (s.used k).isSome = true) :
    FreeInv prims D { s with hash := z.2, bad := s.bad || b } ∧ Extends s
        { s with hash := z.2, bad := s.bad || b } := by
  refine freeInv_of_hash prims hinv z.2 (grows_hashAnswer prims q s.hash z hz) b fun h => ?_
  obtain ⟨k, rfl, hk⟩ := hb h
  obtain ⟨n, hn⟩ := used_of_isSome hk
  exact ⟨k, n, hn, hashAnswer_streamKey_cached prims k s.hash z hz⟩

/-- A stream on the public cache keeps the invariant. -/
theorem freeInv_stream {D : C.Coalition} {s : KeyJointState hs C}
    (hinv : FreeInv prims D s) (x : PrgInput C)
    (z : Bit × hs.QueryCache) (hz : z ∈ support ((prims.prgAnswer x).run s.hash)) (b : Bool)
    (hb : b = true → (s.used x.1.2).isSome = true) :
    FreeInv prims D { s with hash := z.2, bad := s.bad || b } ∧ Extends s
        { s with hash := z.2, bad := s.bad || b } := by
  obtain ⟨w, hw, he⟩ := prgAnswer_support prims x s.hash z hz
  rw [he]
  refine freeInv_of_hash prims hinv w.2 (grows_hashAnswer prims _ s.hash w hw) b fun h => ?_
  obtain ⟨n, hn⟩ := used_of_isSome (hb h)
  exact ⟨x.1.2, n, hn, hashAnswer_streamKey_cached prims _ s.hash w hw⟩

omit [∀ t, SampleableType (hs.Range t)] in
/-- The first private answer of a hidden name keeps the invariant. -/
theorem freeInv_hidden_fresh {D : C.Coalition} {s : KeyJointState hs C}
    (hinv : FreeInv prims D s) (x : PrgInput C)
    (hh : Hidden D x.1.1) (hk : s.keys x.1 = none) (v : Seed) :
    let s' : KeyJointState hs C := ⟨s.hash, s.keys.cacheQuery x.1 v,
      if (s.used x.1.2).isSome then s.used else Function.update s.used x.1.2 (some x.1.1), s.bad⟩
    FreeInv prims D { s' with bad := s.bad || keyJointRisk prims D (.inr (.inr (.inr x))) s } ∧
      Extends s { s' with bad := s.bad || keyJointRisk prims D (.inr (.inr (.inr x))) s } := by
  intro s'
  have hkeys : ∀ n k, s.keys (n, k) ≠ none → (s.keys.cacheQuery x.1 v) (n, k) ≠ none := by
    intro n k h
    by_cases he : (n, k) = x.1
    · rw [he, QueryCache.cacheQuery_self]
      exact Option.some_ne_none v
    · rw [QueryCache.cacheQuery_of_ne _ _ he]
      exact h
  have hnew : (s.keys.cacheQuery x.1 v) x.1 ≠ none := by
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none v
  have hused : ∀ k n, s.used k = some n → s'.used k = some n := by
    intro k n hn
    by_cases hu : (s.used x.1.2).isSome
    · simp only [s', hu, ↓reduceIte]
      exact hn
    · simp only [s', hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hk' : k = x.1.2
      · subst hk'
        rw [hn] at hu
        exact absurd rfl hu
      · rw [Function.update_of_ne hk']
        exact hn
  have he : Extends s
      { s' with bad := s.bad || keyJointRisk prims D (.inr (.inr (.inr x))) s } :=
    ⟨le_rfl, fun ⟨n, k⟩ h => hkeys n k h, hused⟩
  have hsome : ∃ n, s'.used x.1.2 = some n := by
    by_cases hu : (s.used x.1.2).isSome
    · simp only [s', hu, ↓reduceIte]
      exact used_of_isSome hu
    · simp only [s', hu, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      exact ⟨x.1.1, rfl⟩
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro k n hn
    by_cases hu : (s.used x.1.2).isSome
    · simp only [s', hu, ↓reduceIte] at hn
      obtain ⟨h1, h3⟩ := hinv.1 k n hn
      exact ⟨h1, hkeys n k h3⟩
    · simp only [s', hu, Bool.false_eq_true, ↓reduceIte] at hn
      by_cases hk' : k = x.1.2
      · subst hk'
        simp only [Function.update_self, Option.some.injEq] at hn
        subst hn
        exact ⟨hh, hnew⟩
      · rw [Function.update_of_ne hk'] at hn
        obtain ⟨h1, h3⟩ := hinv.1 k n hn
        exact ⟨h1, hkeys n k h3⟩
  · intro hb
    simp only [keyJointRisk, hh, ↓reduceIte, hk, Option.isSome_none, Bool.not_false, Bool.true_and,
      Bool.or_eq_true] at hb
    rcases hb with hb | hb | hb
    · exact UsedHit.mono prims he (hinv.2 hb)
    · obtain ⟨n, hn⟩ := hsome
      exact Or.inl ⟨x.1.2, n, hn, by simpa only [s', Option.isSome_iff_ne_none] using hb⟩
    · obtain ⟨n', hn'⟩ := used_of_isSome hb
      obtain ⟨h1, h3⟩ := hinv.1 _ n' hn'
      have hne : x.1.1 ≠ n' := by
        rintro rfl
        exact h3 hk
      exact Or.inr ⟨x.1.1, n', x.1.2, hh, h1, hne, hnew, hkeys n' x.1.2 h3⟩

/-- One step of the ideal joint world keeps the invariant. -/
theorem jointKeyWorld_false_inv (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) (hinv : FreeInv prims D s) :
    ∀ r ∈ support ((jointKeyWorld prims D false t).run s), FreeInv prims D r.2 ∧ Extends s r.2 := by
  intro r hr
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  · have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inl u))).run s) := by
      rw [← jointLocal_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_of_hash prims hinv z.2 (grows_localAnswer prims (.inl u) s.hash z hz) _
      (by simp only [keyJointRisk, Bool.false_eq_true, false_imp_iff])
  · have hp' : p ∈ support ((onJointHash (prims.hashAnswer q)).run s) := by
      rw [← jointHash_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_hash prims hinv q z hz _ fun hr => exists_of_usedCell prims hr
  · have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inr (.inr x)))).run s) := by
      rw [← jointLocal_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_stream prims hinv x z hz _ fun hr => hr
  · have hp' : p ∈ support ((onJointHash (prims.programAnswer ⟨.inl q, v⟩)).run s) := by
      rw [← jointProgram_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    refine freeInv_of_hash prims hinv z.2 (grows_programAnswer prims ⟨.inl q, v⟩ s.hash z hz) _
      fun hr => ?_
    obtain ⟨k, rfl, hk⟩ := exists_of_usedCell prims hr
    obtain ⟨n, hn⟩ := used_of_isSome hk
    exact ⟨k, n, hn, programAnswer_streamKey_cached prims k v s.hash z hz⟩
  · have hp' : p ∈ support ((onJointHash (prims.programAnswer ⟨.inr x, v⟩)).run s) := by
      rw [← jointProgram_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_of_hash prims hinv z.2 (grows_programAnswer prims ⟨.inr x, v⟩ s.hash z hz) _
      (by simp only [keyJointRisk, Bool.false_eq_true, false_imp_iff])
  · have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inl u))).run s) := by
      rw [← jointLocal_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_of_hash prims hinv z.2 (grows_localAnswer prims (.inl u) s.hash z hz) _
      (by simp only [keyJointRisk, Bool.false_eq_true, false_imp_iff])
  · have hp' : p ∈ support ((onJointHash (prims.hashAnswer q)).run s) := by
      rw [← jointHash_false]; exact hp
    obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
    exact freeInv_hash prims hinv q z hz _ fun hr => exists_of_usedCell prims hr
  · by_cases hh : Hidden D x.1.1
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = (do
          let h ← jointHidden prims false x.1
          pure (prims.aes.eval (aesKey h) x.2)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      rcases hk : s.keys x.1 with _ | v
      · have hrun : (jointHidden prims false x.1).run s = (do
            let v ← freshKey prims x.1.2
            pure (v, (⟨s.hash, s.keys.cacheQuery x.1 v,
              (if (s.used x.1.2).isSome then s.used
                else Function.update s.used x.1.2 (some x.1.1)),
              s.bad⟩ : KeyJointState hs C))) := by
          simp only [jointHidden, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, StateT.run_mk, hk]
        rw [hrun] at hw
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, rfl⟩ := hw
        exact freeInv_hidden_fresh prims hinv x hh hk v
      · have hrun : (jointHidden prims false x.1).run s = pure (v, s) := by
          simp only [jointHidden, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, StateT.run_mk, hk]
        rw [hrun, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact freeInv_of_hash prims hinv s.hash le_rfl _ (by
          simp only [keyJointRisk, hh, ↓reduceIte, hk, Option.isSome_some, Bool.not_true,
            Bool.false_and, Bool.false_eq_true, ne_eq, exists_and_right, IsEmpty.forall_iff])
    · have hp' : p ∈ support ((onJointHash (prims.localAnswer (.inr (.inr x)))).run s) := by
        have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) =
            jointLocal prims false (.inr (.inr x)) := by
          simp only [jointKeyWorldCore, hh, ↓reduceIte]
        rw [hc] at hp
        rw [← jointLocal_false]
        exact hp
      obtain ⟨z, hz, rfl⟩ := onJointHash_support _ s p hp'
      exact freeInv_stream prims hinv x z hz _ fun hr => by
        simpa only [keyJointRisk, hh, ↓reduceIte] using hr

/-- Every computation keeps the invariant in the ideal joint world. -/
theorem jointKeyWorld_false_run_inv (D : C.Coalition) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (s : KeyJointState hs C) (hinv : FreeInv prims D s) :
    ∀ r ∈ support ((simulateQ (jointKeyWorld prims D false) oa).run s),
      FreeInv prims D r.2 ∧ Extends s r.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hinv, Extends.refl s⟩
  | query_bind t k ih =>
    intro r hr
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨p, hp, hr⟩ := hr
    have h₁ := jointKeyWorld_false_inv prims D t s hinv p hp
    have h₂ := ih p.1 p.2 h₁.1 r hr
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem freeInv_initial (D : C.Coalition) : FreeInv prims D (keyJointInitial (hs := hs) (C := C)) :=
  ⟨fun _ _ h => absurd h (by simp only [keyJointInitial, reduceCtorEq, not_false_eq_true]),
    fun h => absurd h (by simp only [keyJointInitial, Bool.false_eq_true, not_false_eq_true])⟩

/-- The stream-key event of every game is at most the probability of `UsedHit` at the end of the
ideal joint world. -/
theorem probBad_streamKey_le_usedHit (D : C.Coalition)
    (game : OracleComp (WorldSpec (RoSpec hs C)) Bool) :
    probBad_streamKey prims D game ≤
      (Pr{let r ← (simulateQ (jointKeyWorld prims D false) game).run keyJointInitial}[UsedHit prims D
          r.2]).toReal := by
  rw [probBad_streamKey_eq_ideal]
  refine ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_mono_of_support _ _ _ fun r hr hb => ?_)
  exact (jointKeyWorld_false_run_inv prims D game keyJointInitial (freeInv_initial prims D) r hr).1.2 hb

end Invariant

end ThresholdLeanXmssSecurity

end

noncomputable section

set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- Two honest operators with keys hold the same key of each term that both hold. -/
def KeysAgree (D : C.Coalition) (out : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ (i j : C.Party) (T : C.Term), i ∉ D.1 → j ∉ D.1 → i ∈ C.holders T → j ∈ C.holders T →
    ∀ ki ∈ out i, ∀ kj ∈ out j, ki.seed T = kj.seed T

/-- Two honest operators with keys hold the same key of their pair. -/
def PairKeysAgree (D : C.Coalition) (out : C.Party → Option (Tsig.Keys C)) : Prop :=
  ∀ (i j : C.Party), i ∉ D.1 → j ∉ D.1 → i ≠ j → ∀ ki ∈ out i, ∀ kj ∈ out j, ki.pairKey j =
      kj.pairKey i

/-- Outputs that are dealt keys always agree. -/
theorem keysAgree_of_dealt (D : C.Coalition) (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairs : C.Pair → Seed) (out : C.Party → Option (Tsig.Keys C))
    (hout : ∀ i, ∀ k ∈ out i, k = dealtKeys parameter seeds pairs i) :
    KeysAgree D out ∧ PairKeysAgree D out := by
  constructor
  · intro i j T _ _ hi hj ki hki kj hkj
    rw [hout i ki hki, hout j kj hkj]
    simp only [dealtKeys, hi, ↓reduceIte, hj]
  · intro i j _ _ hij ki hki kj hkj
    rw [hout i ki hki, hout j kj hkj]
    have hji : j ≠ i := fun h => hij h.symm
    simp only [dealtKeys, hji, hij, dite_false]
    congr 1
    unfold Committee.pairOf
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ↓reduceDIte, not_lt_of_gt h]
    · exact absurd h hij
    · simp only [not_lt_of_gt h, ↓reduceDIte, h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem distinguish_pure {σ O : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) (σ ×
    (C.Party → Option O)))
    (f : σ × (C.Party → Option O) → Bool) : distinguish oa (fun r => pure (f r)) = f <$> oa := by
  simp only [distinguish, worldRoles, ofLocal, counted, simulateQ_pure, map_eq_bind_pure_comp,
    Function.comp_def]

theorem accepts_map (prims : Primitives hs C) {α : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) α) (f : α → Bool) :
    prims.accepts (f <$> oa) = (Pr{let r ← prims.runWorld oa}[f r.1 = true]).toReal := by
  rw [accepts_eq_probOutput, probEvent_runWorld_fst prims oa fun r => f r = true, simulateQ_map,
    StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map, prEvent_map]

end ThresholdLeanXmssSecurity

end
