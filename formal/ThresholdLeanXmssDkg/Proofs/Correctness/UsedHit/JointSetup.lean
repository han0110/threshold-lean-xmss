module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Partition
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Bottom

/-!
# The free setup calls of `jointKeyWorld` commute

`jointKeyWorld_setupCommute` states that a free call that `SetupLocal` allows, a private coin or
a hash call of the class `prssSetup`, commutes in `jointKeyWorld` with each free call.
A coin keeps the state.
A setup hash call reads and writes only its own cell of the hash cache, which is no cell of a
stream key, and no risk of the world reads it.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- A computation that keeps the state commutes with each computation. -/
theorem commutes_of_keep {σ α β : Type} {x : StateT σ ProbComp α} (p : ProbComp α)
    (hx : ∀ s, x.run s = (fun a => (a, s)) <$> p) (y : StateT σ ProbComp β) : Commutes x y := by
  intro s
  simp only [StateT.run_bind, hx, bind_map_left, StateT.run_pure]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- The free local answers of `jointKeyWorld` with no real key are the answers of `localAnswer` on
the hash cache. -/
theorem jointLocal_false_eq (t : (LocalSpec hs C).Domain) :
    jointLocal prims false t = onJointHash (prims.localAnswer t) := by
  rcases t with u | q | x
  · rfl
  · refine StateT.ext fun s => ?_
    simp only [jointLocal, jointHash, StateT.run_mk, Bool.false_eq_true, ite_false]
    rfl
  · refine StateT.ext fun s => ?_
    change (jointHash prims false (prims.streamCell x.1.2) >>= fun h =>
        (pure (prims.aes.eval (prims.decode x.1.2 h) x.2) :
          StateT (KeyJointState hs C) ProbComp _)).run s
      = (onJointHash (prims.prgAnswer x)).run s
    have hj : ∀ c, (jointHash prims false c).run s = (onJointHash (prims.hashAnswer c)).run s :=
      fun _ => rfl
    rw [StateT.run_bind, hj]
    change _ = (fun r => (r.1, { s with hash := r.2 })) <$>
      ((prims.hashAnswer (prims.streamCell x.1.2)).run s.hash >>= fun p =>
        pure (prims.aes.eval (prims.decode x.1.2 p.1) x.2, p.2))
    change ((fun r => (r.1, { s with hash := r.2 })) <$>
      (prims.hashAnswer (prims.streamCell x.1.2)).run s.hash) >>= _ = _
    rw [bind_map_left, map_bind]
    rfl

/-- A free answer that runs `m` on the hash cache and raises the flag by `g`. -/
def HashForm {α : Type} (x : StateT (KeyJointState hs C) ProbComp α)
    (m : StateT hs.QueryCache ProbComp α)
    (g : KeyJointState hs C → Bool) : Prop :=
  ∀ s, x.run s = (fun r => (r.1, { s with hash := r.2, bad := s.bad || g s })) <$> m.run s.hash

/-- A free answer of `jointKeyWorld` that is no hidden call of `PRG` is its local answer on the hash
cache. -/
theorem jointKeyWorld_hashForm (t : (LocalSpec hs C).Domain) (ht : ¬ ∃ x, t = .inr
    (.inr x) ∧ Hidden D x.1.1) :
    HashForm (jointKeyWorld prims D false (.inr t)) (prims.localAnswer t)
      (keyJointRisk prims D (.inr t)) := by
  intro s
  have hcore : (jointKeyWorldCore prims D false (.inr t)).run s = (onJointHash
      (prims.localAnswer t)).run s := by
    rw [← jointLocal_false_eq]
    rcases t with u | q | x
    · rfl
    · rfl
    · have hx : ¬ Hidden D x.1.1 := fun h => ht ⟨x, rfl, h⟩
      simp only [jointKeyWorldCore, hx, ite_false]
  simp only [jointKeyWorld, StateT.run_mk, hcore, onJointHash, Functor.map_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mergeSetup_self (s : KeyJointState hs C) : mergeSetup prims s.hash s = s := by
  have hc : mergeCache prims s.hash s.hash = s.hash := by
    ext q : 1
    by_cases hq : setupCell prims q = true
    · exact mergeCache_read_setup prims hq _ _
    · exact mergeCache_read_other prims (by simpa using hq) _ _
  cases s
  simp only [mergeSetup] at hc ⊢
  rw [hc]

/-- A setup hash call on the free copy commutes with each computation that keeps the setup cells. -/
theorem commutes_setup_frames {q : ι} (hq : CellInClass prims .prssSetup q) {β : Type}
    (y : StateT (KeyJointState hs C) ProbComp β) (hy : Frames prims y) :
    Commutes (jointKeyWorld prims D false (.inr (.inr (.inl q)))) y := by
  intro s
  unfold Frames at hy
  rw [← mergeSetup_self prims s]
  simp only [StateT.run_bind, StateT.run_pure, jointKeyWorld_setup_free prims D hq, hy,
      bind_map_left]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Two setup hash calls on the free copy commute. -/
theorem commutes_setup_setup {q q' : ι} (hq : CellInClass prims .prssSetup q)
    (hq' : CellInClass prims .prssSetup q') :
    Commutes (jointKeyWorld prims D false (.inr (.inr (.inl q)))) (jointKeyWorld prims D false
        (.inr (.inr (.inl q')))) := by
  intro s
  rw [← mergeSetup_self prims s]
  have key := (commutes_of_isAtom (isAtom_hashAnswer prims q)
      (isAtom_hashAnswer prims q') s.hash).map
    fun p : (hs.Range q × hs.Range q') × hs.QueryCache => (p.1, mergeSetup prims p.2 s)
  simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure] at key
  simp only [StateT.run_bind, StateT.run_pure, jointKeyWorld_setup_free prims D hq,
      jointKeyWorld_setup_free prims D hq',
    bind_map_left]
  exact key

/-- A private coin or a setup hash call on the free copy, a first call that `SetupLocal` allows,
commutes with each free call in `jointKeyWorld`.
The split at the end of the head moves the local work of the start of the second setup before
the local end of the head of later operators. -/
theorem jointKeyWorld_setupCommute (t t' : (LocalSpec hs C).Domain) (ht : SetupLocal prims t) :
    Commutes (jointKeyWorld prims D false (.inr t)) (jointKeyWorld prims D false (.inr t')) := by
  rcases t with u | q | x
  · obtain ⟨p, hp⟩ : ∃ p, prims.localAnswer (.inl u) = StateT.lift p := ⟨_, rfl⟩
    refine commutes_of_keep p (fun s => ?_) _
    rw [jointKeyWorld_hashForm prims D (.inl u) (fun ⟨x, e, _⟩ => by simp at e) s, hp]
    simp only [StateT.run_lift, map_bind, map_pure]
    have hr : keyJointRisk prims D (.inr (.inl u)) s = false := rfl
    rw [hr, Bool.or_false, map_eq_bind_pure_comp]
    rfl
  · have hq : CellInClass prims .prssSetup q := ht
    by_cases hs : ∃ q', t' = .inr (.inl q') ∧ CellInClass prims .prssSetup q'
    · obtain ⟨q', rfl, hq'⟩ := hs
      exact commutes_setup_setup prims D hq hq'
    · refine commutes_setup_frames prims D hq _ (frames_jointKeyWorld prims D _ ?_ ?_)
      · rintro h
        rcases t' with u' | q' | x'
        · exact h
        · exact hs ⟨q', rfl, h⟩
        · exact h
      · rintro h
        exact h
  · exact absurd ht id

/-! ## The start of a setup and the head of a bottom run -/

section Programs

variable {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Field E] [Algebra Bit E] in
/-- The first free work of a program that starts with a PRSS setup makes only the calls that
`SetupLocal` allows. -/
theorem advance_prssSetup_bind {β : Type} (i : C.Party) (g : PrssKeys C → PartyM
    (RoSpec hs C) C E RealSpec β) :
    AllQueriesSatisfy (advance (prssSetup prims.hash i >>= g).run) (SetupLocal prims) := by
  rw [advance_bind]
  have e : (advance (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec
      (PrssKeys C)).run >>= continueStep g) =
      (advance (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec
          (PrssKeys C)).run >>= fun step => pure (attachStep g step)) := by
    refine bind_congr_of_forall_mem_support _ fun step hstep => ?_
    refine continueStep_attach _ _ ?_
    rcases startsWithRound_prssSetup prims i step hstep with h | ⟨outbox, resume, h, _⟩ <;>
      rw [h] <;> rfl
  rw [e]
  refine allQueriesSatisfy_bind (advance_setup prims _ ?_) fun _ => allQueriesSatisfy_pure _ _
  rw [prssSetup_eq_map prims]
  exact (setupKeys_setup prims i).bind fun _ => SetupM.pure _

omit [Field E] [Algebra Bit E] in
/-- The first free work of a tail makes only the calls that `SetupLocal` allows. -/
theorem advance_headWith_tail (i : C.Party) (operator : OperatorState C) {β : Type}
    (tail : Tsig.Keys C → HeldTop → PrssKeys C → PartyM (RoSpec hs C) C E RealSpec β) :
    AllQueriesSatisfy (advance (match operator.keys, operator.top with
      | some keys, some top => prssSetup prims.hash i >>= tail keys top
      | _, _ => (failure : PartyM (RoSpec hs C) C E RealSpec β)).run) (SetupLocal prims) := by
  split
  · exact advance_prssSetup_bind prims i _
  · rw [advance_run_failure]
    exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The first ceremony of a bottom run after its PRSS setup takes the rounds of its batches. -/
theorem runTimed_firstAfter [Fintype E] (i : C.Party) (keys : Tsig.Keys C) (b : Fin
    (2 ^ LAYER_HEIGHT)) (prss : PrssKeys C) :
    RunTimed (Fuel.batchesRounds circuits settings keys.publicParam (bottomJobs b))
      (firstAfter prims K circuits settings i keys b prss) := by
  unfold firstAfter batchesWith
  rw [← Nat.add_zero (Fuel.batchesRounds circuits settings keys.publicParam (bottomJobs b)),
    ← Nat.add_zero (Fuel.batchesRounds circuits settings keys.publicParam (bottomJobs b))]
  refine ((runTimed_batches prims.hash K circuits settings.mode _ keys.publicParam _).bind
      fun outs =>
      runTimed_pure _).bind
    fun o => ?_
  rcases o with _ | outputs
  · exact runTimed_pure _
  dsimp only
  refine RunTimed.bind (m := 0) (n := 0) (RunTimed.lift (timed_oracleStep _)) fun root => ?_
  refine RunTimed.bind (m := 0) (n := 0) (RunTimed.lift (timed_oracleStep _)) fun base => ?_
  refine RunTimed.bind (m := 0) (n := 0) (RunTimed.lift (timed_oracleStep _)) fun g => ?_
  rcases g with _ | ⟨randomness, encoding⟩
  · exact runTimed_pure _
  · exact runTimed_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head of a bottom run takes the rounds of its first ceremony under the parameter of the
keys. -/
theorem timed_headWith [Fintype E] (parameter : PublicParam) (D : C.Coalition) (fresh : Option
    (FreshKeys C))
    (i : C.Party) (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (h : ∀ keys, operator.keys = some keys → keys.publicParam = parameter) :
    Timed (CheckTiming.firstRounds circuits settings parameter (.bottom b))
      (headWith prims K circuits settings D fresh i operator b).run := by
  unfold headWith
  split
  · rename_i keys _ hk _
    rw [← h keys hk, CheckTiming.firstRounds, CheckTiming.firstJobs, ← CheckTiming.batchesRounds_eq,
      ← Nat.add_zero (Fuel.batchesRounds circuits settings keys.publicParam (bottomJobs b))]
    refine (timed_prssSetup prims.hash i).bind fun prss => ?_
    refine (runTimed_firstAfter prims K circuits settings i keys b _ (0, 0)).bind fun p => ?_
    rcases p with ⟨_ | x, st⟩
    · exact timed_failure 0
    · exact timed_pure _
  · exact timed_failure _

end Programs

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit
