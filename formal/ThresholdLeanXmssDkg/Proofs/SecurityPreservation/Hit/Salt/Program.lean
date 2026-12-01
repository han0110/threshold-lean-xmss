module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.ProgramTree
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Game

/-!
# The program fact `SaltProv`

`ProvS` and `ProvT` are `Prov []` from each state of the game and of the signing game. The seed
generation, the adversary, the dealer, its signing oracles and the win test make no call of `Touch`,
and each run of a tree is a phase whose honest programs have check blocks (`treeProv`). So `dealtRun`
with no emulated run has `Prov []` (`prov_dealtRun`), and `saltProv` is `SaltProv`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (HonestP)
open PFunctor.FreeM (cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C) (D : C.Coalition)
  (δ : Fin 256 → Bit)

/-! ## The calculus on the states of the game -/

section Calculus

/-- `Prov []` from each state of the game. -/
def ProvS {σ α : Type} (m : WorldRealM hs C σ α) : Prop := ∀ s, Prov prims D δ [] (m.run s)

/-- `ProvS` from each state of the signing game. -/
def ProvT {σ α : Type} (m : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop :=
  ∀ t, ProvS prims D δ (m.run t)

variable {prims D δ} {σ : Type}

theorem provS_pure {α : Type} (a : α) : ProvS prims D δ (pure a : WorldRealM hs C σ α) :=
  fun _ => prov_pure _ _

theorem ProvS.bind {α β : Type} {m : WorldRealM hs C σ α} {f : α → WorldRealM hs C σ β}
    (h : ProvS prims D δ m) (hf : ∀ a, ProvS prims D δ (f a)) : ProvS prims D δ (m >>= f) :=
  fun s => by
    rw [StateT.run_bind]
    exact (h s).bind fun p => hf p.1 p.2

theorem provS_get_bind {α : Type} {f : RealState C σ → WorldRealM hs C σ α}
    (h : ∀ s, Prov prims D δ [] ((f s).run s)) : ProvS prims D δ (get >>= f) := fun s => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact h s

theorem provS_set (t : RealState C σ) : ProvS prims D δ (set t : WorldRealM hs C σ PUnit) :=
  fun _ => by
    rw [StateT.run_set]
    exact prov_pure _ _

theorem provS_modify (f : RealState C σ → RealState C σ) :
    ProvS prims D δ (modify f : WorldRealM hs C σ PUnit) := fun _ => by
  rw [StateT.run_modify]
  exact prov_pure _ _

theorem provS_lift {α : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : Prov prims D δ [] x) : ProvS prims D δ (StateT.lift x : WorldRealM hs C σ α) := fun _ => by
  rw [StateT.run_lift]
  exact h.bind fun _ => prov_pure _ _

theorem provS_map_get {α : Type} (f : RealState C σ → α) :
    ProvS prims D δ (f <$> (get : WorldRealM hs C σ _)) := fun _ => by
  simp only [StateT.run_map, StateT.run_get, map_pure]
  exact prov_pure _ _

theorem provT_pure {α : Type} (a : α) :
    ProvT prims D δ (pure a : StateT (TsigState C) (WorldRealM hs C σ) α) := fun _ =>
  provS_pure _

theorem ProvT.bind {α β : Type} {m : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f : α → StateT (TsigState C) (WorldRealM hs C σ) β}
    (h : ProvT prims D δ m) (hf : ∀ a, ProvT prims D δ (f a)) : ProvT prims D δ (m >>= f) :=
  fun t => by
    rw [StateT.run_bind]
    exact (h t).bind fun p => hf p.1 p.2

theorem provT_lift {α : Type} {m : WorldRealM hs C σ α} (h : ProvS prims D δ m) :
    ProvT prims D δ (StateT.lift m : StateT (TsigState C) (WorldRealM hs C σ) α) := fun _ => by
  rw [StateT.run_lift]
  exact h.bind fun _ => provS_pure _

theorem provT_get_bind {α : Type} {f : RealState C σ → StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : ∀ s, ProvT prims D δ (f s)) : ProvT prims D δ (StateT.lift get >>= f) :=
  ProvT.bind (provT_lift (fun _ => by rw [StateT.run_get]; exact prov_pure _ _)) h

theorem ProvT.simulateQ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (handler : QueryImpl spec' (StateT (TsigState C) (WorldRealM hs C σ)))
    (h : ∀ t, ProvT prims D δ (handler t)) {α : Type} (oa : OracleComp spec' α) :
    ProvT prims D δ (simulateQ handler oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using provT_pure (prims := prims) (D := D) (δ := δ) (σ := σ) a
  | query_bind t f ih =>
    rw [simulateQ_query_bind]
    exact (h t).bind ih

end Calculus

/-! ## The pieces with no call of `Touch` -/

theorem touch_tail (t : (WorldSpec (RoSpec hs C)).Domain) (h : Touch prims t) :
    HonestP (TailLocal prims) t := by
  rcases t with _ | (_ | q | x)
  · exact h.elim
  · exact h.elim
  · exact h
  · exact h.2

theorem prov_quiet {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (h : IsQueryBoundP oa (HonestP (TailLocal prims)) 0) : Prov prims D δ [] oa :=
  prov_of_noTouch prims D δ [] oa ((noCall_iff _ _).2 (IsQueryBoundP.of_imp (touch_tail prims) h))

theorem prov_ofCost {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (h : cost (callCharge (HonestP (TailLocal prims))) oa ≤ 0) : Prov prims D δ [] oa :=
  prov_quiet prims D δ oa ((cost_callCharge_le_iff _ _ 0).1 h)

theorem hfree_tail {α : Type} (oa : OracleComp (LocalSpec hs C) α) (h : NoCall (TailLocal prims) oa) :
    cost (callCharge (HonestP (TailLocal prims))) (free oa) ≤ 0 :=
  cost_free_tail prims (fun _ h => h) oa h

/-! ## The rest of the game with no emulated run -/

section Rest

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] in
theorem provS_treeRun (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    ProvS prims D δ (treeRun worldRoles prims.hash circuits settings D
      (treeProgram prims.hash K circuits settings) net noMonitor tree) := by
  unfold treeRun
  refine provS_get_bind fun s => ?_
  refine (ProvS.bind (provS_lift (prov_executePhase prims D δ net _ _ _
      fun j _ => treeProv prims K circuits settings j _ tree))
    fun r => ProvS.bind (provS_lift (prov_quiet prims D δ _ (quiet_free prims _ (noCall_pure _ _))))
      fun bad => ProvS.bind (provS_lift (prov_quiet prims D δ _
        (quiet_voteRound prims D net _ _ fun _ _ h => isVote_bind_treeVote prims h)))
        fun v => provS_set _) s

omit [Fintype E] [DecidableEq E] in
theorem provS_secRuns (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, ProvS prims D δ
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
  | 0 => provS_pure _
  | count + 1 => by
    have rest := provS_secRuns m hm net publicParam seeds dealt emu tree count
    unfold secRuns
    refine provS_get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h]
      refine (ProvS.bind ?_ fun _ => rest) s
      unfold secRun
      refine provS_get_bind fun s' => ?_
      rw [ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _)]
      exact provS_treeRun prims D δ K circuits settings net tree s'
    · rw [ite_eq_right h]
      exact prov_pure _ _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem provT_signLift {σ β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β)
    (hx : ∀ st, cost (callCharge (HonestP (TailLocal prims))) (free (x.run st)) ≤ 0) :
    ProvT prims D δ (signLift (σ := σ) x) := fun st =>
  provS_lift (prov_ofCost prims D δ _ (hx st))

omit [Fintype E] [DecidableEq E] in
theorem provT_secOracles (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree)
    (q : Tsig.Request C) :
    ProvT prims D δ (secOracles prims K circuits settings runLimit m D A.net publicParam seeds
      dealt emu (dealtWith prims.hash.toHash publicParam seeds dealt top) q) := by
  have htsig : ∀ q st, cost (callCharge (HonestP (TailLocal prims))) (free ((tsigOracles
      prims.hash.toHash (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
    Salt.cost_dealerOracles prims _ (fun oa h => hfree_tail prims oa h) publicParam seeds dealt top
  unfold secOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact provT_pure _
  · dsimp only
    unfold secTreeRequest
    refine (provT_signLift prims D δ _ (htsig (.tree b))).bind fun answer => ?_
    by_cases hc : m.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      refine (provT_lift (provS_secRuns prims D δ K circuits settings runLimit m hm A.net
        publicParam seeds dealt emu _ 1)).bind fun _ => provT_get_bind fun s => ?_
      split <;> exact provT_pure _
    · simp only [hc, ↓reduceIte]
      refine provT_get_bind fun s => ?_
      split <;> exact provT_pure _
  all_goals
    dsimp only
    unfold secSignRequest
    refine (provT_lift (provS_modify _)).bind fun _ => provT_get_bind fun s => ?_
    split
    · exact provT_signLift prims D δ _ (htsig _)
    · exact provT_pure _

omit [Fintype E] [DecidableEq E] in
theorem provS_secSigning (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) :
    ProvS prims D δ (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu) := by
  unfold secSigning
  refine provS_get_bind fun s => ?_
  cases topHolder D s with
  | none => exact prov_pure _ _
  | some kt =>
    simp only
    unfold worldDealer
    simp only [bind_assoc, pure_bind]
    refine (ProvS.bind (provS_lift (prov_ofCost prims D δ _
      (Salt.cost_dealerTree prims _ (fun oa h => hfree_tail prims oa h) _ _))) fun top => ?_) s
    refine ProvS.bind (fun s => ProvT.simulateQ _ (fun t => ?_) _ _ s) fun z => ?_
    · rcases t with t | q | q
      · exact provT_lift (provS_lift (prov_of_noTouch prims D δ [] _ (noTouch_adversary prims _)))
      · exact provT_secOracles prims D δ K circuits settings runLimit m hm A publicParam seeds dealt
          emu _ q
      · rcases q with _ | state
        · exact provT_lift (provS_map_get _)
        · exact provT_lift (provS_modify _)
    · rcases z with ⟨forgery, st⟩
      exact provS_lift (prov_ofCost prims D δ _ (Salt.cost_dealerWins prims _
        (fun oa h => hfree_tail prims oa h) _ _ _ _ st forgery))

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

omit [Fintype E] [DecidableEq E] in
/-- `dealtRun` with no emulated run has `Prov []`. -/
theorem prov_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) :
    Prov prims D δ [] (dealtRun prims K circuits settings runLimit m D A) := by
  unfold dealtRun
  refine (prov_quiet prims D δ _ (worldSeedGen_quiet prims D A.net)).bind fun x => ?_
  obtain ⟨state, publicParam, seeds, dealt, emu⟩ := x
  refine Prov.bind ?_ fun _ => prov_pure _ _
  rw [StateT.run'_eq]
  refine Prov.map _ ?_
  unfold secRest
  refine provS_get_bind (fun s => ?_) _
  refine (ProvS.bind (provS_lift (prov_quiet prims D δ _
    (quiet_voteRound prims D A.net s.adversary _ fun _ _ h => isVote_map_voteSeed prims h)))
      fun v => ?_) s
  obtain ⟨state', ok⟩ := v
  exact ProvS.bind (provS_set _) fun _ => ProvS.bind (provS_secRuns prims D δ K circuits settings
    runLimit m hm A.net publicParam seeds dealt (committed ok emu) .top runLimit) fun _ =>
      provS_secSigning prims D δ K circuits settings runLimit m hm A publicParam seeds dealt
        (committed ok emu)

omit [Fintype E] [DecidableEq E] in
/-- The game program with the shifted salt reads is the game program with the rewritten digest
calls. -/
theorem saltProv : SaltProv prims K circuits settings runLimit := by
  intro D A δ
  have h := prov_dealtRun prims D δ K circuits settings runLimit ⟨true, fun _ => 0⟩ (fun _ => rfl) A
  unfold Prov at h
  rw [StateT.run'_eq, h, Functor.map_map]
  simp

end Rest

end ThresholdLeanXmssSecurity.DkgSecurityProof
