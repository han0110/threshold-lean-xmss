module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.WholeCore

/-!
# The invariant of the world along the game with the keys of the dealer

`KeepsS` and `KeepsT` are `KeepsQ` from each state of the game and of the signing game. The walk
`keeps_dealtRun` gives `KeepsQ` for `dealtRun`, from the hypothesis `TreeWhole` that each program
in a run of a tree has whole salt draws. The other parts of the game make no honest `SaltDraw`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (PartyP HonestP)
open PFunctor.FreeM (cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {W : Type} (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W ProbComp))
        (Inv : W → Prop)

/-! ## The calculus on the states of the game -/

namespace Salt

section Calculus

/-- `KeepsQ` from each state of the game. -/
def KeepsS {σ α : Type} (m : WorldRealM hs C σ α) : Prop := ∀ s, KeepsQ impl Inv
    (m.run s) fun _ => True

/-- `KeepsS` from each state of the signing game. -/
def KeepsT {σ α : Type} (m : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop := ∀ t, KeepsS impl
    Inv (m.run t)

variable {impl Inv} {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_pure {α : Type} (a : α) : KeepsS impl Inv (pure a : WorldRealM hs C σ α) := fun _ =>
  keepsQ_pure trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KeepsS.bind {α β : Type} {m : WorldRealM hs C σ α} {f : α → WorldRealM hs C σ β}
    (h : KeepsS impl Inv m)
    (hf : ∀ a, KeepsS impl Inv (f a)) : KeepsS impl Inv (m >>= f) := fun s => by
  rw [StateT.run_bind]
  exact (h s).bind fun p _ => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_get_bind {α : Type} {f : RealState C σ → WorldRealM hs C σ α}
    (h : ∀ s, KeepsQ impl Inv ((f s).run s) fun _ => True) :
    KeepsS impl Inv (get >>= f) := fun s => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact h s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_set (t : RealState C σ) : KeepsS impl Inv (set t : WorldRealM hs C σ PUnit) := fun _
    => by
  rw [StateT.run_set]
  exact keepsQ_pure trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_modify (f : RealState C σ → RealState C σ) : KeepsS impl Inv
    (modify f : WorldRealM hs C σ PUnit) := fun _ => by
  rw [StateT.run_modify]
  exact keepsQ_pure trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_lift {α : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α} {Q : α → Prop}
    (h : KeepsQ impl Inv x Q) :
    KeepsS impl Inv (StateT.lift x : WorldRealM hs C σ α) := fun _ => by
  rw [StateT.run_lift]
  exact h.bind fun _ _ => keepsQ_pure trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_map_get {α : Type} (f : RealState C σ → α) : KeepsS impl Inv (f <$>
    (get : WorldRealM hs C σ _)) := fun _ => by
  simp only [StateT.run_map, StateT.run_get, map_pure]
  exact keepsQ_pure trivial

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsT_pure {α : Type} (a : α) : KeepsT impl Inv (pure a : StateT (TsigState C)
    (WorldRealM hs C σ) α) := fun _ =>
  keepsS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KeepsT.bind {α β : Type} {m : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f : α → StateT (TsigState C) (WorldRealM hs C σ) β}
    (h : KeepsT impl Inv m) (hf : ∀ a, KeepsT impl Inv (f a)) : KeepsT impl Inv
        (m >>= f) := fun t => by
  rw [StateT.run_bind]
  exact (h t).bind fun p => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsT_lift {α : Type} {m : WorldRealM hs C σ α} (h : KeepsS impl Inv m) :
    KeepsT impl Inv (StateT.lift m : StateT (TsigState C) (WorldRealM hs C σ) α) := fun _ => by
  rw [StateT.run_lift]
  exact h.bind fun _ => keepsS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsT_get_bind {α : Type} {f : RealState C σ → StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : ∀ s, KeepsT impl Inv (f s)) : KeepsT impl Inv (StateT.lift get >>= f) :=
  KeepsT.bind (keepsT_lift (fun _ => by rw [StateT.run_get]; exact keepsQ_pure trivial)) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program through a handler of the signing game whose calls keep `Inv` keeps `Inv`. -/
theorem KeepsT.simulateQ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (handler : QueryImpl spec' (StateT (TsigState C) (WorldRealM hs C σ)))
        (h : ∀ t, KeepsT impl Inv (handler t))
    {α : Type} (oa : OracleComp spec' α) : KeepsT impl Inv (simulateQ handler oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using keepsT_pure (impl := impl) (Inv := Inv) (σ := σ) a
  | query_bind t f ih =>
    rw [simulateQ_query_bind]
    exact (h t).bind ih

end Calculus

end Salt

/-! ## The pieces with no honest call of `SaltDraw` -/

section Quiet

variable {impl Inv} (h₁ : CallKeeps impl Inv)
include h₁

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A world program with a zero cost of honest calls of `SaltDraw` keeps `Inv`. -/
theorem keepsQ_ofCost {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (h : cost (callCharge (HonestP (SaltDraw (hs := hs)))) oa ≤ 0) :
    KeepsQ impl Inv oa fun _ => True :=
  KeepsQ.of_noCall impl Inv h₁ _ ((cost_callCharge_le_iff _ _ 0).1 h)

omit h₁ [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem hfree_salt (prims : Primitives hs C) {α : Type} (oa : OracleComp (LocalSpec hs C) α)
    (h : NoCall (TailLocal prims) oa) :
    cost (callCharge (HonestP (SaltDraw (hs := hs)))) (free oa) ≤ 0 :=
  cost_free_tail prims (saltDraw_tail prims) oa h

end Quiet

/-! ## The rest of the game with no emulated run -/

section Rest

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition)

/-- The program of each operator in a run of a tree has whole salt draws. -/
def TreeWhole : Prop :=
  ∀ (i : C.Party) (operator : OperatorState C) (tree : Tree),
    SaltWhole prims (treeProgram prims.hash K circuits settings i operator tree).run

variable {impl Inv} (h₁ : CallKeeps impl Inv) (h₂ : DrawKeeps prims impl Inv)
  (htree : TreeWhole (C := C) (E := E) prims K circuits settings)
include h₁ h₂ htree

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_treeRun (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) :
    Salt.KeepsS impl Inv (treeRun worldRoles prims.hash circuits settings D
      (treeProgram prims.hash K circuits settings) net noMonitor tree) := by
  unfold treeRun
  refine Salt.keepsS_get_bind fun s => ?_
  refine (Salt.KeepsS.bind (Salt.keepsS_lift (keepsQ_executePhase prims h₁ h₂ D net _ _ _
      fun j _ => htree j _ tree))
    fun r => Salt.KeepsS.bind (Salt.keepsS_lift (Q := fun _ => True) (KeepsQ.of_noCall impl Inv h₁ _
      (IsQueryBoundP.of_imp (honestP_of_tail prims (saltDraw_tail prims))
        (quiet_free prims _ (noCall_pure _ _))))) fun bad =>
      Salt.KeepsS.bind (Salt.keepsS_lift (Q := fun _ => True) (KeepsQ.of_noCall impl Inv h₁ _
        (IsQueryBoundP.of_imp (honestP_of_tail prims (saltDraw_tail prims))
          (quiet_voteRound prims D net _ _ fun _ _ h => isVote_bind_treeVote prims h))))
        fun v => Salt.keepsS_set _) s

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_secRuns (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, Salt.KeepsS impl Inv
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
  | 0 => Salt.keepsS_pure _
  | count + 1 => by
    have rest := keepsS_secRuns m hm net publicParam seeds dealt emu tree count
    unfold secRuns
    refine Salt.keepsS_get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h]
      refine (Salt.KeepsS.bind ?_ fun _ => rest) s
      unfold secRun
      refine Salt.keepsS_get_bind fun s' => ?_
      rw [ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _)]
      exact keepsS_treeRun prims K circuits settings D h₁ h₂ htree net tree s'
    · rw [ite_eq_right h]
      exact keepsQ_pure trivial

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] h₂ htree [DecidableEq ι] [∀ t,
    SampleableType (hs.Range t)] in
theorem Salt.keepsT_signLift {σ β : Type}
    (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β)
    (hx : ∀ st, cost (callCharge (HonestP (SaltDraw (hs := hs)))) (free (x.run st)) ≤ 0) :
    Salt.KeepsT impl Inv (signLift (σ := σ) x) := fun st =>
  Salt.keepsS_lift (keepsQ_ofCost h₁ _ (hx st))

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsT_secOracles (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (top : Tsig.TopTree) (q : Tsig.Request C) :
    Salt.KeepsT impl Inv (secOracles prims K circuits settings runLimit m D A.net publicParam seeds
      dealt emu (dealtWith prims.hash.toHash publicParam seeds dealt top) q) := by
  have htsig : ∀ q st, cost (callCharge (HonestP (SaltDraw (hs := hs)))) (free ((tsigOracles
      prims.hash.toHash (dealtWith prims.hash.toHash publicParam seeds dealt top) q).run st)) ≤ 0 :=
    Salt.cost_dealerOracles prims _ (fun oa h => hfree_salt prims oa h) publicParam seeds dealt top
  unfold secOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact Salt.keepsT_pure _
  · dsimp only
    unfold secTreeRequest
    refine (Salt.keepsT_signLift h₁ _ (htsig (.tree b))).bind fun answer => ?_
    by_cases hc : m.skip = false ∨ answer.isSome
    · simp only [hc, ↓reduceIte]
      refine (Salt.keepsT_lift (keepsS_secRuns prims K circuits settings runLimit D h₁ h₂ htree m hm
        A.net publicParam seeds dealt emu _ 1)).bind fun _ => Salt.keepsT_get_bind fun s => ?_
      split <;> exact Salt.keepsT_pure _
    · simp only [hc, ↓reduceIte]
      refine Salt.keepsT_get_bind fun s => ?_
      split <;> exact Salt.keepsT_pure _
  all_goals
    dsimp only
    unfold secSignRequest
    refine (Salt.keepsT_lift (Salt.keepsS_modify _)).bind fun _ => Salt.keepsT_get_bind fun s => ?_
    split
    · exact Salt.keepsT_signLift h₁ _ (htsig _)
    · exact Salt.keepsT_pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keepsS_secSigning (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    Salt.KeepsS impl Inv
      (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu) := by
  unfold secSigning
  refine Salt.keepsS_get_bind fun s => ?_
  cases topHolder D s with
  | none => exact keepsQ_pure trivial
  | some kt =>
    simp only
    unfold worldDealer
    simp only [bind_assoc, pure_bind]
    refine (Salt.KeepsS.bind (Salt.keepsS_lift (keepsQ_ofCost h₁ _
      (Salt.cost_dealerTree prims _ (fun oa h => hfree_salt prims oa h) _ _))) fun top => ?_) s
    refine Salt.KeepsS.bind (fun s => Salt.KeepsT.simulateQ _ (fun t => ?_) _ _ s) fun z => ?_
    · rcases t with t | q | q
      · exact Salt.keepsT_lift (Salt.keepsS_lift (keepsQ_adversary h₁ _))
      · exact keepsT_secOracles prims K circuits settings runLimit D h₁ h₂ htree m hm A publicParam
          seeds dealt emu _ q
      · rcases q with _ | state
        · exact Salt.keepsT_lift (Salt.keepsS_map_get _)
        · exact Salt.keepsT_lift (Salt.keepsS_modify _)
    · rcases z with ⟨forgery, st⟩
      exact Salt.keepsS_lift (keepsQ_ofCost h₁ _ (Salt.cost_dealerWins prims _
        (fun oa h => hfree_salt prims oa h) _ _ _ _ st forgery))

omit [Fintype E] [DecidableEq E] in
/-- `dealtRun` with no emulated run keeps `Inv`. -/
theorem keeps_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) :
    KeepsQ impl Inv (dealtRun prims K circuits settings runLimit m D A) fun _ => True := by
  unfold dealtRun
  refine (KeepsQ.of_noCall impl Inv h₁ _ (IsQueryBoundP.of_imp
    (honestP_of_tail prims (saltDraw_tail prims))
    (worldSeedGen_quiet prims D A.net))).bind fun x _ => ?_
  obtain ⟨state, publicParam, seeds, dealt, emu⟩ := x
  refine KeepsQ.bind (P := fun _ => True) ?_ fun _ _ => keepsQ_pure trivial
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine KeepsQ.bind (P := fun _ => True) ?_ fun _ _ => keepsQ_pure trivial
  unfold secRest
  refine (Salt.keepsS_get_bind fun s => ?_) _
  refine (Salt.KeepsS.bind (Salt.keepsS_lift (Q := fun _ => True) (KeepsQ.of_noCall impl Inv h₁ _
    (IsQueryBoundP.of_imp (honestP_of_tail prims (saltDraw_tail prims))
      (quiet_voteRound prims D A.net s.adversary _ fun _ _ h => isVote_map_voteSeed prims h))))
        fun v => ?_) s
  obtain ⟨state', ok⟩ := v
  exact Salt.KeepsS.bind (Salt.keepsS_set _) fun _ => Salt.KeepsS.bind (keepsS_secRuns prims K
    circuits settings runLimit D h₁ h₂ htree m hm A.net publicParam seeds dealt (committed ok emu)
      .top runLimit) fun _ => keepsS_secSigning prims K circuits settings runLimit D h₁ h₂ htree m
        hm A publicParam seeds dealt (committed ok emu)

end Rest

end ThresholdLeanXmssSecurity.DkgSecurityProof
