module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Cost
public import ThresholdLeanXmssDkg.Proofs.Bounds

/-!
# The cost bound of the forger of the setup

The forger `reductionIn w` costs at most the budget `q` of the adversary plus
`dkgOverhead runLimit C`, for a charge `rc` that charges no corruption and no tree request. The
potential `runsPotential` pays for the runs that each tree may still make. The bound holds under
`WorldCost` of the world and `ProgramCost` of the emulated operators.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The charges -/

/-- The charge of a call of the emulated setup. A hash call costs one. -/
def setupCharge : SetupSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The charge of a query of the forger, with the charge `rc` of a request to the operators. -/
def forgerCharge (rc : Tsig.Request C → ℕ) : (ForgerSpec C).Domain → ℕ
  | .inl t => setupCharge t
  | .inr request => rc request

/-- The charge of a call of the adversary in the world of the forger. A hash call costs one. -/
def advCharge (hs : OracleSpec ι) (C : Committee) : (unifSpec + StreamWorld hs C).Domain → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- The charge of a local call of an emulated operator, `fwd x` for a hash call `x`. -/
def honestCharge (hs : OracleSpec ι) (C : Committee) (fwd : ι → ℕ) :
    (unifSpec + StreamWorld hs C).Domain → ℕ
  | .inr (.inl x) => fwd x
  | _ => 0

/-- The charge of a query of `forge`, with the charge `rc` of a request. -/
def forgeCharge (rc : Tsig.Request C → ℕ) {σ : Type} :
    ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).Domain → ℕ
  | .inl (.inr _) => 1
  | .inr (.inl request) => rc request
  | _ => 0

/-- The charge `rc` of a request charges no corruption and no tree request. -/
def RequestCharge (rc : Tsig.Request C → ℕ) : Prop :=
  (∀ i, rc (.corrupt i) = 0) ∧ ∀ b, rc (.tree b) = 0

/-- The cost of the emulated setup. -/
abbrev SCost {α : Type} (m : SetupM C α) (k : α → ℕ∞) (B : ℕ∞) : Prop :=
  StCost (fun t => (setupCharge t : ℕ∞)) m k B

/-- The cost of a step of the forger. -/
abbrev FCost (rc : Tsig.Request C → ℕ) {α : Type} (m : TableM C α) (k : α → ℕ∞) (B : ℕ∞) :
    Prop :=
  StCost (fun t => (forgerCharge rc t : ℕ∞)) m k B

/-! ## The emulated setup in the monad of the forger -/

theorem costWith_simulateQ_toForger (rc : Tsig.Request C → ℕ) {α : Type}
    (x : OracleComp SetupSpec α) (k : α → ℕ∞) :
    costWith (fun t => (forgerCharge rc t : ℕ∞)) (simulateQ (toForger (C := C)) x) k =
      costWith (fun t => (setupCharge t : ℕ∞)) x k := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t f ih =>
    rw [simulateQ_query_bind, costWith_query_bind]
    change costWith _ (liftM ((ForgerSpec C).query (.inl t)) >>= fun u =>
      simulateQ toForger (f u)) k = _
    rw [costWith_query_bind]
    simp only [ih]
    rfl

theorem FCost.liftSetup (rc : Tsig.Request C → ℕ) {α : Type} {x : SetupM C α} {k : α → ℕ∞}
    {B : ℕ∞} (h : SCost x k B) : FCost rc (Dkg.liftSetup x) k B := fun s => by
  change costWith _ (simulateQ toForger (x.run s)) _ ≤ B
  rw [costWith_simulateQ_toForger]
  exact h s

theorem RedCost.liftRuns (rc : Tsig.Request C → ℕ) {σ : Type} {x : RealM C σ (SetupM C) Unit}
    {k : Unit → RealState C σ → ℕ∞} {Φ : RealState C σ → ℕ∞}
    (h : RedCost (fun t => (setupCharge t : ℕ∞)) x k Φ) :
    RedCost (fun t => (forgerCharge rc t : ℕ∞)) (Dkg.liftRuns x) k Φ := fun s =>
  FCost.liftSetup rc (h s)

theorem FCost.operatorCall (rc : Tsig.Request C → ℕ) (request : Tsig.Request C) :
    FCost rc (Dkg.operatorCall request) (fun _ => 0) (rc request) :=
  StCost.lift ((cost_query_le (spec := ForgerSpec C) (c := fun t => (forgerCharge rc t : ℕ∞))
    (.inr request)).trans le_rfl)

/-- A private sample costs nothing in the emulated setup. -/
theorem cost_liftM_prob {α : Type} (p : ProbComp α) :
    cost (fun t => (setupCharge t : ℕ∞)) (liftM p : OracleComp SetupSpec α) ≤ 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : (liftM (liftM (OracleSpec.query t) >>= k : ProbComp α) : OracleComp SetupSpec α) =
        (liftM (SetupSpec.query (.inl t)) : OracleComp SetupSpec _) >>= fun u =>
          (liftM (k u) : OracleComp SetupSpec α) := by
      simp only [liftM, monadLift_bind]
      rfl
    rw [e]
    exact (cost_bind_le_add (n := 0) (m := 0)
      ((cost_query_le (c := fun t => (setupCharge t : ℕ∞)) _).trans (by simp [setupCharge]))
        ih).trans (by simp)


/-- A private sample of an emulated operator costs nothing. -/
theorem cost_liftComp_honest (fwd : ι → ℕ) {α : Type} (p : ProbComp α) :
    cost (fun t => (honestCharge hs C fwd t : ℕ∞)) (liftComp p (unifSpec + StreamWorld hs C))
      ≤ 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => exact cost_pure_le _ _ _
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (unifSpec + StreamWorld hs C) =
        (liftM ((unifSpec + StreamWorld hs C).query (.inl t)) :
          OracleComp (unifSpec + StreamWorld hs C) _) >>= fun u =>
            liftComp (k u) (unifSpec + StreamWorld hs C) := by
      rw [liftComp_bind]
      rfl
    rw [e]
    exact (cost_bind_le_add (n := 0) (m := 0)
      ((cost_query_le (c := fun t => (honestCharge hs C fwd t : ℕ∞)) _).trans
        (by simp [honestCharge])) ih).trans (by simp)

/-! ## The worlds -/

section World

variable (w : ForgerWorld hs C) (fwd : ι → ℕ)

/-- The calls of world `w` cost nothing for coins, at most one for a hash call of the adversary,
and at most `fwd x` for a hash call `x` of an emulated operator. -/
def WorldCost : Prop :=
  (∀ b n s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call b (.inl n)).run s) ≤ 0) ∧
  (∀ x s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call true (.inr x)).run s) ≤ 1) ∧
  (∀ x s, cost (fun t => (setupCharge t : ℕ∞)) ((w.call false (.inr x)).run s) ≤ fwd x)

theorem streamCall_stream_cost (b : Bool) (x : StreamInput C) :
    SCost (w.streamCall b (.inr (.inr x))) (fun _ => 0) 0 := fun s => by
  change cost _ ((w.streamCall b (.inr (.inr x))).run s) ≤ 0
  simp only [ForgerWorld.streamCall, StateT.run_mk]
  exact (cost_bind_le_add (cost_liftM_prob _) fun p => by
    rcases p with ⟨y, streams⟩
    exact cost_pure_le _ _ 0).trans (by simp)

variable {w fwd}

theorem streamCall_true_cost (hw : WorldCost w fwd) (t : (unifSpec + StreamWorld hs C).Domain) :
    SCost (w.streamCall true t) (fun _ => 0) (advCharge hs C t) := by
  rcases t with n | x | x
  · exact fun s => (hw.1 true n s).trans zero_le
  · exact fun s => (hw.2.1 x s).trans (by simp [advCharge])
  · exact (streamCall_stream_cost w true x).mono (fun _ => le_rfl) zero_le

theorem streamCall_false_cost (hw : WorldCost w fwd) (t : (unifSpec + StreamWorld hs C).Domain) :
    SCost (w.streamCall false t) (fun _ => 0) (honestCharge hs C fwd t) := by
  rcases t with n | x | x
  · exact fun s => (hw.1 false n s).trans zero_le
  · exact fun s => (hw.2.2 x s).trans (by simp [honestCharge])
  · exact (streamCall_stream_cost w false x).mono (fun _ => le_rfl) zero_le

theorem roles_adversary_cost (hw : WorldCost w fwd) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) β) (k : β → ℕ∞) :
    SCost (w.roles.adversary oa) k (costWith (fun t => (advCharge hs C t : ℕ∞)) oa k) :=
  StCost.simulateQ _ _ (streamCall_true_cost hw) k oa

theorem roles_honest_cost (hw : WorldCost w fwd) {β : Type}
    (oa : OracleComp (unifSpec + StreamWorld hs C) β) (k : β → ℕ∞) :
    SCost (w.roles.honest oa) k (costWith (fun t => (honestCharge hs C fwd t : ℕ∞)) oa k) :=
  StCost.simulateQ _ _ (streamCall_false_cost hw) k oa

end World

/-! ## The programs of the emulated operators -/

/-- The forwarded calls of one emulated operator in one run of a tree. -/
def operatorCalls (C : Committee) : Tree → ℕ
  | .top => 2 * termCount C * treePoints .top + 2 ^ (LAYER_HEIGHT + 1) - 1
  | .bottom b => 2 * termCount C * treePoints (.bottom b) + 2 ^ (LAYER_HEIGHT + 2) + 3 * V

theorem treeReductionCalls_eq (tree : Tree) :
    treeReductionCalls C tree = C.n * operatorCalls C tree := by
  cases tree <;> rfl

section Forger

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ) (D : C.Coalition)

/-- The seed generation and the votes of an emulated operator forward no call, and its program in
a run of `tree` forwards at most `operatorCalls C tree` calls. -/
def ProgramCost {κ : Type} {hs' : OracleSpec κ} (hash : Hash C (OracleComp (unifSpec + hs')))
    (hc : (unifSpec + hs').Domain → ℕ) : Prop :=
  (∀ (i : C.Party) (parts : Parts C),
    cost (partyCharge (E := E) hc) (seedGenWith hash i parts : PartyM hs' C E RealSpec _).run ≤ 0) ∧
  (∀ (publicParam : PublicParam) (seeds : C.Term → Seed) (openings : List (List (List Bit)))
      (randomizer : Randomizer) (i : C.Party) (operator : OperatorState C) (tree : Tree),
    cost (partyCharge hc) (emulatedProgram hash K circuits settings
      (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) randomizer i
        operator tree).run ≤ operatorCalls C tree) ∧
  (∀ (tree : Tree) (output : TreeOutput) (vote : OracleComp (unifSpec + hs') Seed),
    treeVote hash tree output = some vote → cost (fun t => (hc t : ℕ∞)) vote ≤ 0) ∧
  (∀ publicParam, cost (fun t => (hc t : ℕ∞)) (hash.voteSeed publicParam) ≤ 0)

/-! ## The potential of the runs -/

/-- The cost of one run of `tree` and its vote with `step` calls of the adversary in each round. -/
def perRun (step : ℕ) (tree : Tree) : ℕ :=
  (treeFuel circuits settings + 1) * step + C.n * operatorCalls C tree

/-- The cost of the runs that each tree may still make after `runs` runs. -/
def runsPotential (step : ℕ) (runs : Tree → ℕ) : ℕ :=
  (runLimit - runs .top) * perRun (C := C) circuits settings step .top +
    ∑ b : Fin (2 ^ LAYER_HEIGHT), (runLimit - runs (.bottom b)) *
      perRun (C := C) circuits settings step (.bottom b)

theorem perRun_add_runsPotential (step : ℕ) (runs : Tree → ℕ) (tree : Tree)
    (h : runs tree < runLimit) :
    perRun (C := C) circuits settings step tree +
      runsPotential (C := C) circuits settings runLimit step
        (Function.update runs tree (runs tree + 1)) =
      runsPotential (C := C) circuits settings runLimit step runs := by
  have key : ∀ r P : ℕ, r < runLimit → P + (runLimit - (r + 1)) * P = (runLimit - r) * P :=
    fun r P hr => by
      rw [show runLimit - r = runLimit - (r + 1) + 1 by omega, add_mul, one_mul, add_comm]
  unfold runsPotential
  cases tree with
  | top =>
    have hb : ∀ b : Fin (2 ^ LAYER_HEIGHT),
        Function.update runs Tree.top (runs .top + 1) (.bottom b) = runs (.bottom b) :=
      fun b => Function.update_of_ne (by simp) _ _
    simp only [Function.update_self, hb]
    rw [← add_assoc, key _ _ h]
  | bottom b0 =>
    have ht : Function.update runs (Tree.bottom b0) (runs (.bottom b0) + 1) .top = runs .top :=
      Function.update_of_ne (by simp) _ _
    rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ b0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b0), Function.update_self]
    have hs : ∀ b ∈ Finset.univ.erase b0,
        (runLimit - Function.update runs (Tree.bottom b0) (runs (.bottom b0) + 1) (.bottom b)) *
          perRun (C := C) circuits settings step (.bottom b) =
        (runLimit - runs (.bottom b)) * perRun (C := C) circuits settings step (.bottom b) :=
      fun b hb => by rw [Function.update_of_ne (by simpa using Finset.ne_of_mem_erase hb)]
    rw [Finset.sum_congr rfl hs, ← key _ _ h]
    ring

/-! ## The runs of the trees -/

section Runs

variable {w : ForgerWorld hs C} {fwd : ι → ℕ} (hw : WorldCost w fwd)
  (hprog : ProgramCost K circuits settings D (w.emulatedHash D) (honestCharge hs C fwd))
  (A : NetAdversary (StreamWorld hs C) C E) (step : ℕ)
  (hround : ∀ state sent, cost (fun t => (advCharge hs C t : ℕ∞)) (A.round state sent) ≤ step)

omit [Field E] [Algebra Bit E] in
include hw hround in
/-- A vote costs one round of the adversary when the votes of the emulated operators forward no
call. -/
theorem voteRound_cost (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + StreamWorld hs C) Seed))
    (hvote : ∀ j v, vote j = some v → cost (fun t => (honestCharge hs C fwd t : ℕ∞)) v ≤ 0)
    (R : ℕ∞) :
    SCost (voteRound w.roles D A state vote) (fun _ => R) (step + R) := by
  unfold voteRound
  refine StCost.bind (K := fun _ => step + R)
    (((StCost.sequenceFin (fun _ => 0) _ (fun _ => 0) fun j => ?_).frame (step + R)).mono
      (fun _ => le_of_eq (by rw [Finset.sum_const_zero, zero_add]))
      (le_of_eq (by rw [Finset.sum_const_zero, zero_add]))) fun honest => ?_
  · split
    · rename_i v hv
      split_ifs
      · exact StCost.pure _ _
      · exact (roles_honest_cost hw _ _).mono (fun _ => le_rfl) (cost_map_le _ (hvote j v hv))
    · exact StCost.pure _ _
  refine StCost.bind (K := fun _ => R) ((roles_adversary_cost hw _ _).mono (fun _ => le_rfl)
    ((costWith_le_cost_add _ _).trans (add_le_add (hround _ _) iSup_const_le))) fun r => ?_
  exact StCost.pure _ _

include hw hprog hround in
/-- One emulated run of `tree` and its vote cost `perRun`. -/
theorem emulatedRun_cost (openings : List (List (List Bit))) (randomizer : Randomizer)
    (tree : Tree) :
    RedCost (fun t => (setupCharge t : ℕ∞))
      (emulatedRun (w.emulatedHash D) K circuits settings D w.roles A openings randomizer tree)
      (fun _ s => (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞))
      (fun s => (perRun (C := C) circuits settings step tree +
        runsPotential (C := C) circuits settings runLimit step
          (Function.update s.runs tree (s.runs tree + 1)) : ℕ)) := by
  unfold emulatedRun
  refine RedCost.get_bind fun s => ?_
  dsimp only
  rw [StateT.run_bind]
  refine StCost.bind (K := fun _ => step + (runsPotential (C := C) circuits settings runLimit step
      (Function.update s.runs tree (s.runs tree + 1)) : ℕ∞))
    ((RedCost.lift (k := fun _ _ => step + (runsPotential (C := C) circuits settings runLimit step
        (Function.update s.runs tree (s.runs tree + 1)) : ℕ∞))
      (Φ := fun _ => ((perRun (C := C) circuits settings step tree +
        runsPotential (C := C) circuits settings runLimit step
          (Function.update s.runs tree (s.runs tree + 1)) : ℕ) : ℕ∞)) fun _ => ?_) s)
    fun p => ?_
  rotate_left
  · obtain ⟨state, outputs⟩ := p
    dsimp only
    rw [StateT.run_bind]
    refine StCost.bind ((RedCost.lift (k := fun _ _ => (runsPotential (C := C) circuits settings
      runLimit step (Function.update s.runs tree (s.runs tree + 1)) : ℕ∞))
        fun _ => voteRound_cost D hw A step hround _ _ (fun j v h => ?_) _) _) fun r => ?_
    · obtain ⟨output, -, hv⟩ := Option.bind_eq_some_iff.1 h
      exact hprog.2.2.1 _ _ _ hv
    obtain ⟨state', ok⟩ := r
    exact StCost.pure _ _
  refine ((executePhase_cost (roles_adversary_cost hw) (roles_honest_cost hw) D A step hround
    (treeFuel circuits settings) s.adversary _ (fun _ => (operatorCalls C tree : ℕ∞))
    fun j _ => hprog.2.1 _ _ _ _ _ _ _).frame _).mono (fun _ => le_of_eq (zero_add _).symm)
      (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, perRun]
  push_cast
  ring

include hw hprog hround in
/-- The emulated runs of a tree spend the potential of their runs. -/
theorem emulatedRuns_cost (openings : List (List (List Bit))) (randomizer : Randomizer)
    (tree : Tree) :
    ∀ count, RedCost (fun t => (setupCharge t : ℕ∞))
      (emulatedRuns (w.emulatedHash D) K circuits settings D w.roles runLimit A openings
        randomizer tree count)
      (fun _ s => (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞))
      (fun s => runsPotential (C := C) circuits settings runLimit step s.runs)
  | 0 => RedCost.pure _ _
  | count + 1 => by
    unfold emulatedRuns
    refine RedCost.get_bind fun s => ?_
    split_ifs with h
    · have hlt : s.runs tree < runLimit := by
        cases tree with
        | top => exact h.1
        | bottom b => exact h.2.1
      refine ((RedCost.bind (emulatedRun_cost K circuits settings runLimit D hw hprog A step
        hround openings randomizer tree) fun _ => emulatedRuns_cost openings randomizer tree
          count) s).mono (fun _ => le_rfl) (le_of_eq ?_)
      exact_mod_cast perRun_add_runsPotential circuits settings runLimit step s.runs tree hlt
    · exact StCost.pure _ _

omit [Field E] [Algebra Bit E] in
/-- A signing request costs the charge of its request to the operators. -/
theorem emulatedSignRequest_cost {σ : Type} (rc : Tsig.Request C → ℕ) (i : C.Party)
    (leafIndex : LeafIndex) (request : Tsig.Request C) (Ψ : (Tree → ℕ) → ℕ∞) :
    RedCost (fun t => (forgerCharge rc t : ℕ∞))
      (emulatedSignRequest i leafIndex request : RealM C σ (TableM C) _)
      (fun _ s => Ψ s.runs) (fun s => (rc request : ℕ∞) + Ψ s.runs) := by
  unfold emulatedSignRequest
  refine RedCost.bind (K := fun _ s => (rc request : ℕ∞) + Ψ s.runs) (RedCost.modify _ _)
    fun _ => RedCost.get_bind fun s => ?_
  split
  · exact (RedCost.lift (k := fun _ s' => Ψ s'.runs) (Φ := fun s' => (rc request : ℕ∞) + Ψ s'.runs)
      (fun s' => ((FCost.operatorCall rc request).frame (Ψ s'.runs)).mono
        (fun _ => le_of_eq (zero_add _).symm) le_rfl)) s
  · exact (StCost.pure _ _).mono (fun _ => le_rfl) le_add_self

attribute [local irreducible] LAYER_HEIGHT in
include hw hprog hround in
/-- A call of `forge` costs at most its charge and the drop of the potential of the runs. -/
theorem forgeOracles_cost (rc : Tsig.Request C → ℕ)
    (t : ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)).Domain) :
    RedCost (fun t => (forgerCharge rc t : ℕ∞))
      (forgeOracles w D K circuits settings runLimit A t)
      (fun _ s => (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞))
      (fun s => (forgeCharge rc t : ℕ∞) +
        runsPotential (C := C) circuits settings runLimit step s.runs) := by
  rcases t with (n | x) | ((i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩) | (_ | state))
  · exact RedCost.lift fun s => ((FCost.liftSetup rc (k := fun _ => 0) (B := 0)
      fun u => (hw.1 true n u)).frame
      _).mono (fun _ => le_of_eq (zero_add _).symm) (add_le_add zero_le le_rfl)
  · exact RedCost.lift fun s => ((FCost.liftSetup rc (k := fun _ => 0) (B := 1)
      fun u => (hw.2.1 x u)).frame _).mono (fun _ => le_of_eq (zero_add _).symm)
      (add_le_add (by exact_mod_cast (le_of_eq rfl : 1 ≤ forgeCharge (hs := hs) (σ := A.State) rc
        (.inl (.inr x)))) le_rfl)
  · exact (RedCost.pure _ _).mono (fun _ _ => le_rfl) fun _ => le_add_self
  · unfold forgeOracles emulatedTreeRequest
    dsimp only
    refine RedCost.bind (K := fun _ s =>
      (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞))
      (RedCost.lift fun s => ((FCost.operatorCall rc (.tree b)).frame _).mono
        (fun _ => le_of_eq (zero_add _).symm) (add_le_add (le_of_eq rfl) le_rfl))
      fun dealt => ?_
    rcases dealt with _ | ⟨tree, ρ⟩
    · refine RedCost.get_bind fun s => ?_
      cases heldBottom D s.operators b <;> exact StCost.pure _ _
    · refine RedCost.bind (RedCost.liftRuns rc (emulatedRuns_cost K circuits settings runLimit D hw
        hprog A step hround _ _ _ 1)) fun _ => RedCost.get_bind fun s => ?_
      cases heldBottom D s.operators b <;> exact StCost.pure _ _
  · exact emulatedSignRequest_cost rc i e (.round1 i J e message)
      fun runs => (runsPotential (C := C) circuits settings runLimit step runs : ℕ∞)
  · exact emulatedSignRequest_cost rc i e (.round2 i J e message parts)
      fun runs => (runsPotential (C := C) circuits settings runLimit step runs : ℕ∞)
  · intro s
    exact (StCost.pure _ _).mono (fun _ => le_rfl) le_add_self
  · exact (RedCost.modify _ _).mono (fun _ _ => le_rfl) fun _ => le_add_self

end Runs

/-! ## The seed generation and the setup -/

theorem stCost_of_cost {σ κ κ' β : Type} {spec : OracleSpec.{0, 0} κ}
    {spec' : OracleSpec.{0, 0} κ'} {c : κ → ℕ∞} {m : StateT σ (OracleComp spec) β}
    {c' : κ' → ℕ∞} {oa : OracleComp spec' β} {b X : ℕ∞}
    (h : ∀ k, StCost c m k (costWith c' oa k)) (hb : cost c' oa ≤ b) :
    StCost c m (fun _ => X) (b + X) :=
  (h _).mono (fun _ => le_rfl) ((costWith_le_cost_add _ _).trans (add_le_add hb iSup_const_le))

theorem StCost.mapM_const {σ κ γ β : Type} {spec : OracleSpec.{0, 0} κ} {c : κ → ℕ∞} (X : ℕ∞)
    (f : γ → StateT σ (OracleComp spec) β) (hf : ∀ a, StCost c (f a) (fun _ => X) X) :
    ∀ xs : List γ, StCost c (xs.mapM f) (fun _ => X) X
  | [] => StCost.pure _ _
  | a :: xs => by
    rw [List.mapM_cons]
    exact StCost.bind (hf a) fun _ => StCost.bind (StCost.mapM_const X f hf xs) fun _ =>
      StCost.pure _ _

section Setup

variable {w : ForgerWorld hs C} {fwd : ι → ℕ} (hw : WorldCost w fwd)
  (hprog : ProgramCost K circuits settings D (w.emulatedHash D) (honestCharge hs C fwd))
  (A : NetAdversary (StreamWorld hs C) C E) (start step : ℕ)
  (hstart : cost (fun t => (advCharge hs C t : ℕ∞)) A.start ≤ start)
  (hround : ∀ state sent, cost (fun t => (advCharge hs C t : ℕ∞)) (A.round state sent) ≤ step)

include hw hprog hround in
/-- The seed generation costs `setupRounds` rounds of the adversary. -/
theorem seedGenEmulation_cost (publicParam : PublicParam)
    (corrupt : C.Party → Option (Tsig.Keys C)) (state : A.State) (R : ℕ∞) :
    SCost (seedGenEmulation w D publicParam corrupt A state) (fun _ => R)
      (setupRounds * step + R) := by
  unfold seedGenEmulation
  refine StCost.bind (K := fun _ => (setupRounds * step : ℕ∞) + R)
    ((stCost_of_cost (roles_honest_cost hw _) (cost_liftComp_honest fwd _)).mono (fun _ => le_rfl)
      (le_of_eq (zero_add _))) fun parts => ?_
  refine StCost.bind (K := fun st => ∑ j, rest (honestCharge hs C fwd) (st j) +
      ((setupRounds * step : ℕ∞) + R))
    (((startSteps_cost (roles_honest_cost hw) D _).frame _).mono (fun _ => le_rfl) ?_)
    fun steps => ?_
  · refine (add_le_add (Finset.sum_le_sum (g := fun _ => (0 : ℕ∞)) fun j _ => ?_) le_rfl).trans
      (le_of_eq (by rw [Finset.sum_const_zero, zero_add]))
    split_ifs
    · exact le_rfl
    · exact hprog.1 _ _
  refine StCost.bind (K := fun r => ∑ j, rest (honestCharge hs C fwd) (r.2.1 j) +
      (((setupRounds - 1 : ℕ) * step : ℕ∞) + R))
    (((stepRound_cost (roles_adversary_cost hw) (roles_honest_cost hw) D A step hround _ _).frame
      _).mono (fun _ => le_rfl) (le_of_eq ?_)) fun r => ?_
  · simp only [setupRounds]
    push_cast
    ring
  obtain ⟨state', steps', sent⟩ := r
  dsimp only
  refine StCost.bind (StCost.get _ _ fun _ => le_rfl) fun s => ?_
  refine StCost.bind ((stCost_of_cost (roles_honest_cost hw _) ?_).mono (fun _ => le_rfl)
    (le_of_eq (zero_add _))) fun high => ?_
  · exact cost_liftComp_honest fwd ($ᵗ BitVec 256)
  refine StCost.bind (StCost.modify _ _) fun _ => ?_
  refine ((executeRounds_cost (roles_adversary_cost hw) (roles_honest_cost hw) D A step hround _
    _ _).frame R).mono (fun _ => le_of_eq (zero_add _).symm) (le_of_eq ?_)
  ring

include hw hprog hstart hround in
/-- The emulated setup costs the start, `setupRounds + 1` rounds and the potential of the runs. -/
theorem setupPhase_cost (out : Tsig.PublicOutput) (corrupt : C.Party → Option (Tsig.Keys C))
    (F : ℕ∞) :
    SCost (setupPhase w D K circuits settings runLimit A out corrupt)
      (fun s => (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞) + F)
      (((start + (setupRounds + 1) * step : ℕ) : ℕ∞) +
        ((runsPotential (C := C) circuits settings runLimit step (fun _ => 0) : ℕ∞) + F)) := by
  unfold setupPhase
  refine StCost.bind (K := fun _ => ((setupRounds * step + step : ℕ) : ℕ∞) +
      ((runsPotential (C := C) circuits settings runLimit step (fun _ => 0) : ℕ∞) + F))
    ((stCost_of_cost (roles_adversary_cost hw _) hstart).mono (fun _ => le_rfl)
      (le_of_eq (by push_cast; ring))) fun state => ?_
  refine StCost.bind (K := fun _ => (step : ℕ∞) +
      ((runsPotential (C := C) circuits settings runLimit step (fun _ => 0) : ℕ∞) + F))
    ((seedGenEmulation_cost K circuits settings D hw hprog A step hround _ _ _ _).mono
      (fun _ => le_rfl) (le_of_eq (by push_cast; ring))) fun p => ?_
  obtain ⟨state, keys⟩ := p
  refine StCost.bind (voteRound_cost D hw A step hround _ _ (fun j v h => ?_) _) fun r => ?_
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hprog.2.2.2 _
  obtain ⟨state', ok⟩ := r
  refine StCost.map _ ?_
  exact ((emulatedRuns_cost K circuits settings runLimit D hw hprog A step hround _ _ .top
    runLimit).frame F) _

end Setup

omit [Field E] [Algebra Bit E] in
/-- The corruption requests cost nothing under a request charge with no cost for a corruption. -/
theorem corruptPhase_cost (rc : Tsig.Request C → ℕ) (hrc : RequestCharge rc) (X : ℕ∞) :
    FCost rc (corruptPhase D) (fun _ => X) X := by
  unfold corruptPhase
  refine StCost.bind (StCost.mapM_const X _ (fun i => ?_) _) fun _ => StCost.pure _ _
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte]
    exact ((FCost.operatorCall rc (.corrupt i)).frame X).mono (fun _ => le_of_eq (zero_add _).symm)
      (le_of_eq (by rw [hrc.1 i, Nat.cast_zero, zero_add]))
  · simp only [hi, ↓reduceIte]
    exact StCost.pure _ _

attribute [local irreducible] LAYER_HEIGHT in
/-- The budget of the adversary and the potential at the start pay the forger. -/
theorem runsPotential_zero_le (step start forge q : ℕ)
    (hq : start + gameRounds circuits settings runLimit * step + forge ≤ q) :
    start + (setupRounds + 1) * step +
      (runsPotential (C := C) circuits settings runLimit step (fun _ => 0) + forge) ≤
      q + dkgOverhead runLimit C := by
  have hsum : ∑ b : Fin (2 ^ LAYER_HEIGHT), treeReductionCalls C (.bottom b) =
      ∑ b : Fin (2 ^ LAYER_HEIGHT), C.n * operatorCalls C (.bottom b) :=
    Finset.sum_congr rfl fun b _ => treeReductionCalls_eq _
  have key : runsPotential (C := C) circuits settings runLimit step (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * (treeFuel circuits settings + 1) * step +
        dkgOverhead runLimit C := by
    unfold runsPotential perRun dkgOverhead
    rw [hsum, treeReductionCalls_eq]
    simp only [Nat.sub_zero, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [key]
  unfold gameRounds at hq
  nlinarith

attribute [local irreducible] LAYER_HEIGHT in
/-- The cost bound of the forger in world `w` from the costs of the adversary. -/
theorem reductionIn_cost {w : ForgerWorld hs C} {fwd : ι → ℕ} (hw : WorldCost w fwd)
    (hprog : ProgramCost K circuits settings D (w.emulatedHash D) (honestCharge hs C fwd))
    (rc : Tsig.Request C → ℕ) (hrc : RequestCharge rc) (A : Adversary hs C E)
    (start step forge q : ℕ)
    (hq : start + gameRounds circuits settings runLimit * step + forge ≤ q)
    (hstart : cost (fun t => (advCharge hs C t : ℕ∞)) A.liftStreams.net.start ≤ start)
    (hround : ∀ state sent,
      cost (fun t => (advCharge hs C t : ℕ∞)) (A.liftStreams.net.round state sent) ≤ step)
    (hforge : ∀ out, cost (fun t => (forgeCharge (hs := hs) rc t : ℕ∞)) (A.forge out) ≤ forge)
    (out : Tsig.PublicOutput) :
    cost (fun t => (forgerCharge rc t : ℕ∞))
      ((reductionIn w D K circuits settings runLimit A).main out) ≤ q + dkgOverhead runLimit C := by
  unfold reductionIn
  dsimp only
  rw [StateT.run'_eq]
  refine cost_map_le _ ((StCost.cost_le (B := ((start + (setupRounds + 1) * step : ℕ) : ℕ∞) +
    ((runsPotential (C := C) circuits settings runLimit step (fun _ => 0) : ℕ∞) + forge)) ?_
      _).trans ?_)
  rotate_left
  · exact_mod_cast runsPotential_zero_le circuits settings runLimit step start forge q hq
  refine StCost.bind (corruptPhase_cost D rc hrc _) fun corrupt => ?_
  refine StCost.bind (K := fun s =>
      (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞) + forge)
    (FCost.liftSetup rc (setupPhase_cost K circuits settings runLimit D hw hprog _ start step
      hstart hround out corrupt forge)) fun s => ?_
  split
  · exact (StCost.pure _ _).mono (fun _ => le_rfl) zero_le
  · rw [StateT.run'_eq]
    refine StCost.map _ ?_
    exact ((RedCost.simulateQ _ (fun t => (forgeCharge (hs := hs) rc t : ℕ∞))
      (fun s => (runsPotential (C := C) circuits settings runLimit step s.runs : ℕ∞))
      (forgeOracles_cost K circuits settings runLimit D hw hprog _ step hround rc) (A.forge out))
        s).mono (fun _ => zero_le) ((add_le_add (hforge out) le_rfl).trans
          (le_of_eq (add_comm _ _)))

end Forger

end ThresholdLeanXmssSecurity.DkgSecurityProof
