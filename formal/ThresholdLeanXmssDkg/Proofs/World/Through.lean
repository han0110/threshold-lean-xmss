module

public import ThresholdLeanXmssDkg.Proofs.World

/-!
# Proofs: a game through a change of oracles

A run of the executor, of a vote, of a tree and of the game through an implementation of its
oracles is the same run with the roles through that implementation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

variable {ι κ : Type} {hs : OracleSpec ι} {sp : OracleSpec κ} {C : Committee} {E : Type}
  {n : Type → Type} [Monad n] [LawfulMonad n]

/-- The roles after an implementation of their oracles. -/
def Roles.through (Ro : Roles hs (OracleComp sp)) (impl : QueryImpl sp n) : Roles hs n :=
  ⟨fun oa => simulateQ impl (Ro.adversary oa), fun oa => simulateQ impl (Ro.honest oa)⟩

theorem simulateQ_sequenceFin {κ' : Type} {spec : OracleSpec κ'} (impl : QueryImpl spec n)
    {α : Type} : ∀ {k : ℕ} (f : Fin k → OracleComp spec α),
    simulateQ impl (OverPermutation.sequenceFin f) =
      OverPermutation.sequenceFin fun i => simulateQ impl (f i)
  | 0, f => by simp [OverPermutation.sequenceFin]
  | k + 1, f => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure]
    refine bind_congr fun a => ?_
    rw [simulateQ_sequenceFin impl (fun i : Fin k => f i.succ)]

variable (impl : QueryImpl sp n) (Ro : Roles hs (OracleComp sp))

/-! ## The executor -/

section Execution

variable {γ : Type} {G : OracleSpec γ} {α : Type} (D : C.Coalition) (A : NetAdversary hs C E)

theorem simulateQ_stepRound (state : A.State) (steps : C.Party → Step hs C E G α) :
    simulateQ impl (stepRound Ro D A state steps) =
      stepRound (Ro.through impl) D A state steps := by
  simp only [stepRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  refine bind_congr fun x => ?_
  congr 2
  funext j
  cases steps j with
  | done out => rfl
  | wait outbox resume => split_ifs <;> rfl
  | call input resume => rfl

theorem simulateQ_executeRounds (fuel : ℕ) (state : A.State) (steps : C.Party → Step hs C E G α) :
    simulateQ impl (executeRounds Ro D A fuel state steps) =
      executeRounds (Ro.through impl) D A fuel state steps := by
  induction fuel generalizing state steps with
  | zero => rfl
  | succ fuel ih =>
      simp only [executeRounds]
      split_ifs
      · rfl
      · simp only [simulateQ_bind, simulateQ_stepRound, ih]

theorem simulateQ_startSteps (program : C.Party → PartyM hs C E G α) :
    simulateQ impl (startSteps Ro D program) = startSteps (Ro.through impl) D program := by
  simp only [startSteps, simulateQ_sequenceFin]
  congr 1
  funext i
  split_ifs <;> rfl

theorem simulateQ_executePhase (fuel : ℕ) (state : A.State)
    (program : C.Party → PartyM hs C E G α) :
    simulateQ impl (executePhase Ro D A fuel state program) =
      executePhase (Ro.through impl) D A fuel state program := by
  simp only [executePhase, simulateQ_bind, simulateQ_startSteps, simulateQ_executeRounds]

theorem simulateQ_voteRound (state : A.State)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    simulateQ impl (voteRound Ro D A state vote) = voteRound (Ro.through impl) D A state vote := by
  simp only [voteRound, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin]
  congr 2
  funext j
  cases vote j with
  | none => rfl
  | some hashed => split_ifs <;> rfl

end Execution

/-! ## The runs of the trees and the signing phase -/

variable (hash : Hash C (OracleComp (unifSpec + hs))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)

theorem simulateQ_treeRun (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree)
    (s : RealState C A.State) :
    simulateQ impl ((treeRun Ro hash circuits settings D program A monitor tree).run s) =
      (treeRun (Ro.through impl) hash circuits settings D program A monitor tree).run s := by
  simp only [treeRun, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc, simulateQ_voteRound,
    simulateQ_executePhase]
  rfl

theorem simulateQ_treeRuns (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree)
    (count : ℕ) (s : RealState C A.State) :
    simulateQ impl
        ((treeRuns Ro hash circuits settings D runLimit program A monitor tree count).run s) =
      (treeRuns (Ro.through impl) hash circuits settings D runLimit program A monitor tree
        count).run s := by
  induction count generalizing s with
  | zero => simp [treeRuns]
  | succ count ih =>
      simp only [treeRuns, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_bind, simulateQ_bind, simulateQ_treeRun, ih]
      · simp

theorem simulateQ_signRequest {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) (s : RealState C σ) :
    simulateQ impl ((signRequest Ro hash D i leafIndex request).run s) =
      (signRequest (Ro.through impl) hash D i leafIndex request).run s := by
  simp only [signRequest, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_modify, simulateQ_bind, pure_bind, bind_assoc]
  rfl

theorem simulateQ_treeRequest (A : NetAdversary hs C E) (monitor : TreeMonitor hs C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C A.State) :
    simulateQ impl
        ((treeRequest Ro hash circuits settings D runLimit program A monitor b).run s) =
      (treeRequest (Ro.through impl) hash circuits settings D runLimit program A monitor b).run
        s := by
  simp only [treeRequest, StateT.run_bind, StateT.run_get, simulateQ_bind, simulateQ_treeRuns,
    pure_bind]
  refine bind_congr fun x => ?_
  split
  · simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, pure_bind, bind_assoc]
    rfl
  · simp

theorem simulateQ_realOracles (A : NetAdversary hs C E) (monitor : TreeMonitor hs C)
    (request : Tsig.Request C) (s : RealState C A.State) :
    simulateQ impl
        ((realOracles Ro hash circuits settings D runLimit program A monitor request).run s) =
      (realOracles (Ro.through impl) hash circuits settings D runLimit program A monitor
        request).run s := by
  cases request with
  | corrupt i => rfl
  | tree b =>
      exact simulateQ_treeRequest impl Ro hash circuits settings D runLimit program A monitor b s
  | round1 i J leafIndex message => exact simulateQ_signRequest impl Ro hash D i leafIndex _ s
  | round2 i J leafIndex message parts =>
      exact simulateQ_signRequest impl Ro hash D i leafIndex _ s

/-- A stateful simulation through a change of oracles, from the same fact for each query. -/
theorem simulateQ_run_simulateQ {κ₀ : Type} {sp₀ : OracleSpec κ₀} {σ α : Type}
    (so : QueryImpl sp₀ (StateT σ (OracleComp sp))) (so' : QueryImpl sp₀ (StateT σ n))
    (h : ∀ t s, simulateQ impl ((so t).run s) = (so' t).run s) (oa : OracleComp sp₀ α) (s : σ) :
    simulateQ impl ((simulateQ so oa).run s) = (simulateQ so' oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, h]
      exact bind_congr fun x => ih x.1 x.2

theorem simulateQ_forgeImpl (A : Adversary hs C E) (monitor : TreeMonitor hs C)
    (t : ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain)
    (s : RealState C A.net.State) :
    simulateQ impl
        ((forgeImpl Ro hash circuits settings D runLimit program A monitor t).run s) =
      (forgeImpl (Ro.through impl) hash circuits settings D runLimit program A monitor t).run
        s := by
  rcases t with t | request | _ | state
  · simp [forgeImpl, Roles.through]
  · exact simulateQ_realOracles impl Ro hash circuits settings D runLimit program A.net monitor
      request s
  · change simulateQ impl (StateT.run ((·.adversary) <$> (get : RealM C A.net.State _ _)) s) =
      StateT.run ((·.adversary) <$> (get : RealM C A.net.State _ _)) s
    simp only [StateT.run_map, StateT.run_get, map_pure, simulateQ_pure]
  · change simulateQ impl (StateT.run (modify _ : RealM C A.net.State _ _) s) =
      StateT.run (modify _ : RealM C A.net.State _ _) s
    simp only [StateT.run_modify, simulateQ_pure]

theorem simulateQ_signingPhase (A : Adversary hs C E) (monitor : TreeMonitor hs C)
    (s : RealState C A.net.State) :
    simulateQ impl
        ((signingPhase Ro hash circuits settings D runLimit program A monitor).run s) =
      (signingPhase (Ro.through impl) hash circuits settings D runLimit program A monitor).run
        s := by
  simp only [signingPhase, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, simulateQ_bind, simulateQ_pure,
      pure_bind,
      simulateQ_run_simulateQ impl _ _
        (simulateQ_forgeImpl impl Ro hash circuits settings D runLimit program A monitor)]
    rfl

/-- The game through an implementation of its oracles is the game with the roles through it. -/
theorem simulateQ_gameRun (A : Adversary hs C E) (monitor : TreeMonitor hs C) :
    simulateQ impl (gameRun Ro hash circuits settings D runLimit program A monitor) =
      gameRun (Ro.through impl) hash circuits settings D runLimit program A monitor := by
  simp only [gameRun, StateT.run_bind, simulateQ_bind, simulateQ_pure, simulateQ_executePhase,
    simulateQ_voteRound, simulateQ_treeRuns, simulateQ_signingPhase]
  rfl

/-- The honest run through an implementation of its oracles is the honest run with the roles
through it. -/
theorem simulateQ_honestRun (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ impl (honestRun Ro hash circuits settings runLimit program b) =
      honestRun (Ro.through impl) hash circuits settings runLimit program b := by
  have h := simulateQ_executePhase impl Ro (noCoalition (C := C))
    (honestNet : NetAdversary hs C E) setupRounds ()
    fun i => (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))
  simp only [honestRun, StateT.run_bind, simulateQ_bind, simulateQ_pure, h, simulateQ_voteRound,
    simulateQ_treeRuns]

end ThresholdLeanXmss.Dkg
