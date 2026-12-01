module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Represent

/-!
# The erasure of the log of the real game with the shared event, with the flag kept

The shared rest is a program with reads for each `own`. So the shared rest in `loggedWorld` from a
state with a log is the shared rest in `streamWorld` with no log, with the same win and flag.
`sharedStream` is `sharedReal` in `streamWorld` with no log, and the win and the flag of
`sharedReal` have its law.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The walk of the signing of the real game -/

section Walk

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)
variable {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A simulation in the game. -/
theorem peekRepS_simulateQ {σ κ β : Type} {spec : OracleSpec κ}
    (i₁ : QueryImpl spec (SharedM C M W σ))
    (i₂ : QueryImpl spec (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ))
    (h : ∀ t, PeekRepS prims impl view (i₁ t) (i₂ t)) (oa : OracleComp spec β) :
    PeekRepS prims impl view (simulateQ i₁ oa) (simulateQ i₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using peekRepS_pure (prims := prims) (impl := impl) (view := view) b
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The signing oracles of the real game, in the real mode. -/
theorem peekRepS_ownOracles (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (q : Tsig.Request C) :
    PeekRepS prims impl view
      (sharedOwnOracles prims K circuits settings runLimit impl view Mode.real D net publicParam
        seeds dealt emu q)
      (sharedOwnOracles prims K circuits settings runLimit peekHandler id Mode.real D net
        publicParam seeds dealt emu q) := by
  unfold sharedOwnOracles sharedLift
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact peekRepS_pure _
  · dsimp only
    refine (peekRepS_sharedRuns_real prims K circuits settings runLimit impl view D net publicParam
      seeds dealt emu _ 1).bind fun _ => peekRepS_get_bind fun s => ?_
    split
    · exact (peekRepS_inWorld _).bind fun _ => peekRepS_pure _
    · exact peekRepS_pure _
  all_goals
    dsimp only
    refine (peekRepS_modify _).bind fun _ => peekRepS_get_bind fun s => ?_
    refine (peekRepS_inWorld _).bind fun p => ?_
    rcases p with ⟨answer, log⟩
    exact (peekRepS_set _).bind fun _ => peekRepS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The signing phase of the real game, in the real mode. -/
theorem peekRepS_ownSigning (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    PeekRepS prims impl view
      (sharedSigning prims K circuits settings runLimit impl view true Mode.real D A publicParam
        seeds dealt emu)
      (sharedSigning prims K circuits settings runLimit peekHandler id true Mode.real D A
        publicParam seeds dealt emu) := by
  unfold sharedSigning
  refine peekRepS_get_bind fun s => ?_
  cases topHolder D s with
  | none => exact peekRepS_pure _
  | some out =>
    simp only [↓reduceIte]
    refine (peekRepS_simulateQ prims impl view _ _ (fun t => ?_) _).bind fun forgery => ?_
    · rcases t with t | q | q
      · exact peekRepS_inWorld _
      · exact peekRepS_ownOracles prims K circuits settings runLimit impl view D A.net publicParam
          seeds dealt emu q
      · rcases q with _ | state
        · exact peekRepS_mapGet _
        · exact peekRepS_modify _
    · exact peekRepS_get_bind fun s => peekRepS_inWorld _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The shared rest with real runs, for each `own`. -/
theorem peekRep_sharedRestOf_own (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) :
    PeekRep prims impl view (sharedRestOf prims K circuits settings runLimit impl view own D A state
      keys)
      (sharedRestOf prims K circuits settings runLimit peekHandler id own D A state keys) := by
  cases own with
  | false => exact peekRep_sharedRestOf prims K circuits settings runLimit impl view D A state keys
  | true =>
    unfold sharedRestOf sharedRest
    have h := peekRepS_get_bind (prims := prims) (impl := impl) (view := view) fun s =>
      (peekRepS_inWorld (voteRound worldRoles D A.net s.adversary fun i =>
        ((s.operators i).keys).map fun (k : Tsig.Keys C) => prims.hash.voteSeed k.publicParam)).bind
        fun (v : A.net.State × Bool) => (peekRepS_set (votedStart D s v.1 v.2)).bind fun _ =>
      (peekRepS_sharedRuns_real prims K circuits settings runLimit impl view D A.net
        (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys)
        (committed v.2 fun _ => none) .top runLimit).bind fun _ =>
          peekRepS_ownSigning prims K circuits settings runLimit impl view D A (gameParam D keys)
            (gameSeeds D keys) (fun i => (keys i).getD noKeys) (committed v.2 fun _ => none)
    exact (h (startState D state keys)).bind fun p => by
      rcases p with ⟨win, s⟩
      exact peekRep_pure _

end Walk

/-! ## The representation and the log -/

variable (prims : Primitives hs C)

/-- The shared rest with real runs as a program with reads, for each `own`. -/
def sharedProgramOf (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
    (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) : OracleComp (PeekSpec hs C) (Bool × Bool) :=
  programOf (sharedRestOf prims K circuits settings runLimit peekHandler id own D A state keys)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The representation of the shared rest for each `own`, each handler `impl` of the world over a
lawful monad and each view `view` of its state. -/
theorem sharedRestOf_eq_programOf (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
    (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)
    (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (w : W) :
    (sharedRestOf prims K circuits settings runLimit impl view own D A state keys).run' w =
      (simulateQ (withPeek prims impl view)
        (sharedProgramOf prims K circuits settings runLimit own D A state keys)).run' w :=
  run'_eq_programOf prims
    (peekRep_sharedRestOf_own prims K circuits settings runLimit impl view own D A state keys) w

omit [Fintype E] [DecidableEq E] in
/-- The shared rest in `loggedWorld` from a state with a log is the shared rest in `streamWorld`
from that state. The win and the flag are kept. -/
theorem sharedRestOf_logged_stream (K : Constants C E) (circuits : Circuits)
    (settings : Settings) (runLimit : ℕ) (own : Bool) (D : C.Coalition)
    (A : Adversary (RoSpec hs C) C E) (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C))
    (w : StreamState hs C) (log : List ι) :
    (sharedRestOf prims K circuits settings runLimit (loggedWorld prims D) Prod.fst own D A state
        keys).run' (w, log) =
      (sharedRestOf prims K circuits settings runLimit (streamWorld prims D) id own D A state
        keys).run' w := by
  rw [sharedRestOf_eq_programOf, sharedRestOf_eq_programOf, withPeek_loggedWorld, StateT.run'_eq,
    StateT.run'_eq, ← withLog_run _ peekCells _ w log, Functor.map_map]

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The game with the real seed generation and real runs with the shared event, in `streamWorld`
with no log. It is `sharedReal` with `streamWorld` in the place of `loggedWorld`. -/
def sharedStream (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    StateT (StreamState hs C) ProbComp (Bool × Bool) := do
  let (state, keys) ← simulateQ (streamWorld prims D) (realExecution D A.net setupRounds
    (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
    (fun _ => ()))
  sharedRestOf prims K circuits settings runLimit (streamWorld prims D) id own D A state keys

omit [Fintype E] [DecidableEq E] in
/-- The win and the flag of `sharedReal` from a state with a log have the law of `sharedStream` from
that state. -/
theorem sharedReal_run' (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (w : StreamState hs C) (log : List ι) :
    (sharedReal prims K circuits settings runLimit own D A).run' (w, log) =
      (sharedStream prims K circuits settings runLimit own D A).run' w := by
  unfold sharedReal sharedStream
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [loggedWorld_eq, ← withLog_run (streamWorld prims D) countedCells _ w log, bind_map_left]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨state, keys⟩, w', log'⟩
  exact sharedRestOf_logged_stream prims K circuits settings runLimit own D A state keys w' log'

omit [Fintype E] [DecidableEq E] in
/-- The probability of an event on the win and the flag of `sharedReal` is its probability on
`sharedStream` from the empty state. -/
theorem realProb_eq_stream (own : Bool) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (event : Bool × Bool → Prop) :
    realProb prims K circuits settings runLimit own D A event =
      (Pr{let r ← (sharedStream prims K circuits settings runLimit own D A).run' (∅, ∅)}[
        event r]).toReal := by
  unfold realProb
  rw [← sharedReal_run' prims K circuits settings runLimit own D A (∅, ∅) [], StateT.run'_eq,
    prEvent_map]

end ThresholdLeanXmssSecurity.DkgSecurityProof
