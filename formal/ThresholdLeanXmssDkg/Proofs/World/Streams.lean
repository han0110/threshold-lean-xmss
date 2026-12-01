module

public import ThresholdLeanXmssDkg.Proofs.World.Bridge

/-!
# Proofs: the stream advantage in the world

The reduction to the streams under the hidden keys on a game in the world over the stream
oracle, and its agreement with the reduction of the claims.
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

/-- A run with a state under a map of the state, from the same fact for each query. -/
theorem run_simulateQ_map_state {κ : Type} {spec : OracleSpec κ} {n : Type → Type} [Monad n]
    [LawfulMonad n] {σ τ α : Type} (g : σ → τ) (Jp : QueryImpl spec (StateT τ n))
    (Ji : QueryImpl spec (StateT σ n))
    (h : ∀ t s, (Jp t).run (g s) = (fun z => (z.1, g z.2)) <$> (Ji t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ Jp oa).run (g s) = (fun z => (z.1, g z.2)) <$> (simulateQ Ji oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, h, bind_map_left, map_bind]
      exact bind_congr fun z => ih z.1 z.2

section Streams

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)

/-- A step on the cache as a step of the reduction to the streams. -/
def liftStream {α : Type} (oa : StateT hs.QueryCache ProbComp α) :
    StateT hs.QueryCache (OracleComp (StreamSpec C)) α :=
  StateT.mk fun s => liftComp (oa.run s) (StreamSpec C)

/-- The local oracles of the reduction of the claims.
The hash oracles are lazy on the cache, and each query to the stream oracle goes to the PRF
oracle. -/
def streamImpl : QueryImpl (unifSpec + StreamWorld hs C)
    (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun t => match t with
    | .inl n => StateT.lift (query (spec := StreamSpec C) (.inl n))
    | .inr (.inl x) => StateT.mk fun cache =>
        liftComp ((hs.randomOracle x).run cache) (StreamSpec C)
    | .inr (.inr s) => StateT.lift (query (spec := StreamSpec C) (.inr s))

theorem prgReduction_eq (cache : hs.QueryCache)
    (game : OracleComp (unifSpec + StreamWorld hs C) Bool) :
    prgReduction cache game = (simulateQ (streamImpl (C := C)) game).run' cache := rfl

/-- The local oracles of the world of the reduction.
`H` is the world on the cache, and each query to the stream oracle goes to the PRF oracle. -/
def World.streamAnswer : QueryImpl (unifSpec + StreamWorld hs C)
    (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun t => match t with
    | .inl n => StateT.lift (query (spec := StreamSpec C) (.inl n))
    | .inr (.inl x) => liftStream (hashAnswer fixed x)
    | .inr (.inr s) => StateT.lift (query (spec := StreamSpec C) (.inr s))

/-- A programming query in the world of the reduction.
A stream has no programming. -/
def World.streamProgram : QueryImpl (ProgramSpec (StreamWorld hs C))
    (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  fun x => match x with
    | ⟨.inl t, u⟩ => liftStream (programAnswer fixed ⟨t, u⟩)
    | ⟨.inr _, _⟩ => pure false

/-- The world of the reduction, namely both copies and the programming. -/
abbrev World.streamWorld : QueryImpl (WorldSpec (StreamWorld hs C))
    (StateT hs.QueryCache (OracleComp (StreamSpec C))) :=
  (World.streamAnswer (C := C) fixed + World.streamProgram (C := C) fixed) +
    World.streamAnswer (C := C) fixed

/-- The reduction to `hiddenStreams` on a game in the world over the stream oracle (CDI05).
It runs `game`, and each stream under a key that `D` lacks comes from the PRF oracle. -/
def World.prgReduction (game : OracleComp (WorldSpec (StreamWorld hs C)) Bool) :
    PRFScheme.PRFAdversary (StreamInput C) Bit :=
  (simulateQ (World.streamWorld (C := C) fixed) game).run' ∅

/-- The multi-key PRF advantage of `World.prgReduction` on `game`, for AES-128 under the keys that
`D` lacks. -/
def World.streamAdvantage (aes : Aes) (game : OracleComp (WorldSpec (StreamWorld hs C)) Bool) : ℝ :=
  (PRFScheme.prfAdvantage (hiddenStreams aes) (World.prgReduction fixed game)).toReal

/-- One answer of the reduction of the claims from the table is one answer of the world of the
reduction. -/
theorem run_streamImpl_withTable (t : (unifSpec + StreamWorld hs C).Domain) (s : hs.QueryCache) :
    (streamImpl (C := C) t).run (withTable fixed s) =
      (fun z => (z.1, withTable fixed z.2)) <$> (World.streamAnswer (C := C) fixed t).run s := by
  rcases t with n | x | q
  · simp [streamImpl, World.streamAnswer]
  · have h := run_romImpl_withTable fixed (.inr x) s
    change (hs.randomOracle x).run (withTable fixed s) = _ <$> (hashAnswer fixed x).run s at h
    change liftComp ((hs.randomOracle x).run (withTable fixed s)) (StreamSpec C) =
      _ <$> liftComp ((hashAnswer fixed x).run s) (StreamSpec C)
    rw [h, liftComp_map]
    rfl
  · simp [streamImpl, World.streamAnswer]

/-- The reduction on a game in the world is the reduction of the claims on the game of the
claims, for each game that the roles carry. -/
theorem World.prgReduction_eq_of_through (oa : OracleComp (WorldSpec (StreamWorld hs C)) Bool)
    (game : OracleComp (unifSpec + StreamWorld hs C) Bool)
    (h : simulateQ (World.streamWorld (C := C) fixed) oa =
      simulateQ (World.streamAnswer (C := C) fixed) game) :
    World.prgReduction fixed oa = Dkg.prgReduction fixed game := by
  have ht := run_simulateQ_map_state (withTable fixed) (streamImpl (C := C))
    (World.streamAnswer fixed) (run_streamImpl_withTable fixed) game ∅
  rw [withTable_empty] at ht
  rw [World.prgReduction, Dkg.prgReduction_eq, h, StateT.run'_eq, StateT.run'_eq, ht,
    Functor.map_map]

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (circuits : Circuits)
  (settings : Settings) (D : C.Coalition) (runLimit : ℕ) [Field E] [Algebra Bit E]
  (K : Constants C E)

/-- The stream advantage of the signing game with the real DKG is the stream advantage of its
game in the world. -/
theorem streamAdvantage_dkgGame (aes : Aes) (real : Hash C (OracleComp (unifSpec + hs)))
    (A : Adversary hs C E) :
    streamAdvantage aes real fixed D
        (fun h => dkgGame h circuits settings D runLimit K A.liftStreams) =
      World.streamAdvantage fixed aes
        (dkgTsigGame (hiddenHash real D) circuits settings D runLimit K A.liftStreams) := by
  rw [streamAdvantage, World.streamAdvantage, World.prgReduction_eq_of_through]
  rw [dkgTsigGame, dkgTsigRun, dkgGame, simulateQ_map, simulateQ_map, simulateQ_gameRun,
    World.streamWorld, through_worldRoles, ← simulateQ_gameRun]

/-- The stream advantage of the game of the trees is the stream advantage of its game in the
world. -/
theorem streamAdvantage_dkgTreeGame (aes : Aes) (real : Hash C (OracleComp (unifSpec + hs)))
    (A : Adversary hs C E) :
    streamAdvantage aes real fixed D
        (fun h => dkgTreeGame h circuits settings D runLimit K A.liftStreams) =
      World.streamAdvantage fixed aes
        (World.dkgTreeGame (hiddenHash real D) circuits settings D runLimit K
          A.liftStreams) := by
  rw [streamAdvantage, World.streamAdvantage, World.prgReduction_eq_of_through]
  rw [World.dkgTreeGame, dkgTsigRun, dkgTreeGame, simulateQ_map, simulateQ_map,
    simulateQ_gameRun, World.streamWorld, through_worldRoles, ← simulateQ_gameRun]

end Streams

/-! ## The streams of the game as queries -/

section Inline

/-- An answer to each query of the stream world on the oracles of the claims.
A query to the stream oracle gets the stream of `real` under its key. -/
def inlineStreams (real : Hash C (OracleComp (unifSpec + hs))) :
    QueryImpl (unifSpec + StreamWorld hs C) (OracleComp (unifSpec + hs)) :=
  fun t => match t with
    | .inl n => liftM ((unifSpec + hs).query (.inl n))
    | .inr (.inl x) => liftM ((unifSpec + hs).query (.inr x))
    | .inr (.inr s) => real.stream s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2

end Inline

/-! ## The world with the streams as queries -/

section StreamLocal

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (fixed : hs.QueryCache)
  (real : Hash C (OracleComp (unifSpec + hs)))

/-- The local oracles of the world over the stream oracle.
`H` is the world on the cache, and a stream query gets the stream of `real` on that cache. -/
def World.streamLocal : QueryImpl (unifSpec + StreamWorld hs C) (StateT hs.QueryCache ProbComp) :=
  fun t => simulateQ (localAnswer fixed) (inlineStreams real t)

theorem simulateQ_streamLocal {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α) :
    simulateQ (World.streamLocal fixed real) oa =
      simulateQ (localAnswer fixed) (simulateQ (inlineStreams real) oa) :=
  (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oa).symm

/-- A game over the stream oracle in the world where a stream query gets the stream of `real`,
for each programming `P`.
If the game with its streams answered by `real` is `game`, then its run in that world is the run
of `game` in the lazy model from the table. -/
theorem run'_streamLocal_gameRun
    (P : QueryImpl (ProgramSpec (StreamWorld hs C)) (StateT hs.QueryCache ProbComp))
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (circuits : Circuits)
    (settings : Settings) (D : C.Coalition) (runLimit : ℕ)
    (program : C.Party → OperatorState C → Tree → PartyM (StreamWorld hs C) C E RealSpec TreeOutput)
    (A : Adversary (StreamWorld hs C) C E) (monitor : TreeMonitor (StreamWorld hs C) C)
    {β : Type} (f : Bool × Bool × RealState C A.net.State → β)
    (game : OracleComp (unifSpec + hs) β)
    (h : simulateQ (inlineStreams real)
      (f <$> gameRun publicRoles hash circuits settings D runLimit program A monitor) = game) :
    (simulateQ ((World.streamLocal fixed real + P) + World.streamLocal fixed real)
        (f <$> gameRun worldRoles hash circuits settings D runLimit program A monitor)).run' ∅ =
      runIn (lazyFrom fixed) game := by
  rw [simulateQ_map, simulateQ_gameRun, through_worldRoles, ← simulateQ_gameRun, ← simulateQ_map,
    simulateQ_streamLocal, h, run'_simulateQ_localAnswer]

end StreamLocal

end ThresholdLeanXmss.Dkg
