module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Stages

/-!
# Facts for the two stages of `DealerFirstForger`

`worldDealer_replay` states that after a run of the top tree of the dealer, `worldDealer` gives the
same dealer from each larger world and changes no state. `worldAdversaryCall_run` states that a call
of `A` in the world of the forger is `observe` with the log of the setup calls.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- After a run of the top tree of the dealer, `worldDealer` gives the dealer of that run from each
larger world, and changes no state. -/
theorem worldDealer_replay [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (D : C.Coalition)
    {σ : Type} (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (w : StreamState hs C) (z : Tsig.TopTree × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (dealerTop prims publicParam seeds)).run w))
    (w' : StreamState hs C) (hle : z.2 ≤ w') (s : RealState C σ) :
    (simulateQ (streamWorld prims D) ((worldDealer prims (σ := σ) publicParam seeds dealt).run s)).run
        w' = pure ((dealtWith prims.hash.toHash publicParam seeds dealt z.1, s), w') := by
  rw [worldDealer_run, simulateQ_map, StateT.run_map,
    show (simulateQ (streamWorld prims D) (dealerTop prims publicParam seeds)).run w' =
      freeRun prims D (Tsig.topTree (roHash prims) publicParam seeds) w' from rfl,
    freeRun_replay_eq prims D _ w z hz w' hle]
  simp

theorem observe_bind {α β : Type} (oa : OracleComp (LocalSpec hs C) α)
    (f : α → OracleComp (LocalSpec hs C) β) :
    observe (oa >>= f) =
      observe oa >>= fun r => (fun r' => (r'.1, r.2 ++ r'.2)) <$> observe (f r.1) := by
  simp [observe, WriterT.run_bind]

theorem worldAdversaryCall_query (t : (LocalSpec hs C).Domain) (log : CallLog hs)
    (st : TsigState C) :
    ((worldAdversaryCall prims t).run log).run st =
      (fun r => ((r.1, log ++ r.2.filter fun e => isSetupCell prims e.1), st)) <$>
        observe (liftM (OracleSpec.query t) : OracleComp (LocalSpec hs C) _) := by
  rcases t with n | q | x
  · simp [worldAdversaryCall, toWorld, StateT.run_lift, observe]
  · by_cases hq : isSetupCell prims q = true
    · simp [worldAdversaryCall, toWorld, StateT.run_lift, observe, hq]
    · simp [worldAdversaryCall, toWorld, StateT.run_lift, observe, hq]
  · simp [worldAdversaryCall, toWorld, StateT.run_lift, observe]

/-- A call of `A` in the world of the forger is `observe`, with the setup calls of its log appended
to the log of the state. -/
theorem worldAdversaryCall_run {α : Type} (oa : OracleComp (LocalSpec hs C) α) (log : CallLog hs)
    (st : TsigState C) :
    ((simulateQ (worldAdversaryCall prims) oa).run log).run st =
      (fun r => ((r.1, log ++ r.2.filter fun e => isSetupCell prims e.1), st)) <$> observe oa := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => simp [observe]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [StateT.run_bind, StateT.run_bind, worldAdversaryCall_query, observe_bind]
    simp only [bind_map_left, map_bind, ih, Functor.map_map, List.filter_append, List.append_assoc]

/-- A call of an emulated operator in the world of the forger is a free call, with no change of
the state. -/
theorem worldHonestCall_run {α : Type} (oa : OracleComp (LocalSpec hs C) α) (log : CallLog hs)
    (st : TsigState C) :
    ((simulateQ worldHonestCall oa).run log).run st = (fun a => ((a, log), st)) <$> free oa := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [StateT.run_bind, StateT.run_bind, free_bind]
    simp [worldHonestCall, toWorld, StateT.run_lift, ih, free]

theorem findSome?_filter_of {α β : Type} (f : α → Option β) (p : α → Bool)
    (h : ∀ x, p x = false → f x = none) (l : List α) :
    (l.filter p).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a
    · simp [hp, ih, h a hp]
    · simp [hp, ih, List.findSome?_cons]

/-- The reveals that `extractReveal` reads are setup calls, so the log of the setup calls gives the
same reveals. -/
theorem extractReveal_filter {E : Type} (phase : Phase) (calls : CallLog hs)
    (sent : C.Party → C.Party → Option (Msg E)) (j i : C.Party) :
    extractReveal prims phase (calls.filter fun e => isSetupCell prims e.1) sent j i =
      extractReveal prims phase calls sent j i := by
  unfold extractReveal
  rw [findSome?_filter_of]
  intro e he
  have hn : setupEntry prims e = none := by
    unfold setupEntry
    rw [dite_eq_right]
    simpa [isSetupCell] using he
  simp [hn]

end ThresholdLeanXmssSecurity.DkgSecurityProof
