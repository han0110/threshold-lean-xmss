module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSeed
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Ledger
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointTransport
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAligned

/-!
# Proofs: the run of the seed lane is the actual run of the adversary with a trace

The signer of the game runs the adversary with a trace. Its log is the requests of the trace, and
the trace is the trace of `tracedImpl`. So `laneRun` is the actual run with a trace.
The bound of the seed lane then holds on each prepared run with the left marginal of `Starts`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashSpec OracleWorld SigningCacheTrace)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## The log of the signer is the requests of the trace -/

/-- **The signer of the game on the adversary with a trace.**

Its log is the requests of the trace. The trace and the state are those of `tracedImpl`. -/
theorem signerRun_withTrace {α : Type} (oa : OracleComp AdversarySpec α) (st : StateE) :
    ((simulateQ signerImpl (simulateQ traceImpl oa).run).run st).run =
      (fun z => (((z.1.1, z.2), z.1.2), Event.requests z.2)) <$>
        ((simulateQ tracedImpl oa).run st).run := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp [Event.requests]
  | query_bind t k ih =>
      simp only [signerImpl, traceImpl] at ih
      rcases t with (n | input) | q <;>
        simp [simulateQ_bind, traceImpl, eventOf, tracedImpl, signerImpl, ih, Event.requests,
          map_bind, bind_map_left, Functor.map_map, SufCma.signingOracle] <;>
        · erw [WriterT.run_monadLift']
          simp [bind_map_left]
          rfl

/-- The adversary with a trace, with the signer of the game, is `tracedImpl` with its log. -/
theorem runWithSigner_withTrace_eq {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) (st : StateE) :
    runWithSigner schemeEager (withTrace main publicKey) st =
      (fun z => ((z.1.1, z.2), Event.requests z.2)) <$>
        ((simulateQ tracedImpl (main publicKey)).run st).run := by
  rw [runWithSigner, withTrace, ← signerImpl, signerRun_withTrace, Functor.map_map]

/-! ## The run of the seed lane -/

/-- **The run of the seed lane is the actual run of the adversary with a trace.** -/
theorem laneRunIsStagedRun : LaneRunIsStagedRun := by
  intro a
  have hbody : (do
      let (publicKey, st) ← keyGenE
      let ((forgery, _), trace) ← ((simulateQ tracedImpl (a.main publicKey)).run st).run
      let won ← SufCma.checkForgery schemeEager publicKey (forgery, Event.requests trace)
      pure (st.key, publicKey, trace, forgery, won) : OracleComp OracleWorld _) =
      laneOf <$> (do
        let keys ← keyGenE
        let y ← runWithSigner schemeEager (withTrace a.main keys.1) keys.2
        let z ← checkTraced keys.1 y
        pure (keys, y, z)) := by
    simp only [map_bind, runWithSigner_withTrace_eq, bind_map_left, checkTraced, map_pure, laneOf]
  have h : laneRun a = (fun r => laneOf r.1) <$> stagedRun (withTrace a.main) checkTraced := by
    unfold laneRun SufCma.runIn
    rw [hbody]
    simp only [SufCma.randomOracleModel, pure_bind]
    change Prod.fst <$> (simulateQ HashSpec.romImpl (laneOf <$> _)).run ∅ = _
    rw [simulateQ_map, StateT.run_map, Functor.map_map, stagedRun]
  rw [h]

/-- The adversary with a trace makes the queries of the adversary, so it keeps each bound. -/
theorem isQueryBoundP_withTrace {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) (p : AdversarySpec.Domain → Prop) [DecidablePred p] (n : ℕ)
    (h : IsQueryBoundP (main publicKey) p n) : IsQueryBoundP (withTrace main publicKey) p n :=
  (isQueryBoundP_iff_of_map_eq (withTrace_erase main publicKey)).2 h

/-- **The bound of the seed lane on each prepared run with the left marginal of `Starts`.**

Its hypotheses are the left marginal of `j` and the two query bounds of the adversary. The trace
of the run is the trace of the adversary. -/
theorem seedLane_prepared_of_left (j : StartLaw)
    (hj : (Prod.fst <$> j) =ᵈ ((simulateQ HashSpec.romImpl WarmKeys).run ∅)) (q : ℕ)
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA)
    (hhash : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (hrequests : ∀ pk, IsQueryBoundP (a.main pk)
      (SufCma.IsAdversaryRequest HashSpec RequestA AnswerA) maxRequestsA) :
    Pr{let z ← preparedRun j (withTrace a.main) checkTraced}[SeedLaneEvent (laneOf z.1.1)] ≤
      ((2 * q + seedLaneConstant : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 :=
  seedLane_prepared j (publicTransport j hj) laneRunIsStagedRun seedLaneBound q a hhash hrequests

/-! ## The trace on the run with the ledger -/

/-- **The prepared run with the ledger is the one of the adversary with a trace, without the
trace.** The ledger, the log, the final cache and the view stay. -/
theorem ledgerPreparedRun_withTrace (j : StartLaw)
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA) :
    ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager) =
      (fun z => ((((z.1.1.1.1, (z.1.1.1.2.1.1.1, z.1.1.1.2.1.2), z.1.1.1.2.2), z.1.1.2), z.1.2),
        z.2)) <$> ledgerPreparedRun j (withTrace a.main) checkTraced := by
  simp only [ledgerPreparedRun, map_bind, checkTraced]
  refine bind_congr fun xv => ?_
  conv_lhs => rw [← withTrace_erase a.main xv.1.1.1]
  simp [simulateQ_map, bind_map_left]

/-- **On the run with the ledger, the log of the signer is the requests of the trace.** -/
theorem log_eq_requests_of_mem_ledgerPreparedRun {α β : Type} (j : StartLaw)
    (main : PublicKeyA → OracleComp AdversarySpec α)
    (post : PublicKeyA → (α × List Event) × SLog → OracleComp OracleWorld β)
    (z : (((((PublicKeyA × StateE) × ((α × List Event) × SLog) × β) × QueryCache HashSpec) ×
      View) × SigningCacheTrace))
    (hz : z ∈ support (ledgerPreparedRun j (withTrace main) post)) :
    z.1.1.1.2.1.2 = Event.requests z.1.1.1.2.1.1.2 := by
  simp only [ledgerPreparedRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨xv, -, w, hw, bc, -, rfl⟩ := hz
  have hmem : (((w.1.1, w.1.2.1), w.1.2.2.1), w.2) ∈ support
      ((fun z => (((z.1.1, z.1.2.1), z.1.2.2.1), z.2)) <$>
        ((simulateQ (ledgerImpl xv.2) (withTrace main xv.1.1.1)).run (xv.1.1.2, [], [])).run
          xv.1.2) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ hw
  rw [ledgerRun_erase, withTrace, signerRun_withTrace, simulateQ_map, StateT.run_map,
      Functor.map_map,
    support_map] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  simp only [Prod.mk.injEq, List.nil_append] at hy
  obtain ⟨⟨⟨h1, -⟩, h2⟩, -⟩ := hy
  rw [← h2, ← h1]

end LeanXmssStaged.CappedChain
