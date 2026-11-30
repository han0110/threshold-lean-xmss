module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.EndpointObligation
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneFull
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedExactFirstLaneBound

/-!
# Proofs: the public right-hand program of the staged signer

The program answers each request of the adversary from a public start and from reveals.
It reads the hidden chain values only by the oracle `reveal`, so each read is in its trace.
The start of the program has a law that is independent of the hidden table.
The coupling statements have the form of `relTriple_simulateQ_bind_bounded_firstLane`.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (AdaptiveRevealMonitor.State.empty ChainIndex
    Concrete.CacheReplay.signWithEncoding Concrete.CacheReplay.topPartFromCache
    Concrete.CacheView.encodingHash Concrete.bottomRoot Concrete.honestKeygenFrom
    Concrete.samplePublicParameter Digest Encoding FirstLaneOracleSimulation.ActionTrace
    FirstLaneOracleSimulation.ActionTrace.chainActions FirstLaneOracleSimulation.CombinedHit
    FirstLaneOracleSimulation.ObservedAction FirstLaneOracleSimulation.eagerExperiment
    FirstLaneOracleSimulation.eagerTraceImpl FirstLaneOracleSimulation.enforceHazardTrace
    FirstLaneOracleSimulation.hazardCount FirstLaneOracleSimulation.liftProbComp Forgery HashInput
    HashOutput HashSpec LeafIndex OracleWorld Randomness RevealProbeOracleSimulation.ActionTrace
    RevealProbeOracleSimulation.ObservedAction.probe RevealProbeOracleSimulation.emitObservedTrace
    Signature TargetSum.decodeDigest TopIndex chainEndpointDigit encodingInputLeafIndex?
    relTriple_simulateQ_bind_bounded_firstLane topKeyOf uniformHashOutput)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability hiding Forgery

/-! ## The public start -/

/-- The public start of the right-hand program.

The view is the view of `globalHighDirectKeygen`, whose chain values are not those of the table.
The words are the full answers at the top bases and at the commitments. -/
structure RightStart where
  view : View
  edgeHigh : GlobalChainEdgeIndex → Digest
  seeds : SeedTable
  topWords : TopIndex → HashOutput
  commitmentWords : Fin UInt32.size → HashOutput

/-- The ideal key of the right-hand program. It has the parameter, the seeds and no chain start. -/
def RightStart.key (r : RightStart) : IdealKey :=
  ⟨ofParam r.view.secretKey.parameter, fun _ _ _ => ⟨0, 0, 0, 0⟩,
    fun layer e => HashSig.ofDigestLanes (r.seeds (Layer.isTop layer, e.toFin))⟩

/-- The input of the top base of bottom tree `b`, with the root of the view. -/
noncomputable def RightStart.topBaseInput (r : RightStart) (b : TopIndex) : HashInput :=
  baseInput r.key.publicParam .top (ofTopIndex b) (r.key.seed .top (ofTopIndex b))
    (ofDigest (Concrete.bottomRoot r.view.cache r.view.secretKey b)).toArray

/-- The entries of the warm cache that the model key generation does not make. -/
noncomputable def RightStart.side (r : RightStart) : QueryCache HashSpec :=
  HashSig.cacheFin
    (HashSig.cacheFin ∅ (commitmentInputs r.key.publicParam r.key) r.commitmentWords)
    r.topBaseInput r.topWords

noncomputable instance : SampleableType (TopIndex → HashOutput) :=
  SampleableType.ofFintype (TopIndex → HashOutput)

/-- **The law of the public start.** It draws no value of the hidden table.

It is `globalHighDirectKeygen` with each top base as the first half of a uniform word. -/
noncomputable def rightStartLaw : ProbComp RightStart := do
  let parameter ← Concrete.samplePublicParameter
  let material ← programmedGlobalChainTrajectoryMaterial parameter
  let edgeHigh ← independentGlobalChainHigh
  let topWords ← $ᵗ (TopIndex → HashOutput)
  let run ← (simulateQ randomOracle (Concrete.honestKeygenFrom parameter material.1
    fun b => toRandomness (Xmss.halfOf 0 (HashSig.ofOutputLanes (topWords b))))).run material.2.2
  let seeds ← $ᵗ SeedTable
  let commitmentWords ← $ᵗ (Fin UInt32.size → HashOutput)
  pure ⟨({ start := material.1, table := globalChainTrajectoryMaterialTable material, run := run } :
    CoupledGlobalChainKeygenView).toProgrammedView parameter, edgeHigh, seeds, topWords,
    commitmentWords⟩

/-- **The view and the edges of the public start have the law of `globalHighDirectKeygen`.** -/
def RightStartKeygen : Prop :=
  (fun r : RightStart => (r.view, r.edgeHigh)) <$> rightStartLaw =ᵈ globalHighDirectKeygen

/-- The start of the source matches a public start and a hidden table. -/
def StartMatches (z : Input × View) (r : RightStart) (table : GlobalChainValueIndex → Digest) :
    Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation z.2 ((r.view, table), r.edgeHigh) ∧
  r.view ∈ support trajectoryProgrammedGlobalChainKeygen ∧
  z.1.1.2.key.publicParam = r.key.publicParam ∧ z.1.1.2.key.seed = r.key.seed ∧
  (∀ e : Fin UInt32.size, z.1.1.1.commitments[e] =
    Xmss.halfOf 0 (HashSig.ofOutputLanes (r.commitmentWords e))) ∧
  (∀ input, z.2.cache input = none → z.1.2 input = r.side input) ∧
  ∀ input, z.2.cache input ≠ none → r.side input = none

/-- **The joint start.** The start law couples with a public start and an independent table.

The right side draws the table after the public start, so the public start has no hidden value. -/
def JointStart (j : StartLaw) : Prop :=
  RelTriple j
    (do let r ← rightStartLaw
        let table ← independentGlobalChainValueTable
        pure (r, table))
    fun z y => StartMatches z y.1 y.2

/-! ## The state and the binding -/

/-- The state of the right-hand program. It has no chain start and no value of the left view. -/
structure RightState where
  bound : Xmss.LeafIndex → Option Xmss.Message
  found : Xmss.LeafIndex → Option Found
  log : SLog
  causal : GlobalCausalHashState

/-- The search of a binding, from the ideal key alone. -/
def searchOfKey {m : Type → Type} [Monad m] (H : Array UInt64 → m Hash.Keccak.Lanes4)
    (key : IdealKey) (e : Xmss.LeafIndex) (message : Xmss.Message) : m (Option Found) := do
  let base ← Xmss.randomizerBase key.publicParam (key.prf H) .bottom e message.toArray
  Xmss.Internal.findCodeword H key.publicParam .bottom e message.toArray base 0
    Xmss.Constants.MAX_RANDOMIZER_TRIALS

/-- The search of the signer reads only the ideal key of its state. -/
theorem search_eq_searchOfKey {m : Type → Type} [Monad m] (H : Array UInt64 → m Hash.Keccak.Lanes4)
    (st : StateA) (e : Xmss.LeafIndex) (message : Xmss.Message) :
    search H st e message = searchOfKey H st.key e message := rfl

/-- The draws of a request other than `tree`, from the public state. -/
noncomputable def rightBindingDraws (r : RightStart) (s : RightState) :
    RequestA → OracleComp OracleWorld
      ((Xmss.LeafIndex → Option Xmss.Message) × (Xmss.LeafIndex → Option Found))
  | .opening e m | .sign e m =>
      if (s.bound e).any (· != m) ∨ s.bound e = some m then pure (s.bound, s.found)
      else (fun f => (Function.update s.bound e (some m), Function.update s.found e f)) <$>
        liftM (searchOfKey Xmss.Unforgeability.H r.key e m)
  | _ => pure (s.bound, s.found)

/-- The hash of the signer in the world of the monitor.

A cached input has its answer. A new trial digest is a sign attempt of the encoding monitor.
Each other new input has a uniform answer. No case reads the hidden table. -/
noncomputable def rightSignerImpl (r : RightStart) :
    QueryImpl OracleWorld (StateT GlobalCausalHashState (OracleComp GlobalFirstLaneWorld))
  | .inl n => globalFirstLaneUniformImpl n
  | .inr input => fun state =>
      match state.cache input with
      | some output => pure (output, state)
      | none =>
          match encodingInputLeafIndex? r.view.secretKey.parameter input with
          | some leafIndex => globalFirstLaneFreshEncodingQuery .sign leafIndex input state
          | none => do
              let output ← FirstLaneOracleSimulation.liftProbComp uniformHashOutput
              pure (output, state.setCache (state.cache.cacheQuery input output))

/-! ## The answers -/

/-- The reveals of a list of coordinates that the state does not have yet. -/
noncomputable def revealNew (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    OracleComp GlobalFirstLaneWorld GlobalCausalHashState :=
  (fun x => x.2) <$> globalFirstLaneLiftRevealProbe
    ((revealGlobalIndices (indices.filter fun index => (state.revealed index).isNone)).run state)

/-- The public data of bottom tree `b`, with its chain values from the reveals. -/
noncomputable def rightTreeData (r : RightStart)
    (revealed : GlobalChainValueIndex → Option Digest) (b : TopIndex)
    (topEncoding : Encoding) : TreeData :=
  ⟨Vector.ofFn fun k => ofChains fun i =>
      (revealed (i, .inl (leafOfTreeKey b ⟨k.val, k.isLt⟩), chainEndpointDigit)).getD 0,
    ofDigest (Concrete.bottomRoot r.view.cache r.view.secretKey b),
    ofLayerSig { Concrete.CacheReplay.topPartFromCache r.view.cache r.view.secretKey b with
      chainValue := fun i => (revealed (i, .inr b, topEncoding i)).getD 0 },
    r.key.seed .top (ofTopIndex b)⟩

/-- The coordinates that a signature at leaf `e` with the codeword `encoding` gives out. -/
noncomputable def rightSignIndices (r : RightStart) (e : LeafIndex) (encoding : Encoding) :
    List GlobalChainValueIndex :=
  (Finset.univ.filter fun index : GlobalChainValueIndex =>
    index.2.1 = .inl e ∧ encoding index.1 ≤ index.2.2).toList ++
  (match r.view.secretKey.topSigned (topKeyOf e) with
    | some (_, topEncoding) => (Finset.univ.filter fun index : GlobalChainValueIndex =>
        index.2.1 = .inr (topKeyOf e) ∧ topEncoding index.1 ≤ index.2.2).toList
    | none => [])

/-- The signature at leaf `e`, with its chain values from the reveals.

The paths and the top randomizer come from the view. -/
noncomputable def rightSignature (r : RightStart)
    (revealed : GlobalChainValueIndex → Option Digest) (e : LeafIndex) (ρ : Randomness)
    (encoding : Encoding) : Signature :=
  let decoy := Concrete.CacheReplay.signWithEncoding r.view.cache r.view.secretKey e ρ encoding
  { decoy with
    chainValue := fun i => (revealed (i, .inl e, encoding i)).getD 0
    top := { decoy.top with
      chainValue := fun i =>
        match r.view.secretKey.topSigned (topKeyOf e) with
        | some (_, topEncoding) => (revealed (i, .inr (topKeyOf e), topEncoding i)).getD 0
        | none => 0 } }

/-- **The answer of the right-hand program to one request.** -/
noncomputable def rightAnswer (r : RightStart) (s : RightState) (q : RequestA) :
    OracleComp GlobalFirstLaneWorld (Option AnswerA × RightState) :=
  match q with
  | .tree b =>
      match r.view.secretKey.topSigned b with
      | none => pure (none, s)
      | some signed => do
          let causal ← revealNew (treeReleaseIndices r.view.secretKey b) s.causal
          pure (some (.tree (rightTreeData r causal.revealed b signed.2)), { s with causal })
  | .opening e m => do
      let d ← (simulateQ (rightSignerImpl r) (rightBindingDraws r s q)).run s.causal
      pure (if (s.bound e).any (· != m) then none else some (.opening e (r.key.seed .bottom e)),
        { s with bound := d.1.1, found := d.1.2, causal := d.2 })
  | .find e m =>
      pure (if s.bound e = some m then (s.found e).map fun f => .found f.1 f.2 else none, s)
  | .sign e m => do
      let d ← (simulateQ (rightSignerImpl r) (rightBindingDraws r s q)).run s.causal
      let next : RightState := { s with bound := d.1.1, found := d.1.2, causal := d.2 }
      let i := toLeafIndex e
      if (s.bound e).any (· != m) ∨ (r.view.secretKey.topSigned (topKeyOf i)).isNone then
        pure (none, next)
      else
        match next.found e with
        | none => pure (none, next)
        | some f => do
            let encoding : Encoding := fun k => f.2[k.val]
            let causal ← revealNew (rightSignIndices r i encoding) next.causal
            pure (some (.signature (ofSignature i
              (rightSignature r causal.revealed i (toRandomness f.1) encoding))),
              { next with causal })

/-- **The oracles of the adversary in the right-hand program.**

An own hash call is the call of the old public program. A request appends its entry to the log. -/
noncomputable def rightImpl (r : RightStart) :
    QueryImpl (OracleWorld + SufCma.SigningSpec RequestA AnswerA)
      (StateT RightState (OracleComp GlobalFirstLaneWorld))
  | .inl t => fun s => (fun x => (x.1, { s with causal := x.2 })) <$>
      globalFirstLaneOracleExecution r.view r.edgeHigh t s.causal
  | .inr q => fun s => (fun x => (x.1, { x.2 with log := s.log ++ [⟨q, x.1⟩] })) <$>
      rightAnswer r s q

/-! ## The start, the end and the whole program -/

/-- The first state of the right-hand program. It reveals the ends of the top chains. -/
noncomputable def rightInitial (r : RightStart) : OracleComp GlobalFirstLaneWorld RightState :=
  let s := globalFilteredCausalKeygenState r.view
  (fun causal => ⟨fun _ => none, fun _ => none, [], causal⟩) <$> revealNew topEndIndices
    { s with cache := QueryCache.ofFn fun input => (s.cache input).orElse fun _ => r.side input }

/-- The public key that the right-hand program gives to the adversary. -/
noncomputable def rightPublicKey (r : RightStart) (s : RightState) : PublicKeyA :=
  ⟨ofPublicKey r.view.publicKey,
    Vector.ofFn fun b => ofChains fun i =>
      (s.causal.revealed (i, .inr ⟨b.val, b.isLt⟩, chainEndpointDigit)).getD 0,
    Vector.ofFn fun e => Xmss.halfOf 0 (HashSig.ofOutputLanes (r.commitmentWords e))⟩

/-- The final probes of a forged signature with the decode `x` of its bottom digest. -/
def SignatureProbes (g : Forgery) (x : Encoding) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  (List.ofFn fun i : ChainIndex => RevealProbeOracleSimulation.ObservedAction.probe
    (i, .inl g.leafIndex, x i) (g.signature.chainValue i)) ++ globalForgeryTopProbeTrace g

/-- The final probes of the right-hand program, from the decode in its own cache. -/
noncomputable def rightProbes (r : RightStart) (cache : QueryCache HashSpec)
    (y : SufCma.Forgery Xmss.Message AnswerA) (won : Bool) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  match won, y.signature with
  | true, .signature s =>
      let g : Forgery := ⟨toLeafIndex s.leafIndex, toMessage y.message, toSignature s⟩
      match TargetSum.decodeDigest (Concrete.CacheView.encodingHash cache
          r.view.secretKey.parameter g.leafIndex (g.message, g.signature.randomness)) with
      | some x => SignatureProbes g x
      | none => []
  | _, _ => []

/-- The result of the end is the forgery with the log, and the win bit. -/
abbrev RightResult := (SufCma.Forgery Xmss.Message AnswerA × SLog) × Bool

/-- **The end of the right-hand program.** It runs the check of the forgery on its own cache. -/
noncomputable def rightFinish (r : RightStart) (pk : PublicKeyA)
    (y : SufCma.Forgery Xmss.Message AnswerA) (s : RightState) :
    OracleComp GlobalFirstLaneWorld (RightResult × RightState) :=
  (fun checked => (((y, s.log), checked.1), { s with causal := checked.2 })) <$>
    (simulateQ (globalFirstLaneVerifierImpl r.view r.edgeHigh)
      (SufCma.checkForgery schemeEager pk (y, s.log))).run s.causal

/-- The final probes of a result of the right-hand program. -/
noncomputable def rightResultProbes (r : RightStart) (z : RightResult × RightState) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  rightProbes r z.2.causal.cache z.1.1.1 z.1.2

/-- **The right-hand program.** Its only argument is the adversary.

It draws the public start, runs the adversary and the check, then makes the final probes. -/
noncomputable def rightProgram
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA) :
    OracleComp GlobalFirstLaneWorld (RightStart × (RightResult × RightState)) := do
  let r ← FirstLaneOracleSimulation.liftProbComp rightStartLaw
  let s ← rightInitial r
  let x ← (simulateQ (rightImpl r) (a.main (rightPublicKey r s))).run s
  let z ← rightFinish r (rightPublicKey r s) x.1 x.2
  let _ ← globalFirstLaneLiftRevealProbe
    (RevealProbeOracleSimulation.emitObservedTrace (rightResultProbes r z))
  pure (r, z)

/-! ## The coupling -/

/-- The state of the eager game is the state of the signer, the log and the cache. -/
abbrev LeftState := (StateE × SLog) × QueryCache HashSpec

/-- The oracles of the adversary in the eager game, as one step on `LeftState`. -/
noncomputable def leftImpl :
    QueryImpl (OracleWorld + SufCma.SigningSpec RequestA AnswerA) (StateT LeftState ProbComp)
  | .inl t => fun s => (fun x => (x.1, (s.1, x.2))) <$> (HashSpec.romImpl t).run s.2
  | .inr q => fun s => (fun x => (x.1.1, ((x.1.2, s.1.2 ++ [⟨q, x.1.1⟩]), x.2))) <$>
      (simulateQ HashSpec.romImpl (schemeEager.sign s.1.1 q)).run s.2

/-- The end of the eager game is the check of the forgery on the same random oracle. -/
noncomputable def leftFinish (pk : PublicKeyA) (y : SufCma.Forgery Xmss.Message AnswerA)
    (s : LeftState) :
    ProbComp (((SufCma.Forgery Xmss.Message AnswerA × SLog) × Bool) × LeftState) :=
  (fun x => (((y, s.1.2), x.1), (s.1, x.2))) <$>
    (simulateQ HashSpec.romImpl (SufCma.checkForgery schemeEager pk (y, s.1.2))).run s.2

/-- The cost of a query is one for an own hash call, and zero for a coin and for a request. -/
def stepCost : (OracleWorld + SufCma.SigningSpec RequestA AnswerA).Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- **The relation of the two states at a trace.**

The start of a step holds for the monitored state with the chain actions of the trace.
The public parts of the two states are equal. -/
def RightRel (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA)
    (initial : StateE) (r : RightStart) (left : LeftState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  StepStart v ((r.view, table), r.edgeHigh) pk initial left.1.1 left.2 left.1.2
    ⟨right.causal, trace.chainActions⟩ ∧
  left.1.1.bound = right.bound ∧ left.1.1.found = right.found ∧ left.1.2 = right.log ∧
  left.1.1.key.publicParam = r.key.publicParam ∧ left.1.1.key.seed = r.key.seed

/-- **The first state of the right-hand program has the relation of the two states.**

It gives the public key of the source to the adversary, and its reveals cost no hazard. -/
def RightStartRel (j : StartLaw) : Prop :=
  Starts j → ∀ z ∈ support j, ∀ (r : RightStart) (table : GlobalChainValueIndex → Digest),
    StartMatches z r table →
    ∀ y ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (rightInitial r)).run),
      rightPublicKey r y.1 = z.1.1.1 ∧
      RightRel z.2 table z.1.1.1 z.1.1.2 r ((z.1.1.2, []), z.1.2) y.1 y.2 ∧
      FirstLaneOracleSimulation.hazardCount y.2 = 0

/-- **One step of the adversary couples**, with equal answers or a hit.

It is the hypothesis `stepCoupling` of `relTriple_simulateQ_bind_bounded_firstLane`. -/
def RightStepCoupling : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (used : ℕ)
    (input : (OracleWorld + SufCma.SigningSpec RequestA AnswerA).Domain)
    (left : LeftState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    RightRel v table pk initial r left right trace →
    FirstLaneOracleSimulation.hazardCount trace ≤ used →
    RelTriple ((leftImpl input).run left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((rightImpl r input).run right)).run)
      (fun x y =>
        (x.1 = y.1.1 ∧ RightRel v table pk initial r x.2 y.1.2 (trace ++ y.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input) ∨
        (FirstLaneOracleSimulation.CombinedHit table (trace ++ y.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ y.2) ≤ used + stepCost input))

/-- **The finish relation** on the values that the right-hand program returns.

`n` is its monitored state after the check, and `probes` are its final probes. -/
def FinishMatches (r : Outcome) (v : View) (w : StableRight)
    (y : SufCma.Forgery Xmss.Message AnswerA × SLog) (won : Bool)
    (n : GlobalMonitoredCausalState)
    (probes : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation v w ∧
    (n.bad w.1.2 ∨ (r.1.2 = (y, won) ∧
      GlobalMonitoredFilteredStateRelation v w.1 r.2 n ∧
      GlobalMonitoredCausalStateCovered
        {i | Released r.2 v.secretKey (releaseEntries y.2) i} n ∧
      ∀ s x, won = true → y.1.signature = .signature s →
        let g : Forgery := ⟨toLeafIndex s.leafIndex, toMessage y.1.message, toSignature s⟩
        TargetSum.decodeDigest (Concrete.CacheView.encodingHash r.2 v.secretKey.parameter
          g.leafIndex (g.message, g.signature.randomness)) = some x →
        probes = SignatureProbes g x))

/-- The monitored state of a result of the right-hand experiment, before its final probes. -/
noncomputable def rightMonitored (y : (GlobalChainValueIndex → Digest) ×
    ((RightStart × (RightResult × RightState)) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)) :
    GlobalMonitoredCausalState :=
  ⟨y.2.1.2.2.causal, y.2.2.chainActions.take
    (y.2.2.chainActions.length - (rightResultProbes y.2.1.1 y.2.1.2).length)⟩

/-- **The adaptive coupling of the prepared run with the right-hand experiment.**

Each result has the finish relation on the returned values of the right-hand program, or the
enforced trace has a hit. The observed chain trace is the trace of the state, then the probes. -/
def RightCoupling (j : StartLaw) : Prop :=
  ∀ (q : ℕ) (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA),
    (∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q) →
    RelTriple (preparedRun j a.main (SufCma.checkForgery schemeEager))
      (FirstLaneOracleSimulation.eagerExperiment (rightProgram a))
      fun z y =>
        FirstLaneOracleSimulation.CombinedHit y.1
          (FirstLaneOracleSimulation.enforceHazardTrace (q + 172 + forgeryProbeCount) y.2.2) ∨
        (FinishMatches z.1 z.2 ((y.2.1.1.view, y.1), y.2.1.1.edgeHigh) y.2.1.2.1.1 y.2.1.2.1.2
            (rightMonitored y) (rightResultProbes y.2.1.1 y.2.1.2) ∧
          y.2.2.chainActions = (rightMonitored y).trace ++ rightResultProbes y.2.1.1 y.2.1.2 ∧
          FirstLaneOracleSimulation.hazardCount y.2.2 ≤ q + 172 + forgeryProbeCount)

/-! ## The form of the adaptive induction -/

/-- **The check of the forgery couples**, with an equal result or a hit.

It is the hypothesis `terminalCoupling` of `relTriple_simulateQ_bind_bounded_firstLane`.
The budget keeps 172 for the hash calls of the check. -/
def RightTerminalCoupling (countLimit hitLimit : ℕ) : Prop :=
  ∀ (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (y : SufCma.Forgery Xmss.Message AnswerA) (used fuel : ℕ)
    (left : LeftState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
    172 ≤ fuel → RightRel v table pk initial r left right trace →
    FirstLaneOracleSimulation.hazardCount trace ≤ used → used + fuel ≤ countLimit →
    RelTriple (leftFinish pk y left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (rightFinish r pk y right)).run)
      (fun x z =>
        (x.1 = z.1.1 ∧ RightRel v table pk initial r x.2 z.1.2 (trace ++ z.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ z.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit table
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ z.2)))

/-- The budget of a program of the adversary is its own hash calls and 172 for the check. -/
def RightBudget {α : Type}
    (computation : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA) α) (fuel : ℕ)
    (_ : LeftState) : Prop :=
  IsQueryBoundP computation (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) (fuel - 172) ∧
    172 ≤ fuel

/-- **The run of the adversary and the check couples, from the two step statements.**

This is `relTriple_simulateQ_bind_bounded_firstLane` at the oracles of the two programs. -/
theorem relTriple_rightRun_of (hstep : RightStepCoupling) (countLimit hitLimit : ℕ)
    (hterminal : RightTerminalCoupling countLimit hitLimit) (hlimits : countLimit ≤ hitLimit)
    (v : View) (table : GlobalChainValueIndex → Digest) (pk : PublicKeyA) (initial : StateE)
    (r : RightStart) (q : ℕ)
    (main : OracleComp (OracleWorld + SufCma.SigningSpec RequestA AnswerA)
      (SufCma.Forgery Xmss.Message AnswerA))
    (hmain : IsQueryBoundP main (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (left : LeftState) (right : RightState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hrel : RightRel v table pk initial r left right trace)
    (hused : FirstLaneOracleSimulation.hazardCount trace + (q + 172) ≤ countLimit) :
    RelTriple
      ((simulateQ leftImpl main).run left >>= fun x => leftFinish pk x.1 x.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (do
        let x ← (simulateQ (rightImpl r) main).run right
        rightFinish r pk x.1 x.2)).run)
      (fun x z =>
        (x.1 = z.1.1 ∧ RightRel v table pk initial r x.2 z.1.2 (trace ++ z.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ z.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit table
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ z.2))) := by
  refine relTriple_simulateQ_bind_bounded_firstLane table leftImpl (rightImpl r) (leftFinish pk)
    (rightFinish r pk) stepCost (RightRel v table pk initial r) (fun _ _ => True) RightBudget
    ?_ ?_ countLimit hitLimit ?_ (FirstLaneOracleSimulation.hazardCount trace) (q + 172) main
    left right ⟨by simpa using hmain, by omega⟩ trace hrel le_rfl trivial hused hlimits
  · rintro input next fuel leftState result ⟨hbound, hfuel⟩ -
    rw [isQueryBoundP_query_bind_iff] at hbound
    rcases input with (n | x) | request
    · exact ⟨by simp [stepCost], by simpa [stepCost, RightBudget] using ⟨hbound.2 result.1, hfuel⟩⟩
    · have hhash : SufCma.IsAdversaryHash HashSpec RequestA AnswerA (Sum.inl (Sum.inr x)) := by
        simp [SignatureAlg.IsHashQuery]
      have hpos : 0 < fuel - 172 := hbound.1.resolve_left (not_not_intro hhash)
      refine ⟨by simp only [stepCost]; omega, ?_, by simp only [stepCost]; omega⟩
      have h := hbound.2 result.1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hhash)] at h
      simp only [stepCost]
      rw [Nat.sub_right_comm]
      exact h
    · exact ⟨by simp [stepCost], by simpa [stepCost, RightBudget] using ⟨hbound.2 result.1, hfuel⟩⟩
  · intro used input leftState rightState trace' hrel' hcount _
    refine relTriple_post_mono (hstep v table pk initial r used input leftState rightState trace'
      hrel' hcount) ?_
    rintro x y (⟨h1, h2, h3⟩ | h)
    · exact Or.inl ⟨h1, h2, h3, trivial⟩
    · exact Or.inr h
  · intro value used fuel leftState rightState trace' hbudget hrel' hcount _ htotal
    exact hterminal v table pk initial r value used fuel leftState rightState trace' hbudget.2
      hrel' hcount htotal

/-! ## Bad variants -/

/-- A program that has the hidden table makes one probe that is a hit.

So the right-hand program must take its hidden values from `reveal` only. -/
theorem combinedHit_of_table_probe (table : GlobalChainValueIndex → Digest)
    (index : GlobalChainValueIndex) :
    FirstLaneOracleSimulation.CombinedHit table [.chain (.probe index (table index))] :=
  Or.inr (globalRunObserved_eq_true_of_probe_mem_of_no_reveal table
    AdaptiveRevealMonitor.State.empty _ index (table index) rfl (by simp
      [FirstLaneOracleSimulation.ActionTrace.chainActions]) rfl (by simp
      [FirstLaneOracleSimulation.ActionTrace.chainActions]))

/-- One probe is one hazard. So a step with an own hash call needs the cost one. -/
theorem hazardCount_probe (index : GlobalChainValueIndex) (target : Digest) :
    FirstLaneOracleSimulation.hazardCount
      [(.chain (.probe index target) : FirstLaneOracleSimulation.ObservedAction _)] = 1 := rfl

/-- The chain values of the reply to `sign` are the reveals, and no value of the view. -/
theorem rightSignature_chainValue (r : RightStart)
    (revealed : GlobalChainValueIndex → Option Digest) (e : LeafIndex) (ρ : Randomness)
    (encoding : Encoding) (i : ChainIndex) :
    (rightSignature r revealed e ρ encoding).chainValue i =
      (revealed (i, .inl e, encoding i)).getD 0 := rfl

/-- The right-hand reply to `opening` and to `find` is the reply of the contract.

It needs equal bindings and equal seeds, and it reads no view. -/
theorem ordinaryReply_opening_find (v : View) (r : RightStart) (before after : StateE)
    (s : RightState) (hbound : before.bound = s.bound) (hfound : after.found = s.found)
    (hseed : before.key.seed = r.key.seed) (e : Xmss.LeafIndex) (m : Xmss.Message) :
    OrdinaryReply v before after (.opening e m) =
        (if (s.bound e).any (· != m) then none else some (.opening e (r.key.seed .bottom e))) ∧
      OrdinaryReply v before after (.find e m) =
        (if s.bound e = some m then (s.found e).map fun f => .found f.1 f.2 else none) := by
  simp [OrdinaryReply, StateA.refuses, hbound, hfound, hseed]

end LeanXmssStaged.CappedChain
