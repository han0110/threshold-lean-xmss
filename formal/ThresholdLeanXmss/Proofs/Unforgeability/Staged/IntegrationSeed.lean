module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationSelection
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneBound

/-!
# Proofs: the alignment of the seed lane with the prepared run

The lanes meet on the prepared run, and no programmed game is in the chain.
The bound of the seed lane moves to the prepared run, because the trace is an output of the
adversary. With no guess of a seed, the base of each new binding is fresh in the cache.
So the guess is charged once, in the seed lane.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace LeanXmssStaged.CappedChain

open XmssSecurity (HashOutput HashSpec OracleWorld)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability

/-! ## No guess gives a fresh base -/

/-- Each cached base input of an unbound leaf index is an own hash call of the trace. -/
def BaseOrigin (key : IdealKey) (bound : Xmss.LeafIndex → Option Xmss.Message)
    (c : QueryCache HashSpec) (trace : List Event) : Prop :=
  ∀ (e : Xmss.LeafIndex) (suffix : Array UInt64), bound e = none →
    c (baseInput key.publicParam .bottom e (key.seed .bottom e) suffix) ≠ none →
    ∃ output,
      Event.hash (baseInput key.publicParam .bottom e (key.seed .bottom e) suffix) output ∈ trace

/-- Each opened leaf index is bound. -/
def OpenedBound (bound : Xmss.LeafIndex → Option Xmss.Message) (trace : List Event) : Prop :=
  ∀ e, Opened trace e → bound e ≠ none

/-- **With no guess of a seed, the base of a new binding is fresh.**

An own hash call at the base input of an unbound leaf index is before each opening of it.
So it is a guess of the seed. -/
theorem freshBase_of_noGuess (key : IdealKey) (publicKey : PublicKeyA)
    (bound : Xmss.LeafIndex → Option Xmss.Message) (c : QueryCache HashSpec) (trace : List Event)
    (horigin : BaseOrigin key bound c trace) (hopened : OpenedBound bound trace)
    (hguess : ¬ SeedGuess key publicKey trace) (e : Xmss.LeafIndex) (message : Xmss.Message)
    (hunbound : bound e = none) : FreshBase c key e message := by
  by_contra hcached
  obtain ⟨output, hmem⟩ := horigin e message.toArray hunbound hcached
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hmem
  refine hguess ⟨before, _, output, after, rfl,
    Or.inr (Or.inr (Or.inl ⟨e, message.toArray, rfl, fun hopen => ?_⟩))⟩
  obtain ⟨m, answer, hrequest⟩ := hopen
  exact hopened e ⟨m, answer, List.mem_append_left _ hrequest⟩ hunbound

/-- Without the premise on the guess, the base of a new binding can be in the cache.

One own hash call at the base input gives the origin, and no leaf index is opened or bound. -/
theorem not_freshBase_of_origin (key : IdealKey) (e : Xmss.LeafIndex) (message : Xmss.Message)
    (output : HashOutput) :
    let input := baseInput key.publicParam .bottom e (key.seed .bottom e) message.toArray
    let c : QueryCache HashSpec := (∅ : QueryCache HashSpec).cacheQuery input output
    BaseOrigin key (fun _ => none) c [Event.hash input output] ∧
      OpenedBound (fun _ => none) [Event.hash input output] ∧ ¬ FreshBase c key e message := by
  intro input c
  refine ⟨fun e' suffix _ hcached => ?_, fun e' hopen => ?_, fun hfresh => ?_⟩
  · by_cases hinput : baseInput key.publicParam .bottom e' (key.seed .bottom e') suffix = input
    · exact ⟨output, by simp [hinput]⟩
    · exact absurd (by rw [QueryCache.cacheQuery_of_ne _ _ hinput]; rfl) hcached
  · obtain ⟨m, answer, hrequest⟩ := hopen
    simp at hrequest
  · have hself : c input = some output := QueryCache.cacheQuery_self _ _ _
    rw [FreshBase] at hfresh
    rw [hfresh] at hself
    cases hself

/-- **One request of the eager signer keeps the origin of the cached base inputs.**

The signer calls a bottom base input only at the new binding of its leaf index. -/
def BaseOriginRequest : Prop :=
  ∀ (st : StateE) (c : QueryCache HashSpec) (trace : List Event) (q : RequestA),
    st.secretKey.publicParam = st.key.publicParam → BaseOrigin st.key st.bound c trace →
    ∀ x ∈ support ((simulateQ HashSpec.romImpl (schemeEager.sign st q)).run c),
      BaseOrigin x.1.2.key x.1.2.bound x.2 (trace ++ [Event.request q x.1.1])

/-! ## The seed lane on the prepared run -/

/-- The oracles of the adversary. -/
abbrev AdversarySpec := OracleWorld + SufCma.SigningSpec RequestA AnswerA

/-- The event of one query of the adversary is an own hash call or a request, with its answer. -/
def eventOf : (t : AdversarySpec.Domain) → AdversarySpec.Range t → List Event
  | .inl (.inl _), _ => []
  | .inl (.inr input), output => [.hash input output]
  | .inr request, answer => [.request request answer]

/-- The oracles of the adversary with a trace of its own hash calls and its requests. -/
def traceImpl : QueryImpl AdversarySpec (WriterT (List Event) (OracleComp AdversarySpec)) :=
  (QueryImpl.id' AdversarySpec).withTraceAppend eventOf

/-- The adversary that returns its output with its trace. It makes the same calls. -/
def withTrace {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α) (publicKey : PublicKeyA) :
    OracleComp AdversarySpec (α × List Event) :=
  (simulateQ traceImpl (main publicKey)).run

/-- Without its trace, the adversary with a trace is the adversary. -/
theorem withTrace_erase {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) : Prod.fst <$> withTrace main publicKey = main publicKey := by
  rw [withTrace, traceImpl, QueryImpl.fst_map_run_withTraceAppend, simulateQ_id']

/-- The run of the adversary with a signer is the run of the adversary with a trace, without the
trace. So each fact of a run with no trace holds for the run with a trace. -/
theorem runWithSigner_withTrace {α : Type} (main : PublicKeyA → OracleComp AdversarySpec α)
    (publicKey : PublicKeyA) (st : StateE) :
    runWithSigner schemeEager (main publicKey) st =
      (fun y => (y.1.1, y.2)) <$> runWithSigner schemeEager (withTrace main publicKey) st := by
  conv_lhs => rw [← withTrace_erase main publicKey]
  simp [runWithSigner, simulateQ_map, Functor.map_map]

/-- The check of the forgery of an adversary with a trace. -/
noncomputable def checkTraced (publicKey : PublicKeyA)
    (y : (SufCma.Forgery Xmss.Message AnswerA × List Event) × SLog) : OracleComp OracleWorld Bool :=
  SufCma.checkForgery schemeEager publicKey (y.1.1, y.2)

/-- The result of `laneRun` in the result with initial keys of a run with a trace. -/
def laneOf (r : (PublicKeyA × StateE) ×
    ((SufCma.Forgery Xmss.Message AnswerA × List Event) × SLog) × Bool) :
    IdealKey × PublicKeyA × List Event × SufCma.Forgery Xmss.Message AnswerA × Bool :=
  (r.1.2.key, r.1.1, r.2.1.1.2, r.2.1.1.1, r.2.2)

/-- **The run of the seed lane is the actual run of the adversary with a trace.** -/
def LaneRunIsStagedRun : Prop :=
  ∀ a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA,
    laneRun a =ᵈ (fun r => laneOf r.1) <$> stagedRun (withTrace a.main) checkTraced

/-- **The bound of the seed lane holds on the prepared run.**

`PublicTransport` moves the law of the result with initial keys, and the trace is in it. -/
theorem seedLane_prepared (j : StartLaw) (htransport : PublicTransport j)
    (hlane : LaneRunIsStagedRun) (hbound : SeedLaneBound) (q : ℕ)
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA)
    (hhash : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (hrequests : ∀ pk, IsQueryBoundP (a.main pk)
      (SufCma.IsAdversaryRequest HashSpec RequestA AnswerA) maxRequestsA) :
    Pr{let z ← preparedRun j (withTrace a.main) checkTraced}[SeedLaneEvent (laneOf z.1.1)] ≤
      ((2 * q + seedLaneConstant : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  refine le_trans (le_of_eq ?_) (hbound q a hhash hrequests)
  have h1 := (htransport (withTrace a.main) checkTraced).prEvent_eq
    (fun w => SeedLaneEvent (laneOf w))
  have h2 := (hlane a).prEvent_eq SeedLaneEvent
  rw [prEvent_map, prEvent_map] at h1
  rw [prEvent_map] at h2
  exact h1.symm.trans h2.symm

/-- **The prepared run is the prepared run of the adversary with a trace, without the trace.** -/
theorem preparedRun_withTrace (j : StartLaw)
    (a : SufCma.Adversary HashSpec RequestA Xmss.Message PublicKeyA AnswerA) :
    preparedRun j a.main (SufCma.checkForgery schemeEager) =
      (fun z => (((z.1.1.1, (z.1.1.2.1.1.1, z.1.1.2.1.2), z.1.1.2.2), z.1.2), z.2)) <$>
        preparedRun j (withTrace a.main) checkTraced := by
  simp [preparedRun, runWithSigner_withTrace a.main, checkTraced, map_bind, Functor.map_map]

end LeanXmssStaged.CappedChain
