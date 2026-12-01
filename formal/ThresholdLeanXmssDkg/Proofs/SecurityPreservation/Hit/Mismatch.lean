module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Parts
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Glue
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.DealtAgree
public import ThresholdLeanXmssDkg.Proofs.Correctness.Hops
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenSecurity
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGenAlias

/-!
# The bound of `KeyMismatch` from the common game of the seed generation

`hitMismatch` proves `HitMismatch`, the bound `seedGenHashError C q / 2` of `KeyMismatch` in the
game with the keys of the dealer and no emulated run.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

open SeedPartition SeedEmulation

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- `KeyMismatch` on the emulated keys and the keys of the dealer gives two different projections of
the common game of the seed generation. -/
theorem mixed_ne_ideal_of_keyMismatch {σ : Type} (D : C.Coalition) (state : σ) (parameter :
    PublicParam)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (hpar : ∀ i, (dealt
        i).publicParam = parameter)
    (h : KeyMismatch D parameter dealt emu) :
    seedGenMixedProjection D (state, emu, dealt) ≠ seedGenIdealProjection D (state, emu, dealt) :=
        by
  obtain ⟨i, keys, hi, he, hk⟩ := h
  intro heq
  have hfun := congrFun (congrArg Prod.snd heq) i
  simp only [seedGenMixedProjection, seedGenIdealProjection, he, Option.map_some,
      Option.isSome_some, hi,
    not_false_eq_true, and_self, ite_true, Option.some.injEq] at hfun
  rcases hk with hk | ⟨T, -, hT, hk⟩
  · have hp : keys.publicParam = (dealt i).publicParam :=
      congrArg Tsig.Keys.publicParam (a₁ := seedGenHiddenOverlay D i keys (dealt i)) hfun
    exact hk (hp.trans (hpar i))
  · have := congrFun (congrArg Tsig.Keys.seed hfun) T
    simp only [seedGenHiddenOverlay, hT, ite_true] at this
    exact hk this

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The known half of the setup security for the seed generation. -/
theorem setupKnownMismatch_seedGen : SetupKnownMismatch (E := E) .seedGen prims :=
  setupKnownMismatch_of_programFail .seedGen prims
    (setupProgramFailBound_of_alias .seedGen prims (setupProgramAliasBound .seedGen prims))

/-- `worldSeedGen` is the common game of the seed generation on the state, the emulated keys and the
keys of the dealer. -/
def WorldSeedGenCommon : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E),
    (fun r => (r.1, r.2.2.2.2, r.2.2.2.1)) <$> worldSeedGen prims D net = setupCommonGame prims
        .seedGen D net (fun _ => ())

/-- `KeyMismatch` on the outputs of a seed generation. -/
def SeedGenMismatch (D : C.Coalition) {σ : Type}
    (z : σ × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) × (C.Party → Option (Tsig.Keys
        C))) : Prop :=
  KeyMismatch D z.2.1 z.2.2.2.1 z.2.2.2.2

omit [Fintype E] [DecidableEq E] in
/-- The event `MismatchOf` is fixed at the end of `worldSeedGen`. -/
theorem dealtProb_mismatch_le (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Pr{let r ← (sharedDealt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A).run ((∅, ∅),
        [])}[
        MismatchOf D r] ≤
      Pr{let z ← (simulateQ (loggedWorld prims D) (worldSeedGen prims D A.net)).run ((∅, ∅),
          [])}[SeedGenMismatch D z.1] := by
  unfold sharedDealt
  rw [StateT.run_bind]
  refine prEvent_bind_le_of_imp _ _ _ _ fun z hz r hr => ?_
  obtain ⟨⟨state, parameter, seeds, dealt, emu⟩, w⟩ := z
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr
  obtain ⟨p, -, rfl⟩ := hr
  exact hz

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The seed generation in `loggedWorld` is the one of `tableNet` in the world, on the outputs other
than the state. -/
theorem logged_mismatch_eq (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    Pr{let z ← (simulateQ (loggedWorld prims D) (worldSeedGen prims D net)).run ((∅, ∅),
        [])}[SeedGenMismatch D z.1] =
      Pr{let w ← (simulateQ (prims.worldAnswer) (worldSeedGen prims D (tableNet prims net))).run ∅}[
        SeedGenMismatch D w.1] := by
  have hdrop := loggedWorld_drop prims D (worldSeedGen prims D net) (∅, ∅) []
  have hR := worldSeedGen_coupling (C := C) (E := E) prims D net ∅ ∅
  rw [merge_empty] at hR
  rw [hR] at hdrop
  have e := congrArg (fun m => Pr{let z ← m}[SeedGenMismatch D z.1]) hdrop
  simp only [prEvent_map] at e
  exact e

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- `KeyMismatch` at the end of `worldSeedGen` in the world is inside the event of
`SetupKnownMismatch`. -/
theorem world_mismatch_le (common : WorldSeedGenCommon prims (E := E)) (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) :
    Pr{let w ← (simulateQ (prims.worldAnswer) (worldSeedGen prims D net)).run ∅}[SeedGenMismatch D
        w.1] ≤
      Pr{let r ← prims.runWorld (setupCommonGame prims .seedGen D net (fun _ => ()))}[
        seedGenMixedProjection D r.1 ≠ seedGenIdealProjection D r.1] := by
  rw [probEvent_runWorld_fst prims _ (fun r => seedGenMixedProjection D r ≠ seedGenIdealProjection D
      r),
    ← common D net, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w hw hm => ?_
  have hsupp : w.1 ∈ support (worldSeedGen prims D net) :=
    support_simulateQ_run'_subset (prims.worldAnswer) _ ∅
      (by rw [StateT.run'_eq, support_map]; exact ⟨w, hw, rfl⟩)
  obtain ⟨pairKeys, hd⟩ := worldSeedGen_dealt prims D net w.1 hsupp
  refine mixed_ne_ideal_of_keyMismatch D w.1.1 w.1.2.1 w.1.2.2.2.1 w.1.2.2.2.2 (fun i => ?_) hm
  rw [hd]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- `HitMismatch` from the common game of the seed generation. -/
theorem hitMismatch_of_common (common : WorldSeedGenCommon prims (E := E)) :
    HitMismatch prims K circuits settings runLimit := by
  intro D A q bounded
  obtain ⟨start, step, forge, hq, hstart, hround, -⟩ :=
    dkgTsigHashBounded_liftStreams circuits settings runLimit bounded
  have hsum : start + setupRounds * step + 0 ≤ q :=
    le_trans (Nat.add_le_add_left (Nat.zero_le _) _) (budget_arith circuits settings runLimit start
        step forge q hq)
  have hbound : IsQueryBounded prims (tableNet prims A.liftStreams.net)
      (fun _ => pure true : Distinguisher hs C _ (Tsig.Keys C)) setupRounds q :=
    isQueryBounded_table prims A.liftStreams.net _ start step 0 q hsum hstart hround fun _ =>
        isQueryBoundP_pure _ _ _
  have hk := setupKnownMismatch_seedGen (E := E) prims D (tableNet prims A.liftStreams.net) (fun
      _ => ()) _ q hbound
  have hle := (dealtProb_mismatch_le prims K circuits settings runLimit D A.liftStreams).trans
    ((logged_mismatch_eq prims D A.liftStreams.net).trans_le
      (world_mismatch_le prims common D (tableNet prims A.liftStreams.net)))
  unfold dealtProb hitMismatchError
  rw [← setupHashError_seedGen]
  exact (ENNReal.toReal_mono (prEvent_ne_top _) hle).trans hk

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
/-- `worldSeedGen` is the common game of the seed generation on the state, the emulated keys and the
keys of the dealer. -/
theorem worldSeedGen_common (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) :
    (fun r => (r.1, r.2.2.2.2, r.2.2.2.1)) <$> worldSeedGen prims D net = setupCommonGame prims
        .seedGen D net (fun _ => ()) := by
  unfold worldSeedGen setupCommonGame setupSimulatorStart setupDealerSamples setupParameterSample
      setupEmulation
    setupProgramBlock setupProgramView programParameter setupHighSample seedGenFirstHonest
        prawnsKeyGen
  simp only [map_bind, map_pure, liftComp_bind, liftComp_pure, free_bind, free_pure, bind_assoc,
      pure_bind]
  refine bind_congr fun a => ?_
  refine bind_congr fun parameter => ?_
  refine bind_congr fun seeds => ?_
  refine bind_congr fun pairs => ?_
  refine bind_congr fun parts => ?_
  have hsteps : startSteps worldRoles D (fun i => (seedGenWith prims.hash i (parts i) : PartyM
      (RoSpec hs C) C E RealSpec (Tsig.Keys C))) =
      startSteps worldRoles D fun i => setupWith prims .seedGen i (parts i) := rfl
  rw [hsteps]
  refine bind_congr fun steps => ?_
  refine bind_congr fun r => ?_
  refine bind_congr fun high => ?_
  refine bind_congr fun _ => ?_
  congr 1
  · congr 1
    funext T
    rcases hj : List.find? (fun j => decide (j ∈ D.1 ∧ j ∈ C.holders T)) C.parties with _ | j
    · rfl
    · have hD : j ∈ D.1 := by
        have := List.find?_some hj
        simp only [decide_eq_true_eq] at this
        exact this.1
      dsimp only
      congr 1
      simp only [hD]
      rfl
  funext _
  congr 1
  · congr 1
    funext j
    congr 1
    funext i
    by_cases h : j ∈ D.1 ∧ i ∉ D.1
    · simp only [h]
      rfl
    · simp only [h, dite_false]

omit [Fintype E] [DecidableEq E] in
/-- An emulated operator holds a known key that is not the key of the dealer with probability
at most `seedGenHashError C q / 2`. -/
theorem hitMismatch : HitMismatch prims K circuits settings runLimit :=
  hitMismatch_of_common prims K circuits settings runLimit (worldSeedGen_common prims)

end ThresholdLeanXmssSecurity.DkgSecurityProof
