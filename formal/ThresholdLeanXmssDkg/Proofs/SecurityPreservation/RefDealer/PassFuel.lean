module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Records.Keys
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Cover
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End

/-!
# The fuel of a recorded run of a tree

`passDone` proves `PassDone`. Both real forms of the opened sharing make no round
(`timed_realOpened`), so one ceremony with the record of a pass takes the rounds of the ceremony
(`timedLog_passRun`), and `treeFuel` covers the program of each operator in a run of a tree, for
each randomizer (`within_passTree`). So each honest operator ends the run.
-/


@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.LiveRounds
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

section Fuel

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit
      E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The check and the opening of a start with the record of a pass take the check rounds and one
round, for an opened sharing with no round. An abort keeps at most one opening, and a result has one
start and one opening. -/
theorem timedLog_passCheckOpen (opened : Opened (RoSpec hs C) C E) (hopen : ∀ b k, Timed 0 (opened b
    k).run) (b : BatchStart C)
    (k : ℕ) (st : ℕ × ℕ) :
    TimedLog (Stop 1) (Full 1 1) (checkLabels (tupleCount b.circuits) + 1)
      ((passCheckOpen prims.hash K opened b k).run st).run.run := by
  have hcheck := runTimed_realCheck prims.hash (G := RealSpec) K b.ctx (batchTuples K b.mode
      b.circuits b.inputs b.zs b.v')
    b.state
  rw [sum_batchTuples] at hcheck
  rw [show checkLabels (tupleCount b.circuits) + 1 = checkLabels (tupleCount b.circuits) + (0 + (0 +
      (1 + 0))) by
    omega]
  simp only [passCheckOpen, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, RecM.liftS,
      StateT.run_mk,
    StateT.run_set, StateT.run_pure]
  refine timedLog_record_bind (a := 1) (s := 0) (o := 1) _ ?_ (by simp [openingsOf]) rfl rfl
  refine timedLog_lift_bind (timed_pair hcheck st) ⟨rfl, by simp [openingsOf]⟩ fun p => ?_
  refine timedLog_record_bind (a := 0) (s := 0) (o := 0) _ ?_ le_rfl rfl rfl
  refine timedLog_lift_bind (timed_pair (hopen b k) _) ⟨rfl, by simp [openingsOf]⟩ fun p₀ => ?_
  refine timedLog_lift_bind (timed_pair (timed_localStep _) _) ⟨rfl, by simp [openingsOf]⟩ fun p₁ =>
      ?_
  refine timedLog_lift_bind (timed_pair (timed_exchange _) _) ⟨rfl, by simp [openingsOf]⟩ fun p₂ =>
      ?_
  rw [← Nat.add_zero 0]
  refine timedLog_lift_bind (timed_pair (timed_repRest prims.hash K _ _ _ _) _) ⟨rfl, by simp
      [openingsOf]⟩ fun p₃ => ?_
  refine timedLog_record_bind (a := 0) (s := 0) (o := 0) _ ?_ le_rfl rfl rfl
  rw [run_recPure]
  exact TimedLog.done _ ⟨rfl, rfl, rfl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A batch with the record of a pass takes `exactBatchRounds`, for an opened sharing with no round.
-/
theorem timedLog_passBatch (opened : Opened (RoSpec hs C) C E) (hopen : ∀ b k, Timed 0 (opened b
    k).run) (ctx : Context C)
    (parameter : PublicParam) (jobs : List Job) (st : ℕ × ℕ) :
    TimedLog (Stop 1) (Full 1 1) (CheckTiming.exactBatchRounds settings.mode (jobs.map (circuits
        parameter ·.kind)))
      ((passBatch prims.hash K circuits settings opened ctx parameter jobs).run st).run.run := by
  obtain ⟨label, k⟩ := st
  simp only [passBatch, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, RecM.liftS,
      StateT.run_mk]
  have harith : CheckTiming.exactBatchRounds settings.mode (jobs.map (circuits parameter ·.kind)) =
      0 + (depth (jobs.map (circuits parameter ·.kind)) * settings.mode.rounds +
        (1 + (checkLabels (tupleCount (jobs.map (circuits parameter ·.kind))) + 1))) := by
    unfold CheckTiming.exactBatchRounds checkLabels
    split_ifs <;> omega
  rw [harith]
  refine timedLog_lift_bind (timed_pair (timed_inputShares prims.hash ctx jobs) _) ⟨rfl, by simp
      [openingsOf]⟩ fun p => ?_
  refine timedLog_lift_bind (timed_pair (runTimed_recLayers prims.hash K ctx settings.mode _ _ _ _)
      _)
    ⟨rfl, by simp [openingsOf]⟩ fun p₁ => ?_
  refine timedLog_lift_bind (timed_pair (runTimed_realRerand prims.hash K ctx settings.mode _ _ _)
      _)
    ⟨rfl, by simp [openingsOf]⟩ fun p₂ => ?_
  exact timedLog_passCheckOpen prims K opened hopen ⟨(realRunBuildingBlocks prims.hash K ctx
      settings.mode).mode, jobs, parameter,
    jobs.map (circuits parameter ·.kind), p.1, p₁.1.1, p₂.1.1, ctx, p₂.1.2⟩ k p₂.2

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Batches with the record of a pass take the sum of their rounds, for an opened sharing with no
round. -/
theorem timedLog_passBatches (opened : Opened (RoSpec hs C) C E) (hopen : ∀ b k, Timed 0 (opened b
    k).run) (ctx : Context C)
    (parameter : PublicParam) :
    ∀ (js : List (List Job)) (st : ℕ × ℕ),
      TimedLog (Stop js.length) (Full js.length js.length)
        ((js.map fun batch => CheckTiming.exactBatchRounds settings.mode (batch.map (circuits
            parameter ·.kind))).sum)
        ((js.mapM (passBatch prims.hash K circuits settings opened ctx parameter)).run st).run.run
  | [], st => by
    simp only [List.mapM_nil, StateT.run_pure, run_recPure, List.map_nil, List.sum_nil,
        List.length_nil]
    exact TimedLog.done _ ⟨rfl, rfl, rfl⟩
  | jobs :: js, st => by
    rw [List.mapM_cons, StateT.run_bind, List.map_cons, List.sum_cons, List.length_cons]
    refine timedLog_recBind (a₂ := js.length) (s₂ := js.length) (o₂ := js.length)
      (timedLog_passBatch prims K circuits settings opened hopen ctx parameter jobs st) (fun c =>
          ?_)
      (by omega) (by omega) (by omega) (by omega)
    rw [StateT.run_bind, ← Nat.add_zero (List.sum _)]
    refine timedLog_recBind (a₂ := 0) (s₂ := 0) (o₂ := 0) (n := 0)
      (timedLog_passBatches opened hopen ctx parameter js c.2) (fun q => ?_) (le_refl _) (by omega)
          (by omega)
      (by omega)
    rw [StateT.run_pure, run_recPure]
    exact TimedLog.done _ ⟨rfl, rfl, rfl⟩

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
/-- A timed recorded program with its record dropped takes at most its rounds. -/
theorem within_of_timedLog {β : Type} {A B : Option β × Record C E → Prop} {n : ℕ}
    {p : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option β × Record C E)} (h : TimedLog A
        B n p) :
    Fuel.Within n (Prod.fst <$> p) := by
  induction h with
  | stop n x _ => exact Fuel.Within.ret n x.1
  | done x _ => exact Fuel.Within.ret 0 x.1
  | queryLocal n q k _ ih => exact Fuel.Within.queryLocal n q _ ih
  | round n out k _ ih => exact Fuel.Within.round n out _ ih

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony with the record of a pass takes the rounds of the ceremony, for an opened sharing
with no round. An abort keeps at most one opening for each batch, and a result has one start and
one opening for each batch. -/
theorem timedLog_passRun (opened : Opened (RoSpec hs C) C E) (hopen : ∀ b k, Timed 0 (opened b
    k).run) (j : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) (st : ℕ × ℕ) :
    TimedLog (Stop (chunks settings.batchSize jobs).length)
      (Full (chunks settings.batchSize jobs).length (chunks settings.batchSize jobs).length)
      (CheckTiming.ceremonyRounds circuits settings keys.publicParam jobs)
      ((passRun prims.hash K circuits settings opened j keys jobs).run st).run.run := by
  simp only [passRun, StateT.run_bind, RecM.liftS, StateT.run_mk, StateT.run_lift]
  unfold CheckTiming.ceremonyRounds
  refine timedLog_lift_bind (timed_pair (timed_prssSetup prims.hash j) st) ⟨rfl, by simp
      [openingsOf]⟩ fun p => ?_
  simp only [batched, StateT.run_bind]
  rw [← Nat.add_zero (List.sum _)]
  refine timedLog_recBind (a₂ := 0) (s₂ := 0) (o₂ := 0)
    (timedLog_passBatches prims K circuits settings opened hopen ⟨j, keys, p.1⟩ keys.publicParam _
        p.2) (fun q => ?_) le_rfl
    (by omega) (by omega) (by omega)
  rw [StateT.run_pure, run_recPure]
  exact TimedLog.done _ ⟨rfl, rfl, rfl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runWithin_passRun (opened : Opened (RoSpec hs C) C E) (hopen : ∀ b k, Timed 0 (opened b
    k).run) (j : C.Party)
    (keys : Tsig.Keys C) (jobs : List Job) :
    Fuel.RunWithin (CheckTiming.ceremonyRounds circuits settings keys.publicParam jobs)
      (dropRecS (passRun prims.hash K circuits settings opened j keys jobs)) := fun st =>
  within_of_timedLog (timedLog_passRun prims K circuits settings opened hopen j keys jobs st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
    [Algebra Bit E] in
/-- The ceremonies of a bottom tree from a given randomizer take at most the rounds of the first run
and the most rounds of the second run over all codewords. -/
theorem runWithin_bottomOutputWith {κ : Type} {spec : OracleSpec κ}
    (lift : ∀ {β : Type}, OracleComp spec β →
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) β)
    (lift_pure : ∀ {β : Type} (b : β), lift (pure b) = pure b)
    (lift_bind : ∀ {β γ : Type} (x : OracleComp spec β) (f : β → OracleComp spec γ),
      lift (x >>= f) = lift x >>= fun b => lift (f b))
    (hlift : ∀ {β : Type} (oa : OracleComp spec β), Fuel.RunWithin 0 (lift oa))
    (T : Tsig.Hash C (OracleComp spec)) (parameter : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec)
      (Option (List (List Bit))))
    (b : Fin (2 ^ LAYER_HEIGHT)) (a c : ℕ) (hfirst : Fuel.RunWithin a (run (bottomJobs b)))
    (hsecond : ∀ x, Fuel.RunWithin c (run (signJobs b x))) (held : HeldTop)
    (randomizer : Randomizer) :
    Fuel.RunWithin (a + c) (bottomOutputWith (mapHash lift T) parameter run held b randomizer) := by
  have hml : (mapHash lift T).lanes = fun x => lift (T.lanes x) := rfl
  have hlr : ∀ (layer : Layer) (e : ℕ) (msg : Array UInt64) (sig : LayerSignature),
      layerRoot (mapHash lift T).lanes parameter layer e msg sig =
        lift (layerRoot T.lanes parameter layer e msg sig) :=
    fun layer e msg sig => (layerRoot_map_monad lift lift_pure lift_bind T.lanes parameter layer
      e msg sig).symm
  simp only [bottomOutputWith, messageDigest,
    ← ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad lift lift_pure lift_bind,
    ← heldPath_map_monad lift lift_pure lift_bind, hlr]
  simp only [hml, ← th_map_monad lift lift_pure lift_bind]
  refine Fuel.RunWithin.bind hfirst fun o => ?_
  rcases o with _ | outputs
  · exact (Fuel.runWithin_pure _).mono (Nat.zero_le _)
  refine (Fuel.RunWithin.bind (hlift _) fun root => ?_).mono (Nat.zero_add c).le
  refine (Fuel.RunWithin.bind (hlift _) fun digest => ?_).mono (Nat.zero_add c).le
  rcases codeword? digest with _ | x
  · exact (Fuel.runWithin_pure _).mono (Nat.zero_le _)
  refine (Fuel.RunWithin.bind (n := 0) (hsecond x) fun o' => ?_).mono (by omega)
  rcases o' with _ | values
  · exact Fuel.runWithin_pure _
  refine Fuel.RunWithin.bind (m := 0) (n := 0) (hlift _) fun path => ?_
  refine Fuel.RunWithin.bind (m := 0) (n := 0) (hlift _) fun topRoot => ?_
  split <;> exact Fuel.runWithin_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
    [Algebra Bit E] in
theorem within_run'_bind {x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec)
      (Option TreeOutput)} {a n : ℕ}
    (hx : Fuel.RunWithin a x) (k : Option TreeOutput → PartyM (RoSpec hs C) C E RealSpec TreeOutput)
    (hk : ∀ o, Fuel.Within 0 (k o).run) (hle : a ≤ n) : Fuel.Within n (x.run' (0, 0) >>= k).run :=
        by
  have h : Fuel.Within a (x.run' (0, 0)).run := by
    rw [StateT.run'_eq, map_eq_bind_pure_comp, ← Nat.add_zero a]
    exact (hx (0, 0)).bind fun p => Fuel.Within.ret 0 (some p.1)
  exact ((Fuel.Within.bind h hk).mono (by omega))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
    [Algebra Bit E] in
theorem within_dropRec_failure :
    Fuel.Within 0 (dropRec (failure : RecM (RoSpec hs C) C E TreeOutput)).run := by
  rw [dropRec_failure]
  exact Fuel.Within.ret 0 none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
    [Algebra Bit E] in
theorem within_dropRec_pure (output : TreeOutput) :
    Fuel.Within 0 (dropRec (pure output : RecM (RoSpec hs C) C E TreeOutput)).run := by
  rw [MonadHom.mmap_pure]
  exact Fuel.Within.ret 0 (some output)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of a tree with the record of a pass takes at most `treeFuel`
rounds, for each randomizer and an opened sharing with no round. -/
theorem within_passTree (opened : Opened (RoSpec hs C) C E)
    (hopen : ∀ b k, Timed 0 (opened b k).run) (randomizer : Option Randomizer) (j : C.Party)
    (operator : OperatorState C) (tree : Tree) :
    Fuel.Within (treeFuel circuits settings)
      (Prod.fst <$> (passTree prims.hash K circuits settings opened randomizer j operator
        tree).run.run) := by
  have hlift : ∀ {β : Type} (oa : OracleComp (RoSpec hs C) β),
      Fuel.RunWithin 0 (stepLift (E := E) (G := RealSpec) oa) :=
    fun oa => Fuel.RunWithin.of_runTimed (RunTimed.lift (timed_oracleStep _))
  have hmap : mapHash (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) =>
      dropRecS x) (recHash (E := E) prims.hash) =
      mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
        stepLift (E := E) (G := RealSpec) oa) (roTsig prims) := by
    rw [mapHash_recHash, ceremonyHash_eq_roTsig]
  change Fuel.Within _ (dropRec (passTree prims.hash K circuits settings opened randomizer j
    operator tree)).run
  cases tree with
  | top =>
    unfold passTree
    rcases hk : operator.keys with _ | keys
    · rw [dropRec_failure]
      exact Fuel.Within.ret _ none
    rw [MonadHom.mmap_bind, dropRec_run', ceremonyOutput_map_monad
      (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
      (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), hmap]
    refine within_run'_bind ?_ _ (fun o => by
      rcases o with _ | output
      · exact within_dropRec_failure
      · exact within_dropRec_pure output)
      (topFuel circuits settings keys.publicParam)
    exact Fuel.runWithin_ceremonyOutput_top (fun oa => stepLift (E := E) (G := RealSpec) oa)
        stepLift_pure
      stepLift_bind hlift (roTsig prims) keys.publicParam
      (fun js => dropRecS.toFun _ (passRun prims.hash K circuits settings opened j keys js)) _
          (runWithin_passRun prims K circuits settings opened hopen j keys topJobs)
      emptyHeld
  | bottom b =>
    unfold passTree
    rcases hk : operator.keys with _ | keys
    · rw [dropRec_failure]
      exact Fuel.Within.ret _ none
    rcases ht : operator.top with _ | held
    · rw [dropRec_failure]
      exact Fuel.Within.ret _ none
    have hsecond : ∀ encoding, Fuel.RunWithin (treeFuel circuits settings -
        CheckTiming.ceremonyRounds circuits settings keys.publicParam (bottomJobs b))
        (dropRecS (passRun prims.hash K circuits settings opened j keys (signJobs b encoding))) :=
      fun encoding => (runWithin_passRun prims K circuits settings opened hopen j keys _).mono (by
        have := bottomFuel circuits settings keys.publicParam b encoding
        omega)
    have hle : CheckTiming.ceremonyRounds circuits settings keys.publicParam (bottomJobs b) +
        (treeFuel circuits settings - CheckTiming.ceremonyRounds circuits settings keys.publicParam
          (bottomJobs b)) ≤ treeFuel circuits settings := by
      have := bottomFuel circuits settings keys.publicParam b (Vector.replicate V (digit 0))
      omega
    rcases randomizer with _ | r
    · rw [MonadHom.mmap_bind, dropRec_run', ceremonyOutput_map_monad
        (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
        (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), hmap]
      refine within_run'_bind ?_ _ (fun o => by
      rcases o with _ | output
      · exact within_dropRec_failure
      · exact within_dropRec_pure output) hle
      exact Fuel.runWithin_ceremonyOutput_bottom (fun oa => stepLift (E := E) (G := RealSpec) oa)
          stepLift_pure
        stepLift_bind hlift (roTsig prims) keys.publicParam
        (fun js => dropRecS.toFun _ (passRun prims.hash K circuits settings opened j keys js)) b _ _
        (runWithin_passRun prims K circuits settings opened hopen j keys (bottomJobs b)) hsecond
            held
    · rw [MonadHom.mmap_bind, dropRec_run', bottomOutputWith_map_monad
        (fun {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) => dropRecS x)
        (fun b => MonadHom.mmap_pure _ b) (fun x g => MonadHom.mmap_bind _ x g), hmap]
      refine within_run'_bind ?_ _ (fun o => by
      rcases o with _ | output
      · exact within_dropRec_failure
      · exact within_dropRec_pure output) hle
      exact runWithin_bottomOutputWith (fun oa => stepLift (E := E) (G := RealSpec) oa)
          stepLift_pure
        stepLift_bind hlift (roTsig prims) keys.publicParam
        (fun js => dropRecS.toFun _ (passRun prims.hash K circuits settings opened j keys js)) b _ _
        (runWithin_passRun prims K circuits settings opened hopen j keys (bottomJobs b)) hsecond
            held r

end Fuel

section Real

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit
      E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The opened sharing of a real run or of an emulated run. -/
def RealOpened (D : C.Coalition) (opened : Opened (RoSpec hs C) C E) : Prop :=
  opened = plainShares ∨ ∃ (parameter : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))), opened = shiftedShares prims.hash circuits D parameter
        seeds openings

/-- The fuel bound. In a recorded run of a tree with a real form of the opened sharing, from
consistent honest keys, each honest operator is done at the end. -/
def PassDone : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (opened : Opened (RoSpec hs C) C E)
    (randomizer : Option Randomizer) (operators : C.Party → OperatorState C) (tree : Tree) (state :
        net.State)
    (world : StreamState hs C), RealOpened prims circuits D opened → seedsDiffer D (fun i =>
        (operators i).keys) = false →
    ∀ r ∈ support ((simulateQ (streamWorld prims D) (executePhaseR worldRoles D net
        ([] : Record C E) (treeFuel circuits settings) state fun i =>
          (passTree prims.hash K circuits settings opened randomizer i (operators i)
              tree).run.run)).run world),
      ∀ i, i ∉ D.1 → (r.1.2 i).isDone

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [(t : ι) → SampleableType (hs.Range t)] in
/-- Both real forms of the opened sharing make no round. -/
theorem timed_realOpened (D : C.Coalition) (opened : Opened (RoSpec hs C) C E) (h : RealOpened prims
    circuits D opened) :
    ∀ b k, Timed 0 (opened b k).run := by
  rcases h with rfl | ⟨parameter, seeds, openings, rfl⟩
  · exact fun b _ => timed_pure b.v'
  · exact fun b k => Timed.localStep_bind 0 _ _ fun _ => timed_pure _

omit [Fintype E] [DecidableEq E] in
/-- `PassDone`. Both real forms of the opened sharing make no round, so `treeFuel` covers each
honest
program (`within_passTree`). -/
theorem passDone : PassDone prims K circuits settings := by
  intro D net opened randomizer operators tree state world hreal _ r hr
  exact Fuel.executePhaseR_done D net ([] : Record C E) _ _ le_rfl state _
    (fun i _ => within_passTree prims K circuits settings opened (timed_realOpened prims circuits D
        opened hreal) randomizer i
      (operators i) tree) r.1 (mem_support_phase prims D _ world r hr)

end Real

end ThresholdLeanXmssSecurity.DkgSecurityProof
