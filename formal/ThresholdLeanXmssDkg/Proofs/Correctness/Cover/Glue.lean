module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.PhaseAbort
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutBounds
public import ThresholdLeanXmssDkg.Proofs.Correctness.SharesAgree
public import ThresholdLeanXmssDkg.Proofs.Correctness.MonitorReplay
public import ThresholdLeanXmssDkg.Proofs.Correctness.HeadLaw
public import ThresholdLeanXmssDkg.Proofs.Correctness.Cover.Cells
public import ThresholdLeanXmssDkg.Proofs.Correctness.Records.Records

/-!
# The cover of a ceremony and a local tail

A run of the top tree, and the rest of a bottom tree after the cut, is one ceremony and then a
local tail with no round, and then the monitor.
With the PRF cells of the jobs at its end (`CeremonyCells`), a wrong output of such a run with
no global event is bounded by wrong opened outputs of the ceremony.
`TopCover` and `RestCover` follow from `CeremonyCells` or from `CeremonyStarted`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## A phase on the network -/

section Phase

variable (prims : Primitives hs C) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- Each honest output of a phase in `streamWorld` is an output of its program with `H` fixed to
each good `h` that agrees with the end cache. -/
theorem executePhase_onPath {α : Type} (fuel : ℕ) (st : net.State) (program : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (s : StreamState hs C) (z : (net.State × (C.Party → Option α)) × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (executePhase worldRoles D net fuel st program)).run s))
    (h : (t : ι) → hs.Range t) (hg : Good prims h) (ha : Agrees h z.2.1) :
    ∀ i, i ∉ D.1 → ∀ a, z.1.2 i = some a → some a ∈ support (simulateQ (fixHash h)
        (program i).run) := by
  unfold executePhase at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  unfold startSteps at hy
  have hseq := sequenceFin_streamWorld prims D (fun j v c => j ∉ D.1 → ∀ h, Good prims h → Agrees h
      c →
      OnPath h (program j).run v) _
    (fun j b c c' hq hle hj h hg hagree => hq hj h hg (hagree.mono hle))
        (fun j s' w hw hj h hg hagree => ?_) s y hy
  · exact executeRounds_onPath prims D D net (fun j => (program j).run) fuel st y.1 y.2 z hz h hg ha
      (fun i hi => hseq i hi h hg (ha.mono (streamWorld_run_mono prims D _ y.2 z hz)))
  simp only [hj, ↓reduceIte] at hw
  exact (advance_onPath prims D _ s' w hw).2 h hg hagree

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A phase whose honest programs end at once returns their outputs, with no round and no change of
the world. -/
theorem executePhase_ready {α : Type} (fuel : ℕ) (st : net.State) (outs : C.Party → Option α)
    (w : StreamState hs C) :
    (simulateQ (streamWorld prims D) (executePhase worldRoles D net fuel st
      fun i => ((outs i).elim failure pure : PartyM (RoSpec hs C) C E RealSpec α))).run w =
      pure ((st, fun i => if i ∈ D.1 then none else outs i), w) := by
  have hstart : startSteps worldRoles D (fun i => ((outs i).elim failure pure : PartyM
      (RoSpec hs C) C E RealSpec α)) =
      pure fun i => Step.done (if i ∈ D.1 then none else outs i) := by
    unfold startSteps
    rw [← sequenceFin_pure]
    congr 1
    funext i
    dsimp only
    split_ifs with hi
    · rfl
    · rcases outs i with _ | a
      · change (worldRoles (hs := RoSpec hs C)).honest (advance (pure none)) = _
        rw [advance_pure, worldRoles_honest_pure]
      · change (worldRoles (hs := RoSpec hs C)).honest (advance (pure (some a))) = _
        rw [advance_pure, worldRoles_honest_pure]
  unfold executePhase
  rw [hstart, pure_bind]
  cases fuel <;> simp [executeRounds, Step.isDone, Step.output]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem executeRounds_short {α : Type} (n : ℕ) :
    ∀ (fuel : ℕ) (st : net.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α),
      (∀ i ∈ D.1, steps i = .done none) → (∀ i ∉ D.1, StepTimed (fuel + n + 1) (steps i)) →
      ∀ r ∈ support (executeRounds worldRoles D net fuel st steps), ∀ i, i
          ∉ D.1 → r.2 i = none
  | 0, st, steps, _, ht, r, hr, i, hi => by
    simp only [executeRounds, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact (ht i hi).output_none
  | fuel + 1, st, steps, hD, ht, r, hr, i, hi => by
    unfold executeRounds at hr
    split_ifs at hr with hdone
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact (ht i hi).output_none
    · simp only [support_bind, Set.mem_iUnion] at hr
      obtain ⟨q, hq, hr⟩ := hr
      have e : stepRound worldRoles D net st steps =
          hybridStepRound worldRoles D (hybridOf net) noFunctionality st steps :=
        (hybridStepRound_real worldRoles D (hybridOf net) noFunctionality st steps).symm
      rw [e] at hq
      obtain ⟨hD', ht'⟩ := WorldSplit.stepRound_timed_world D (hybridOf net) noFunctionality
          (fuel + n + 1) st steps hD
        (fun j hj => by rw [show fuel + n + 1 + 1 = fuel + 1 + n + 1 by omega]; exact ht j hj) q hq
      exact executeRounds_short n fuel q.1 q.2.1 hD' ht' r hr i hi

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A phase of fewer rounds than the exact rounds of the honest programs gives no honest output. -/
theorem executePhase_short {α : Type} (a fuel : ℕ) (hlt : fuel < a) (st : net.State)
    (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) (hp : ∀ i ∉ D.1, Timed a
        (program i).run) (s : StreamState hs C)
    (z : (net.State × (C.Party → Option α)) × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (executePhase worldRoles D net fuel st program)).run s)) :
    ∀ i, i ∉ D.1 → z.1.2 i = none := by
  have hz' : z.1 ∈ support (executePhase worldRoles D net
      fuel st program) :=
    support_simulateQ_run'_subset (streamWorld prims D)
      (executePhase worldRoles D net fuel st program) s
      (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
  unfold executePhase at hz'
  simp only [support_bind, Set.mem_iUnion] at hz'
  obtain ⟨s0, hs0, hz'⟩ := hz'
  obtain ⟨hD, ht⟩ := WorldSplit.startSteps_timed_world D a program hp s0 hs0
  obtain ⟨n, rfl⟩ : ∃ n, a = fuel + n + 1 := ⟨a - fuel - 1, by omega⟩
  exact executeRounds_short D net n fuel st s0 hD ht z.1 hz'

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The split of a phase on the network after programs of exactly `a` rounds. -/
theorem executePhase_split_net {α β : Type} (a b : ℕ) (st : net.State)
    (p : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (f : C.Party → α → PartyM (RoSpec hs C) C E RealSpec β)
    (hp : ∀ i ∉ D.1, Timed a (p i).run) (w : StreamState hs C) :
    (simulateQ (streamWorld prims D)
        (executePhase worldRoles D net (a + b) st (fun i => p i >>= f i))).run w =ᵈ
      (simulateQ (streamWorld prims D)
        (executePhase worldRoles D net a st p >>= fun r =>
          executePhase worldRoles D net b r.1 (fun i => (r.2 i).elim failure (f i)))).run w := by
  have h := WorldSplit.executePhase_split prims D (hybridOf net) a b st p f hp w
  simp only [hybridOf, hybridExecutePhase_real] at h
  exact h

end Phase

/-! ## The PRF cells of a ceremony -/

section Cells

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι] in
/-- The circuit values of jobs on `hashOf` of a cache are the values on each `h` that agrees with
the cache, when the cache holds the PRF cells of the jobs. -/
theorem evalRun_hashOf_of_cells (parameter : PublicParam) (seeds : C.Term → Seed)
    (c : hs.QueryCache)
    (h : (t : ι) → hs.Range t) (ha : Agrees h c) (jobs : List Job)
    (hcells : ∀ job ∈ jobs, ∀ T, PrfCached prims c (seeds T) job.points) :
    evalRun prims circuits parameter seeds (hashOf prims c) jobs = evalRun prims circuits parameter
        seeds h jobs := by
  rw [evalRun_eq, evalRun_eq]
  congr 1
  refine List.map_congr_left fun job hjob => ?_
  have hT : ∀ x ∈ job.points, ∀ T, hashOf prims c (prims.prfCell (seeds T) x) =
      h (prims.prfCell (seeds T) x) := by
    intro x hx T
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hcells job hjob T x hx)
    rw [ha _ v hv]
    simp [hashOf, prims.fixed_prfCell, hv]
  rw [D_evalJob, D_evalJob, List.map_congr_left fun x hx => show (C.terms.map fun T =>
      prims.prfDecode (seeds T) x (hashOf prims c (prims.prfCell (seeds T) x))).foldl Tsig.xor
        ⟨0, 0⟩ = (C.terms.map fun T => prims.prfDecode (seeds T) x
          (h (prims.prfCell (seeds T) x))).foldl Tsig.xor ⟨0, 0⟩ by simp only [hT x hx]]

end Cells

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The cover of a ceremony and a local tail -/

section Cover

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in one ceremony takes exactly the rounds of its PRSS setup and its
batches under the parameter of its keys. -/
theorem timed_ceremonyProgram_start (i : C.Party) {σ : Type} (c : CeremonyStart C σ)
    (parameter : PublicParam)
    (h : ∀ keys, c.keys i = some keys → keys.publicParam = parameter) :
    Timed (setupRounds + Fuel.batchesRounds circuits settings parameter c.jobs)
      (ceremonyProgram prims K circuits settings i c).run := by
  unfold ceremonyProgram
  split
  · rename_i keys hk
    rw [← h keys hk, ← Nat.add_zero (setupRounds + _)]
    refine (Fuel.runTimed_ceremonyRun prims.hash K circuits settings i keys c.jobs c.counters).bind fun p => ?_
    rcases p with ⟨_ | outputs, st⟩
    · exact timed_failure 0
    · exact timed_pure _
  · exact timed_failure _

omit [Fintype E] [DecidableEq E] in
/-- The cells of `CeremonyCells` for each start with consistent keys.
An honest operator with no keys leaves no honest result. -/
theorem cells_of_ceremonyCells (cells : CeremonyCells prims K circuits settings)
    (hsize : 0 < settings.batchSize)
    (rounds : ℕ) (c : CeremonyStart C net.State) (w : StreamState hs C) (hw : NoMpc prims w.1)
    (hseeds : seedsDiffer D c.keys = false) :
    ∀ y ∈ support ((ceremonyPhase prims K circuits settings D net rounds c).run w), ¬ GlobalEvent prims
        y.2 →
      (∃ i, i ∉ D.1 ∧ (y.1.2 i).isSome) → ∀ job ∈ c.jobs, ∀ T, PrfCached prims y.2.1
          (gameSeeds D c.keys T) job.points := by
  intro y hy hge hout
  by_cases hdead : ∃ i, i ∉ D.1 ∧ c.keys i = none
  · obtain ⟨i, hi, hsome⟩ := hout
    rw [ceremonyDead prims K circuits settings D net rounds c w y hy hdead i hi] at hsome
    cases hsome
  · refine cells hsize D net rounds c w hw hseeds (fun i hi => ?_) y hy hge hout
    rcases hk : c.keys i with _ | keys
    · exact absurd ⟨i, hi, hk⟩ hdead
    · rfl

omit [Fintype E] [DecidableEq E] in
/-- A ceremony in `a + b` rounds has the law of the ceremony in `a` rounds, when each honest program
takes exactly `a` rounds.
The corrupt operators have no result. -/
theorem ceremonyPhase_fuel (a b : ℕ) (c : CeremonyStart C net.State)
    (htimed : ∀ i ∉ D.1, Timed a (ceremonyProgram prims K circuits settings i c).run)
        (w : StreamState hs C) :
    (ceremonyPhase prims K circuits settings D net (a + b) c).run w =ᵈ
      (fun y => ((y.1.1, fun i => if i ∈ D.1 then none else y.1.2 i), y.2)) <$>
        (ceremonyPhase prims K circuits settings D net a c).run w := by
  unfold ceremonyPhase
  have h := executePhase_split_net prims D net a b c.adversary
    (fun i => ceremonyProgram prims K circuits settings i c) (fun _ => pure) htimed w
  simp only [bind_pure] at h
  refine h.trans ?_
  simp only [simulateQ_bind, StateT.run_bind, executePhase_ready, map_eq_bind_pure_comp]
  exact .rfl

omit [Fintype E] [DecidableEq E] in
/-- A run of `a + b` rounds of a ceremony of exactly `a` rounds, a local tail and the monitor gives
a wrong output with no global event at most as likely as the ceremony gives wrong opened outputs.
It needs the PRF cells of the jobs at the end of the ceremony, and the value of the tail with `H`
fixed to each good `h` that agrees with the start cache, from right outputs on `h`. -/
theorem cover_of_tail (a b : ℕ) (c : CeremonyStart C net.State)
    (tail : C.Party → CeremonyResult → PartyM (RoSpec hs C) C E RealSpec TreeOutput)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) (w : StreamState hs C) (hw : NoMpc prims w.1)
    (htimed : ∀ i ∉ D.1, Timed a (ceremonyProgram prims K circuits settings i c).run)
    (hcells : ∀ y ∈ support ((ceremonyPhase prims K circuits settings D net a c).run w), ¬
        GlobalEvent prims y.2 →
      (∃ i, i ∉ D.1 ∧ (y.1.2 i).isSome) → ∀ job ∈ c.jobs, ∀ T, PrfCached prims y.2.1
          (gameSeeds D c.keys T) job.points)
    (htail : ∀ i, i ∉ D.1 → ∀ (o : CeremonyResult) (h : (t : ι) → hs.Range t), Good prims h →
        Agrees h w.1 →
      some o.1 = evalRun prims circuits (gameParam D c.keys) (gameSeeds D c.keys) h c.jobs →
      ∀ out, some out ∈ support (simulateQ (fixHash h) (tail i o).run) →
        some out = ThresholdLeanXmssSecurity.D prims h (GhostMonitor.monitorReference prims D keys tree))
            :
    Pr{let r ← (simulateQ (streamWorld prims D) (do
        let r ← executePhase worldRoles D net (a + b) c.adversary fun i =>
          ceremonyProgram prims K circuits settings i c >>= tail i
        let bad ← worldRoles.honest (wrongOutput prims.hash.toHash D keys tree r.2)
        pure (r, bad))).run w}[r.1.2 = true ∧ ¬ GlobalEvent prims r.2] ≤
      Pr{let r ← (ceremonyPhase prims K circuits settings D net (a + b) c).run w}[
        WrongCeremony prims circuits D c r ∧ ¬ GlobalEvent prims r.2] := by
  have hsplit := executePhase_split_net prims D net a b c.adversary
    (fun i => ceremonyProgram prims K circuits settings i c) tail htimed w
  have hL : (simulateQ (streamWorld prims D) (do
        let r ← executePhase worldRoles D net (a + b) c.adversary fun i =>
          ceremonyProgram prims K circuits settings i c >>= tail i
        let bad ← worldRoles.honest (wrongOutput prims.hash.toHash D keys tree r.2)
        pure (r, bad))).run w =ᵈ
      ((ceremonyPhase prims K circuits settings D net a c).run w >>= fun y =>
        (simulateQ (streamWorld prims D) (do
          let r ← executePhase worldRoles D net b y.1.1 fun i =>
              (y.1.2 i).elim failure (tail i)
          let bad ← worldRoles.honest (wrongOutput prims.hash.toHash D keys tree r.2)
          pure (r, bad))).run y.2) := by
    unfold ceremonyPhase
    simp only [simulateQ_bind, StateT.run_bind] at hsplit ⊢
    exact (hsplit.bind fun p => .rfl).trans (by rw [bind_assoc])
  rw [hL.prEvent_eq, (ceremonyPhase_fuel prims K circuits settings D net a b c htimed
      w).prEvent_eq, prEvent_map]
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun y => WrongCeremony prims circuits D c y ∧ ¬ GlobalEvent prims y.2) _ ?_).trans (le_of_eq ?_)
  · intro y hy hnot
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun ω hω hbad => hnot ?_
    obtain ⟨v, hv, u, hu, rfl⟩ := GhostMonitor.mem_support_run_test _ _ _ _ _ hω
    rw [GhostMonitor.wrongOutput_eq] at hu
    simp only [worldRoles_honest, free_bind, free_pure, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    have hyv : y.2.1 ≤ v.2.1 := streamWorld_run_mono prims D _ y.2 v hv
    have hvr : v.2.1 ≤ r.2.1 := streamWorld_run_mono prims D _ v.2 r hr
    have hwy : w.1 ≤ y.2.1 := streamWorld_run_mono prims D _ w y hy
    have hno : NoMpc prims r.2.1 := streamWorld_noMpc prims D _ v.2
      (streamWorld_noMpc prims D _ y.2 (streamWorld_noMpc prims D _ w hw y hy) v hv) r hr
    obtain ⟨hbad, hge⟩ := hbad
    simp only [decide_eq_true_eq] at hbad
    have hglobal : ¬ GlobalEvent prims y.2 := fun h => hge (globalEvent_mono prims (hyv.trans hvr) h)
    refine ⟨?_, hglobal⟩
    by_contra hnw
    obtain ⟨i, hi, hsome, hne⟩ := hbad
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 hsome
    have hg := good_hashOf prims r.2.1
    have ha := agrees_hashOf prims hno
    have href := (GhostMonitor.refW_monitorReference prims D keys tree).1 v.2 r hr _ hg ha
    have hpath := executePhase_onPath prims D net b y.1.1 _ y.2 v hv _ hg
        (ha.mono hvr) i hi out hout
    rcases hyi : y.1.2 i with _ | o
    · rw [hyi] at hpath
      simp [OptionT.run_failure] at hpath
    rw [hyi] at hpath
    have hcell := hcells y hy hglobal ⟨i, hi, by rw [hyi]; rfl⟩
    have hright : some o.1 = evalRun prims circuits (gameParam D c.keys) (gameSeeds D c.keys)
        (hashOf prims r.2.1) c.jobs := by
      rw [← evalRun_hashOf_of_cells prims circuits _ _ y.2.1 _ (ha.mono
          (hyv.trans hvr)) c.jobs hcell]
      by_contra hw'
      exact hnw ⟨i, hi, o, hyi, hw'⟩
    refine hne ?_
    rw [hout, href]
    exact htail i hi o _ hg (ha.mono (hwy.trans (hyv.trans hvr))) hright out hpath
  · refine prEvent_congr _ _ _ fun y => ?_
    simp only [WrongCeremony]
    constructor
    · rintro ⟨⟨i, hi, o, ho, hw'⟩, hg⟩
      exact ⟨⟨i, hi, o, by simpa [hi] using ho, hw'⟩, hg⟩
    · rintro ⟨⟨i, hi, o, ho, hw'⟩, hg⟩
      exact ⟨⟨i, hi, o, by simpa [hi] using ho, hw'⟩, hg⟩

end Cover

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open EthLib.Cryptography.HashSig (HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The local steps of `H` with `H` fixed -/

section Fixed

variable (prims : Primitives hs C) (h : (t : ι) → hs.Range t)

/-- A call of `H`. -/
def HCall : (RoSpec hs C).Domain → Prop
  | .inl _ => True
  | .inr _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A local step of a computation that calls only `H` has, with `H` fixed to `h`, the value
of `D`. -/
theorem fixHash_oracleStep {β : Type} (oa : OracleComp (RoSpec hs C) β)
    (hq : AllQueriesSatisfy oa (HCall (hs := hs) (C := C))) :
    simulateQ (fixHash (E := E) (G := RealSpec) h)
        (oracleStep oa : PartyM (RoSpec hs C) C E RealSpec β).run =
      pure (some (D prims h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [oracleStep_pure]; rfl
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hq
    rcases t with q | x
    · have h1 := fixHash_oracleStep_map_query prims (E := E) (G := RealSpec) h q id
      simp only [id_map] at h1
      rw [oracleStep_bind, OptionT.run_bind, Option.elimM, simulateQ_bind]
      erw [h1, pure_bind]
      simp only [Option.elim, ih _ (hq.2 _)]
      rw [D_bind h]
      congr 3
    · exact hq.1.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem allQueries_hCall_map {β : Type} {t : ι} (f : hs.Range t → β) :
    AllQueriesSatisfy (f <$> (query (spec := RoSpec hs C) (.inl t) : OracleComp (RoSpec hs C) _))
      (HCall (hs := hs) (C := C)) := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial)
    fun _ => allQueriesSatisfy_pure _ _

/-- The signing hash calls of `prims` as computations that call only `H`. -/
def hTsig : Tsig.Hash C (GameCount.Only (spec := RoSpec hs C) (HCall (hs := hs) (C := C))) where
  lanes input := ⟨roLanes prims input, allQueries_hCall_map _⟩
  prf seed x := ⟨roPrf prims seed x, allQueries_hCall_map _⟩
  mask key x message J := ⟨roMask prims key x message J, allQueries_hCall_map _⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapHash_hTsig : mapHash GameCount.onlyVal (hTsig prims) = roTsig prims := rfl

end Fixed

/-! ## The circuits on the inputs of the MPC -/

section Agree

/-- The circuits compute a function `Th`, and with `H` fixed to each good `h` each lanes call on
an input of the MPC gives the value of `Th`. -/
def CircuitsAgree (circuits : Circuits) (prims : Primitives hs C) : Prop :=
  ∃ Th : HashInput → HashOutput, CircuitsCompute C circuits Th ∧
    ∀ h, Good prims h → ∀ x, MpcInput (lanesBytes x) →
      (tsigAt prims h).lanes x = (fixedHash C Th).lanes x

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem circuitsAgree_typed (circuits : Circuits) (Th : HashInput → HashOutput) (aes : Aes)
    (hc : CircuitsCompute C circuits Th) :
    CircuitsAgree circuits (Primitives.typed (C := C) Th aes) :=
  ⟨Th, hc, fun h hg => tsigAt_lanes_typed Th aes h hg⟩

end Agree

/-! ## The top tree -/

section Top

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The local tail of the top tree after its ceremony at an operator, namely the leaves and the
root of the chain ends.
An operator with no keys aborts. -/
def topTail (operator : OperatorState C) (o : CeremonyResult) : PartyM
    (RoSpec hs C) C E RealSpec TreeOutput :=
  match operator.keys with
  | some keys => oracleStep (topOutputOf (roTsig prims) keys.publicParam (topEnds o.1))
  | none => failure

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of the top tree is its ceremony and then its local tail. -/
theorem treeProgram_top (i : C.Party) {σ : Type} (s : RealState C σ) :
    treeProgram prims.hash K circuits settings i (s.operators i) .top =
      ceremonyProgram prims K circuits settings i (topStart s) >>= topTail prims (s.operators i) := by
  unfold treeProgram ceremonyProgram topTail topStart
  rcases hk : (s.operators i).keys with _ | keys
  · simp only [hk, failure_bind]
  · simp only [hk]
    unfold newTree newTreeWith
    simp only [ceremonyOutput, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
    refine bind_congr fun p => ?_
    rcases p with ⟨_ | outputs, st⟩
    · simp [Option.elim]
    · simp only [Option.elim, pure_bind, topOutputOf_ceremonyHash, StateT.run_map, StateT.run_lift,
        map_bind, bind_assoc, map_pure, localStep_topOutputOf]
      simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem allQueries_topOutputOf (parameter : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    AllQueriesSatisfy (topOutputOf (roTsig prims) parameter chainEnds) (HCall (hs := hs) (C := C)) := by
  rw [← mapHash_hTsig, ← topOutputOf_map_monad (m := GameCount.Only (spec := RoSpec hs C)
    (HCall (hs := hs) (C := C))) GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact GameCount.allQueries_onlyVal _

end Top

/-! ## The clean world -/

section Clean

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] in
/-- A ceremony from the clean world has the law of the ceremony on wrong outputs with no global
event. -/
theorem ceremonyPhase_clean (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (rounds : ℕ)
    (c : CeremonyStart C net.State) (w : StreamState hs C) :
    Pr{let r ← (ceremonyPhase prims K circuits settings D net rounds c).run
        (MpcCells.cleanWorld prims w)}[
        WrongCeremony prims circuits D c r ∧ ¬ GlobalEvent prims r.2] =
      Pr{let r ← (ceremonyPhase prims K circuits settings D net rounds c).run w}[
        WrongCeremony prims circuits D c r ∧ ¬ GlobalEvent prims r.2] := by
  unfold ceremonyPhase
  rw [MpcCells.streamWorld_run_clean, prEvent_map]
  refine prEvent_congr _ _ _ fun r => ?_
  simp only [WrongCeremony, WrongOutputs, Prod.map_fst, Prod.map_snd, id_eq, MpcCells.cleanWorld,
    ThresholdLeanXmssSecurity.DkgCorrectnessProof.CeremonyRecords.hashOf_cleanCache]
  rw [show ((MpcCells.cleanCache prims r.2.1, r.2.2) : StreamState hs C) =
      MpcCells.cleanWorld prims r.2 from rfl, MpcCells.globalEvent_cleanWorld]

end Clean

/-! ## The reference of the monitor with `H` fixed -/

section Reference

variable (prims : Primitives hs C) (circuits : Circuits)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem D_topTree (h : (t : ι) → hs.Range t) (parameter : PublicParam) (seeds : C.Term → Seed) :
    D prims h (Tsig.topTree (roTsig prims) parameter seeds) =
      (Tsig.topTree (tsigAt prims h) parameter seeds).run :=
  ThresholdLeanXmss.Reduction.MapMonad.topTree_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl) (roTsig prims) parameter seeds

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem D_topLeaves (h : (t : ι) → hs.Range t) (parameter : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    D prims h (topLeaves (roTsig prims) parameter chainEnds) =
      (topLeaves (tsigAt prims h) parameter chainEnds).run := by
  rw [← ThresholdLeanXmss.Dkg.topLeaves_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl)]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- With `H` fixed to `h`, the reference of the monitor at the top tree is the clear top tree. -/
theorem D_monitorReference_top (h : (t : ι) → hs.Range t) (D' : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) :
    D prims h (GhostMonitor.monitorReference prims D' keys .top) =
      (referenceTree (tsigAt prims h) (Tsig.F (tsigAt prims h) (gameSeeds D' keys))
        (gameParam D' keys) emptyHeld .top).run := by
  rw [referenceTree_top]
  unfold GhostMonitor.monitorReference
  rw [D_bind, D_map, D_topTree, D_topLeaves]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- With `H` fixed to `h`, the reference of the monitor at bottom tree `b` is the clear bottom
tree, when the kept top tree is the clear top tree. -/
theorem D_monitorReference_bottom (h : (t : ι) → hs.Range t) (D' : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (hheld : held = ⟨(D prims h (Ready.refTop prims D' keys)).2,
      (D prims h (Ready.refTop prims D' keys)).1.root⟩) :
    D prims h (GhostMonitor.monitorReference prims D' keys (.bottom b)) =
      (referenceTree (tsigAt prims h) (Tsig.F (tsigAt prims h) (gameSeeds D' keys))
        (gameParam D' keys) held (.bottom b)).run := by
  have hr : D prims h (Ready.refTop prims D' keys) =
      ((Tsig.topTree (tsigAt prims h) (gameParam D' keys) (gameSeeds D' keys)).run,
        (topLeaves (tsigAt prims h) (gameParam D' keys)
          (Tsig.topTree (tsigAt prims h) (gameParam D' keys) (gameSeeds D' keys)).run.chainEnds).run)
      := by
    unfold Ready.refTop
    rw [D_bind, D_bind, D_pure, D_topTree, D_topLeaves]
  rw [hr] at hheld
  rw [referenceTree_bottom (tsigAt prims h) (gameSeeds D' keys) (gameParam D' keys)
    (Tsig.topTree (tsigAt prims h) (gameParam D' keys) (gameSeeds D' keys)).run held
    (by rw [hheld]) (by rw [hheld]) b]
  unfold GhostMonitor.monitorReference
  rw [D_bind, D_map, D_topTree, ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl)]
  rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem refW_refTop (D' : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) :
    GhostMonitor.RefW prims D' (Ready.refTop prims D' keys) := by
  unfold Ready.refTop
  exact GhostMonitor.refW_bind prims D' _ _ (GhostMonitor.refW_topTree prims D' _ _) fun _ =>
    GhostMonitor.refW_bind prims D' _ _ (GhostMonitor.refW_topLeaves prims D' _ _) fun _ =>
      GhostMonitor.refW_pure prims D' _

end Reference

/-! ## `TopCover` -/

section TopLeaf

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- `TopCover` from the PRF cells of a ceremony. -/
theorem topCover_of_cells (cells : CeremonyCells prims K circuits settings) :
    TopCover prims K circuits settings (CircuitsAgree circuits) := by
  intro hsize compute budget D net s world ready _
  obtain ⟨Th, hc, hH⟩ := compute
  rw [← ceremonyPhase_clean]
  have hL : Pr{let r ← (streamTreeRun prims K circuits settings D net .top s).run world}[
      r.1.2 = true ∧ ¬ GlobalEvent prims r.2] =
      Pr{let r ← (streamTreeRun prims K circuits settings D net .top s).run
          (MpcCells.cleanWorld prims world)}[
        r.1.2 = true ∧ ¬ GlobalEvent prims r.2] := by
    rw [MpcCells.streamTreeRun_clean, prEvent_map]
    refine prEvent_congr _ _ _ fun r => ?_
    simp only [Prod.map_fst, Prod.map_snd, id_eq, MpcCells.globalEvent_cleanWorld]
  rw [hL]
  have hw : NoMpc prims (MpcCells.cleanWorld prims world).1 := MpcCells.noMpc_cleanCache prims _
  have ready' := MpcCells.runReady_cleanWorld prims budget D ready
  generalize MpcCells.cleanWorld prims world = w at ready' hw ⊢
  obtain ⟨parameter, hpar⟩ := exists_parameter D s ready'.1
  have hj : (topStart (σ := net.State) s).jobs = topJobs := by simp only [topStart]
  obtain ⟨a, ha⟩ : ∃ a, setupRounds + Fuel.batchesRounds circuits settings parameter
      (topStart s).jobs = a :=
    ⟨_, rfl⟩
  have hale : a ≤ treeFuel circuits settings := by
    have := topRounds_le circuits settings parameter
    rw [hj] at ha
    unfold treeFuel
    unfold Fuel.batchesRounds at ha
    omega
  obtain ⟨b, hb⟩ : ∃ b, treeFuel circuits settings = a + b := ⟨_, (Nat.add_sub_cancel' hale).symm⟩
  have htimed : ∀ i ∉ D.1, Timed a (ceremonyProgram prims K circuits settings i (topStart s)).run := by
    intro i hi
    rw [← ha]
    exact timed_ceremonyProgram_start prims K circuits settings i (topStart s) parameter (hpar i hi)
  unfold streamTreeRun
  rw [show (fun i => treeProgram prims.hash K circuits settings i (s.operators i) .top) =
      fun i => ceremonyProgram prims K circuits settings i (topStart s) >>=
        topTail prims (s.operators i) from
    funext fun i => treeProgram_top prims K circuits settings i s, hb]
  refine cover_of_tail prims K circuits settings D net a b (topStart s)
    (fun i => topTail prims (s.operators i)) (fun i => (s.operators i).keys) .top w hw htimed
    (cells_of_ceremonyCells prims K circuits settings D net cells hsize a
        (topStart s) w hw ready'.1) ?_
  intro i hi o h hg _ hright out hpath
  rcases hk : (s.operators i).keys with _ | keys
  · simp only [topTail, hk] at hpath
    simp [OptionT.run_failure] at hpath
  simp only [topTail, hk] at hpath
  rw [fixHash_oracleStep prims h _ (allQueries_topOutputOf prims _ _)] at hpath
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hpath
  rw [hpath]
  have hparam := parameter_eq_gameParameter D (fun j => (s.operators j).keys) ready'.1 i hi keys hk
  rw [D_monitorReference_top, ← ceremonyAt_eq_referenceTree prims circuits hc (hH h hg),
    ceremonyAt_top]
  rw [hj, evalRun_eq] at hright
  change some o.1 = some (topJobs.map fun job => ThresholdLeanXmssSecurity.D prims h (roEvalJob prims circuits
    (gameParam D fun j => (s.operators j).keys) (gameSeeds D fun j => (s.operators j).keys)
      job)) at hright
  rw [Option.some.injEq] at hright
  rw [hright, hparam]

end TopLeaf

/-! ## The programs of a bottom tree as ceremonies and local tails -/

section BottomPrograms

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The local end of a bottom tree after its signature ceremony, from the result `x` of the search
and the opened values, as a computation of `H`. -/
def secondEnd (parameter : PublicParam) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V)
    (values : List (List Bit)) : OracleComp (RoSpec hs C) (Option TreeOutput) := do
  let path ← heldPath (roTsig prims) parameter held b
  let topRoot ← layerRoot (roTsig prims).lanes parameter .top b.val x.2.1.toArray
    (signatureOf x.2.2.1 values path)
  pure (if topRoot ≠ some held.root then none else
    some (.bottom ⟨(bottomOpened x.1).1, (bottomOpened x.1).2.1, x.2.1,
      signatureOf x.2.2.1 values path⟩))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem allQueries_secondEnd (parameter : PublicParam) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V)
    (values : List (List Bit)) :
    AllQueriesSatisfy (secondEnd prims parameter held b x values) (HCall (hs := hs) (C := C)) := by
  have hmap : ∀ {β : Type} (y : β), GameCount.onlyVal (pure y : GameCount.Only
      (spec := RoSpec hs C) (HCall (hs := hs) (C := C)) β) = pure y := fun _ => rfl
  have hbind : ∀ {β γ : Type} (y : GameCount.Only (spec := RoSpec hs C) (HCall (hs := hs) (C := C)) β)
      (g : β → GameCount.Only (spec := RoSpec hs C) (HCall (hs := hs) (C := C)) γ),
      GameCount.onlyVal (y >>= g) = GameCount.onlyVal y >>= fun c => GameCount.onlyVal (g c) :=
    fun _ _ => rfl
  unfold secondEnd
  refine allQueriesSatisfy_bind ?_ fun path => allQueriesSatisfy_bind ?_ fun _ =>
    allQueriesSatisfy_pure _ _
  · rw [← mapHash_hTsig, ← heldPath_map_monad (m := GameCount.Only (spec := RoSpec hs C)
      (HCall (hs := hs) (C := C))) GameCount.onlyVal hmap hbind]
    exact GameCount.allQueries_onlyVal _
  · rw [show (roTsig prims).lanes = fun y => GameCount.onlyVal ((hTsig prims).lanes y) from rfl,
      ← layerRoot_map_monad (m := GameCount.Only (spec := RoSpec hs C)
        (HCall (hs := hs) (C := C))) GameCount.onlyVal hmap hbind]
    exact GameCount.allQueries_onlyVal _

/-- The local end of a bottom tree after its signature ceremony at an operator, from the result `x`
of the search.
An operator with no keys or no top tree aborts. -/
def secondTail (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (o : CeremonyResult) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match operator.keys, operator.top with
  | some keys, some held => oracleStep (secondEnd prims keys.publicParam held b x o.1) >>=
      fun out => out.elim failure pure
  | _, _ => failure

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of a bottom tree after the cut is its signature ceremony and then the local end. -/
theorem bottomTail_split (i : C.Party) {σ : Type} (s : RealState C σ) (b : Fin (2 ^ LAYER_HEIGHT))
    (st : σ) (x : HeadResult) :
    CheckTiming.bottomTail prims K circuits settings i (s.operators i) b x =
      ceremonyProgram prims K circuits settings i (secondStart b s st x) >>=
        secondTail prims (E := E) (s.operators i) b x.1 := by
  unfold CheckTiming.bottomTail ceremonyProgram secondStart aliveKeys secondTail
  rcases hk : (s.operators i).keys with _ | keys <;> rcases ht : (s.operators i).top with _ | held
  · simp only [hk, ht, failure_bind]
  · simp only [hk, ht, failure_bind]
  · simp only [hk, ht, failure_bind]
  · simp only [hk, ht, CheckTiming.secondPart, StateT.run_bind, bind_assoc]
    refine bind_congr fun p => ?_
    rcases p with ⟨_ | values, st'⟩
    · simp only [Option.elim, StateT.run_pure, pure_bind, failure_bind]
    · simp only [Option.elim, pure_bind, secondEnd, oracleStep_bind, oracleStep_pure, bind_assoc,
        stepLift]
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine bind_congr fun path => bind_congr fun topRoot => ?_
      split_ifs <;> simp

end BottomPrograms

/-! ## Helpers of the rest of a bottom tree -/

section RestHelpers

variable (prims : Primitives hs C) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A phase reads only the programs of the honest operators. -/
theorem executePhase_congr {α : Type} (fuel : ℕ) (st : net.State) (p q : C.Party → PartyM
    (RoSpec hs C) C E RealSpec α)
    (h : ∀ i, i ∉ D.1 → p i = q i) :
    executePhase worldRoles D net fuel st p = executePhase worldRoles
        D net fuel st q := by
  unfold executePhase startSteps
  congr 2
  funext i
  split_ifs with hi
  · rfl
  · rw [h i hi]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A phase with no honest output gives no wrong output. -/
theorem monitor_false (fuel : ℕ) (st : net.State) (prog : C.Party → PartyM
    (RoSpec hs C) C E RealSpec TreeOutput)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) (w : StreamState hs C)
    (hnone : ∀ v ∈ support ((simulateQ (streamWorld prims D)
      (executePhase worldRoles D net fuel st prog)).run w), ∀ i, i ∉ D.1 →
          v.1.2 i = none) :
    ∀ ω ∈ support ((simulateQ (streamWorld prims D) (do
      let r ← executePhase worldRoles D net fuel st prog
      let bad ← worldRoles.honest (wrongOutput prims.hash.toHash D keys tree r.2)
      pure (r, bad))).run w), ω.1.2 = false := by
  intro ω hω
  obtain ⟨v, hv, u, hu, rfl⟩ := GhostMonitor.mem_support_run_test _ _ _ _ _ hω
  rw [GhostMonitor.wrongOutput_eq] at hu
  simp only [worldRoles_honest, free_bind, free_pure, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hu
  obtain ⟨r, -, rfl⟩ := hu
  simp only [decide_eq_false_iff_not]
  rintro ⟨i, hi, hsome, -⟩
  rw [hnone v hv i hi] at hsome
  cases hsome

end RestHelpers

/-! ## The cut of a bottom tree -/

section CutHead

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [Field E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem aliveKeys_eq_some {σ : Type} (s : RealState C σ) (i : C.Party) (k : Tsig.Keys C)
    (h : aliveKeys s i = some k) :
    (s.operators i).keys = some k ∧ ∃ top, (s.operators i).top = some top := by
  unfold aliveKeys at h
  split at h
  · rename_i hk ht
    cases h
    exact ⟨hk, _, ht⟩
  · cases h

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The local search of the head is one local step of `headSearchHash`. -/
theorem headSearch_eq (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT)) (o : CeremonyResult) :
    headSearch (E := E) prims parameter b o = (oracleStep (headSearchHash prims parameter b o.1) >>=
      fun g => g.elim failure fun y => pure ((o.1, y), o.2) :
        PartyM (RoSpec hs C) C E RealSpec HeadResult) :=
  rfl

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, a result of a local step of `oa` and then the head result is the value
of `oa` under `h`. -/
theorem oracleStep_head_fixed (h : (t : ι) → hs.Range t)
    (oa : OracleComp (RoSpec hs C) (Option (Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V)))
    (hq : AllQueriesSatisfy oa (HCall (hs := hs) (C := C))) (o : CeremonyResult) (x : HeadResult)
    (hx : some x ∈ support (simulateQ (fixHash h) (oracleStep oa >>= fun g =>
      g.elim failure fun y => pure ((o.1, y), o.2) : PartyM (RoSpec hs C) C E RealSpec
        HeadResult).run)) :
    D prims h oa = some x.1.2 ∧ x.1.1 = o.1 ∧ x.2 = o.2 := by
  rw [OptionT.run_bind, Option.elimM, simulateQ_bind, fixHash_oracleStep prims h oa hq,
    pure_bind] at hx
  generalize D prims h oa = r at hx ⊢
  rcases r with _ | y
  · simp [OptionT.run_failure] at hx
  · simp only [Option.elim, OptionT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    exact ⟨rfl, rfl, rfl⟩

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, a result of the search of the head is the search with `H` fixed on
the outputs of the first ceremony, with the counters of the first ceremony. -/
theorem headSearch_fixed (h : (t : ι) → hs.Range t) (parameter : PublicParam)
    (b : Fin (2 ^ LAYER_HEIGHT)) (o : CeremonyResult) (x : HeadResult)
    (hx : some x ∈ support (simulateQ (fixHash h) (headSearch (E := E) prims parameter b o).run)) :
    D prims h (headSearchHash prims parameter b o.1) = some x.1.2 ∧ x.1.1 = o.1 ∧ x.2 = o.2 := by
  rw [headSearch_eq] at hx
  exact oracleStep_head_fixed prims h _ ((allQueries_headSearchHash prims parameter b o.1).mono
    fun t ht => by rcases t with t | t; exacts [trivial, ht.elim]) o x hx

/-- At the cut of a bottom tree each honest operator holds the head result `x`, with no global
event.
Each honest operator has keys and a top tree, `x` is the search on its first outputs with `H`
fixed to each good `h` that agrees with the cut cache, and that cache holds the PRF cells. -/
theorem cut_head (cells : CeremonyCells prims K circuits settings) (hsize : 0 < settings.batchSize)
    (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (b : Fin
        (2 ^ LAYER_HEIGHT)) (s : RealState C net.State)
    (world : StreamState hs C) (hw : NoMpc prims world.1) (n : ℕ) (hseeds : seedsDiffer D (fun i =>
        (s.operators i).keys) = false)
    (z : (net.State × (C.Party → Option HeadResult)) × StreamState hs C)
    (hz : z ∈ support ((bottomCut prims K circuits settings D net b s n).run world))
        (x : HeadResult)
    (hx : ∀ i, i ∉ D.1 → z.1.2 i = some x) (hge : ¬ GlobalEvent prims z.2) (i : C.Party)
    (hi : i ∉ D.1)
    (h : (t : ι) → hs.Range t) (hg : Good prims h) (ha : Agrees h z.2.1) :
    ∃ keys, (s.operators i).keys = some keys ∧ (∀ j, j ∉ D.1 → aliveKeys s j =
        (s.operators j).keys) ∧
      ThresholdLeanXmssSecurity.D prims h (headSearchHash prims keys.publicParam b x.1.1) =
        some x.1.2 ∧
      ∀ job ∈ bottomJobs b, ∀ T, PrfCached prims z.2.1 (gameSeeds D (aliveKeys s) T)
        job.points := by
  obtain ⟨parameter, hpar⟩ := exists_parameter D s hseeds
  have hkeys : seedsDiffer D (aliveKeys s) = false := seedsDiffer_sub D _ _
      (aliveKeys_some s) hseeds
  obtain ⟨a, ha1⟩ : ∃ a, setupRounds + Fuel.batchesRounds circuits settings parameter
      (firstStart b s).jobs = a :=
    ⟨_, rfl⟩
  have htimed : ∀ j ∉ D.1, Timed a (ceremonyProgram prims K circuits settings j
      (firstStart b s)).run := by
    intro j hj
    rw [← ha1]
    exact timed_ceremonyProgram_start prims K circuits settings j (firstStart b s) parameter
      fun k hk => hpar j hj k (aliveKeys_some s j k hk)
  by_cases hlt : n < a
  · have hfirst : CheckTiming.firstRounds circuits settings parameter (.bottom b) = a := by
      rw [← ha1]
      exact (CheckTiming.batchesRounds_eq circuits settings parameter (bottomJobs b)).symm
    have hnone := executePhase_short prims D net a n hlt s.adversary _
      (fun j hj => hfirst ▸ CheckTiming.timed_bottomHead prims K circuits settings parameter j
          (s.operators j) b
        (hpar j hj)) world z hz i hi
    rw [hx i hi] at hnone
    cases hnone
  obtain ⟨b₁, rfl⟩ : ∃ b₁, n = a + b₁ := ⟨n - a, by omega⟩
  have hsplit := executePhase_split_net prims D net a b₁ s.adversary
    (fun j => ceremonyProgram prims K circuits settings j (firstStart b s))
    (fun j => headSearch prims (headParameter s j) b) htimed world
  beta_reduce at hsplit
  have hz' : z ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net
      (a + b₁) s.adversary fun j =>
        CheckTiming.bottomHead prims K circuits settings j (s.operators j) b)).run world) := hz
  rw [show (fun j => CheckTiming.bottomHead prims K circuits settings j (s.operators j) b) =
      fun j => ceremonyProgram prims K circuits settings j (firstStart b s) >>=
        headSearch prims (headParameter s j) b from
    funext fun j => bottomHead_eq prims K circuits settings b s j] at hz'
  rw [support_eq_of_evalDistEq hsplit] at hz'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz'
  obtain ⟨y, hy, hzy⟩ := hz'
  have hyz : y.2.1 ≤ z.2.1 := streamWorld_run_mono prims D _ y.2 z hzy
  have hpath := executePhase_onPath prims D net b₁ y.1.1 _ y.2 z hzy h hg ha i hi x (hx i hi)
  rcases hyi : y.1.2 i with _ | o
  · rw [hyi] at hpath
    simp [OptionT.run_failure] at hpath
  rw [hyi, Option.elim_some] at hpath
  have halive : ∀ j, j ∉ D.1 → ∃ k, aliveKeys s j = some k := by
    intro j hj
    by_contra hnot
    have hdead : ∃ j, j ∉ D.1 ∧ (firstStart b s).keys j = none :=
      ⟨j, hj, Option.eq_none_iff_forall_not_mem.2 fun k hk => hnot ⟨k, hk⟩⟩
    have := ceremonyDead prims K circuits settings D net a (firstStart b s) world y hy hdead i hi
    rw [hyi] at this
    cases this
  obtain ⟨k, hk⟩ := halive i hi
  obtain ⟨hki, -⟩ := aliveKeys_eq_some s i k hk
  refine ⟨k, hki, fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨kj, hkj⟩ := halive j hj
    rw [hkj, (aliveKeys_eq_some s j kj hkj).1]
  · obtain ⟨hv, h1, -⟩ := headSearch_fixed prims h _ b o x hpath
    have hp : headParameter s i = k.publicParam := by simp [headParameter, hki]
    rw [hp, ← h1] at hv
    exact hv
  · intro job hjob T
    exact (cells_of_ceremonyCells prims K circuits settings D net cells hsize a
        (firstStart b s) world hw hkeys y hy
      (fun hgy => hge (globalEvent_mono prims hyz hgy)) ⟨i, hi, by rw [hyi]; rfl⟩ job hjob T).mono
        prims hyz

end CutHead

/-! ## `RestCover` -/

section RestLeaf

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The local end of a bottom tree takes no round. -/
theorem timed_secondTail (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (o : CeremonyResult) :
    Timed 0 (secondTail prims (E := E) operator b x o).run := by
  unfold secondTail
  split
  · rw [← Nat.add_zero 0]
    exact (timed_oracleStep _).bind fun out => by
      rcases out with _ | out
      · exact timed_failure 0
      · exact timed_pure out
  · exact timed_failure 0

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The local end of a bottom tree at an operator with keys and a top tree. -/
theorem secondTail_some (operator : OperatorState C) (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (o : CeremonyResult)
    (keys : Tsig.Keys C) (held : HeldTop) (hk : operator.keys = some keys)
    (ht : operator.top = some held) :
    secondTail prims (E := E) operator b x o =
      (oracleStep (secondEnd prims keys.publicParam held b x o.1) >>= fun out =>
        out.elim failure pure : PartyM (RoSpec hs C) C E RealSpec TreeOutput) := by
  unfold secondTail
  rw [hk, ht]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With `H` fixed to `h`, a result of a local step of `oa` and then its value is the value of
`oa` under `h`. -/
theorem oracleStep_elim_fixed {β : Type} (h : (t : ι) → hs.Range t)
    (oa : OracleComp (RoSpec hs C) (Option β)) (hq : AllQueriesSatisfy oa (HCall (hs := hs) (C := C)))
    (out : β)
    (hx : some out ∈ support (simulateQ (fixHash h) (oracleStep oa >>= fun r =>
      r.elim failure pure : PartyM (RoSpec hs C) C E RealSpec β).run)) :
    some out = D prims h oa := by
  rw [OptionT.run_bind, Option.elimM, simulateQ_bind, fixHash_oracleStep prims h oa hq,
    pure_bind] at hx
  generalize D prims h oa = r at hx ⊢
  rcases r with _ | v
  · simp [OptionT.run_failure] at hx
  · simp only [Option.elim, OptionT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff, Option.some.injEq] at hx
    rw [hx]

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The search of the head as its root, its lanes call and its randomizer search. -/
theorem headSearchHash_eq (parameter : PublicParam) (b : Fin (2 ^ LAYER_HEIGHT))
    (outputs : List (List Bit)) :
    headSearchHash prims parameter b outputs = (do
      let root ← Tsig.treeRoot (roTsig prims) parameter .bottom (unsignedOf outputs).ends b.val
      let lanes ← (roTsig prims).lanes (thInput parameter (.rnd .top (topKey b))
          ((bottomOpened outputs).2.2.toArray ++ root.toArray))
      let g ← Internal.findCodeword (roTsig prims).lanes parameter .top (topKey b) root.toArray
          (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS
      pure (g.map fun g => (root, g.1, g.2))) :=
  rfl

/-- `RestCover` from a start with no MPC cell in the hash cache. -/
theorem restCover_core (cells : CeremonyCells prims K circuits settings)
    (hsize : 0 < settings.batchSize)
    (compute : CircuitsAgree circuits prims)
    (budget : StartBudget) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (s : RealState C net.State) (world : StreamState hs C) (hw : NoMpc prims world.1) (n m : ℕ)
    (ready : RunReady prims budget D s world)
    (z : (net.State × (C.Party → Option HeadResult)) × StreamState hs C)
    (hz : z ∈ support ((bottomCut prims K circuits settings D net b s n).run world))
        (x : HeadResult)
    (hx : ∀ i, i ∉ D.1 → z.1.2 i = some x) (hfw : ¬ FirstWrong prims circuits D b s z) :
    Pr{let y ← (bottomRest prims K circuits settings D net b s z.1.1 z.1.2 m).run z.2}[
        y.1.2 = true ∧ ¬ GlobalEvent prims y.2] ≤
      Pr{let r ← (ceremonyPhase prims K circuits settings D net m
          (secondStart b s z.1.1 x)).run z.2}[
        WrongCeremony prims circuits D (secondStart b s z.1.1 x) r ∧ ¬ GlobalEvent prims r.2] := by
  obtain ⟨Th, hc, hH⟩ := compute
  by_cases hge : GlobalEvent prims z.2
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h =>
      h.2 (cutMonotone prims K circuits settings D net b s z.1.1 z.1.2 m z.2 hge y hy)]
    exact bot_le
  have hwz : world.1 ≤ z.2.1 := streamWorld_run_mono prims D _ world z hz
  have hz2 : NoMpc prims z.2.1 := streamWorld_noMpc prims D _ world hw z hz
  obtain ⟨parameter, hpar⟩ := exists_parameter D s ready.1
  have hkeys : seedsDiffer D (aliveKeys s) = false := seedsDiffer_sub D _ _
      (aliveKeys_some s) ready.1
  obtain ⟨a, ha⟩ : ∃ a, setupRounds + Fuel.batchesRounds circuits settings parameter
      (secondStart b s z.1.1 x).jobs = a := ⟨_, rfl⟩
  have htimed : ∀ j ∉ D.1, Timed a (ceremonyProgram prims K circuits settings j
      (secondStart b s z.1.1 x)).run := by
    intro j hj
    rw [← ha]
    exact timed_ceremonyProgram_start prims K circuits settings j (secondStart b s z.1.1 x)
      parameter fun k hk => hpar j hj k (aliveKeys_some s j k hk)
  have hprog : executePhase worldRoles D net m z.1.1 (fun i =>
      (z.1.2 i).elim failure (CheckTiming.bottomTail prims K circuits settings i
        (s.operators i) b)) =
      executePhase worldRoles D net m z.1.1 (fun i =>
        ceremonyProgram prims K circuits settings i (secondStart b s z.1.1 x) >>= secondTail prims
            (s.operators i) b x.1) :=
    executePhase_congr D net m z.1.1 _ _ fun i hi => by
      rw [hx i hi, Option.elim_some, bottomTail_split prims K circuits settings i s b z.1.1 x]
  unfold bottomRest
  rw [hprog]
  by_cases hlt : m < a
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h => ?_) bot_le
    have hfalse := monitor_false prims D net m z.1.1 _ (fun i => (s.operators i).keys)
        (.bottom b) z.2
      (fun v hv => executePhase_short prims D net a m hlt z.1.1 _ (fun j hj => by
        simpa only [Nat.add_zero] using (htimed j hj).bind (n := 0) fun o => timed_secondTail
          prims _ b x.1 o)
        z.2 v hv) y hy
    rw [hfalse] at h
    exact absurd h.1 (by simp)
  obtain ⟨b₂, rfl⟩ : ∃ b₂, m = a + b₂ := ⟨m - a, by omega⟩
  refine cover_of_tail prims K circuits settings D net a b₂ (secondStart b s z.1.1 x)
    (fun i => secondTail prims (s.operators i) b x.1) (fun i => (s.operators i).keys)
        (.bottom b) z.2 hz2 htimed
    (cells_of_ceremonyCells prims K circuits settings D net cells hsize a _ z.2 hz2 hkeys) ?_
  intro i hi o h hg haz hright out hpath
  obtain ⟨k, hki, halive, hfirst, hcells⟩ :=
    cut_head prims K circuits settings cells hsize D net b s world hw n ready.1 z hz x hx hge i hi
        h hg haz
  rcases ht : (s.operators i).top with _ | held
  · simp [secondTail, hki, ht, OptionT.run_failure] at hpath
  rw [secondTail_some prims _ b x.1 o k held hki ht] at hpath
  have hval := oracleStep_elim_fixed prims h _ (allQueries_secondEnd prims _ _ _ _ _) out hpath
  rw [hval]
  have hS := gameSeeds_congr D halive
  have hP := gameParam_congr D halive
  have hparam := parameter_eq_gameParameter D (fun j => (s.operators j).keys) ready.1 i hi k hki
  have hfirstRight : some x.1.1 = evalRun prims circuits (gameParam D fun j =>
      (s.operators j).keys)
      (gameSeeds D fun j => (s.operators j).keys) h (bottomJobs b) := by
    have h1 : ¬ WrongOutputs prims circuits D (fun j => (s.operators j).keys)
        (bottomJobs b) z.2.1 x.1.1 :=
      fun hw => hfw ⟨i, hi, x, hx i hi, hw⟩
    unfold WrongOutputs at h1
    rw [not_not] at h1
    rw [h1, evalRun_hashOf_of_cells prims circuits _ _ z.2.1 h haz _ (by rw [← hS]; exact hcells)]
  change some o.1 = evalRun prims circuits (gameParam D (aliveKeys s)) (gameSeeds D
      (aliveKeys s)) h
    (signJobs b x.1.2.2.2) at hright
  rw [hS, hP] at hright
  have hheld : held = ⟨(ThresholdLeanXmssSecurity.D prims h (Ready.refTop prims D fun j => (s.operators j).keys)).2,
      (ThresholdLeanXmssSecurity.D prims h (Ready.refTop prims D fun j => (s.operators j).keys)).1.root⟩ :=
    GhostMonitor.refW_forall prims D (refW_refTop prims D _) world h hg (haz.mono hwz)
      (fun r => held = ⟨r.2, r.1.root⟩)
      (fun r hr => ready.2.1 i hi held ht r (by rwa [Ready.freeRun_refTop]))
  rw [D_monitorReference_bottom prims h D _ held b hheld,
    ← ceremonyAt_eq_referenceTree prims circuits hc (hH h hg)]
  rw [evalRun_eq, Option.some.injEq] at hfirstRight
  rw [← hparam] at hright hfirstRight ⊢
  rw [headSearchHash_eq, D_bind, D_bind, D_bind, D_pure] at hfirst
  rw [ceremonyAt_bottom_values prims circuits _ _ h held b x.1.1 _ _ _ hfirstRight rfl rfl rfl]
  rcases hf : ThresholdLeanXmssSecurity.D prims h (Internal.findCodeword (roTsig prims).lanes k.publicParam .top (topKey b)
      _ _ 0 MAX_RANDOMIZER_TRIALS) with _ | ⟨randomizer, cw⟩
  · rw [hf] at hfirst
    cases hfirst
  rw [hf] at hfirst
  simp only [Option.map_some, Option.some.injEq] at hfirst
  obtain ⟨x1, x2⟩ := x
  obtain ⟨outs, root, rnd, code⟩ := x1
  simp only [Prod.mk.injEq] at hfirst
  obtain ⟨rfl, rfl, rfl⟩ := hfirst
  dsimp only at hright
  simp only [bottomResult, secondEnd, D_bind, D_pure, signatureOf]
  rw [show (some (randomizer, cw) : Id (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))) =
    (pure (some (randomizer, cw)) : Id (Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))) from rfl,
    pure_bind]
  dsimp only
  rw [← hright]
  rfl

/-- `RestCover` from the PRF cells of a ceremony. -/
theorem restCover_of_cells (cells : CeremonyCells prims K circuits settings) :
    RestCover prims K circuits settings (CircuitsAgree circuits) := by
  intro hsize compute budget D net b s world n m ready _ z hz x hx hfw
  have hz' : ((z.1, MpcCells.cleanWorld prims z.2) : (net.State × (C.Party → Option HeadResult)) ×
      StreamState hs C) ∈
      support ((bottomCut prims K circuits settings D net b s n).run
          (MpcCells.cleanWorld prims world)) := by
    unfold bottomCut
    rw [MpcCells.streamWorld_run_clean, support_map]
    exact ⟨z, hz, rfl⟩
  have hfw' : ¬ FirstWrong prims circuits D b s (z.1, MpcCells.cleanWorld prims z.2) := by
    simpa only [FirstWrong, WrongOutputs, MpcCells.cleanWorld, ThresholdLeanXmssSecurity.DkgCorrectnessProof.CeremonyRecords.hashOf_cleanCache] using hfw
  have hL : Pr{let y ← (bottomRest prims K circuits settings D net b s z.1.1 z.1.2 m).run z.2}[
      y.1.2 = true ∧ ¬ GlobalEvent prims y.2] =
      Pr{let y ← (bottomRest prims K circuits settings D net b s z.1.1 z.1.2 m).run
          (MpcCells.cleanWorld prims z.2)}[
        y.1.2 = true ∧ ¬ GlobalEvent prims y.2] := by
    unfold bottomRest
    rw [MpcCells.streamWorld_run_clean, prEvent_map]
    refine prEvent_congr _ _ _ fun r => ?_
    simp only [Prod.map_fst, Prod.map_snd, id_eq, MpcCells.globalEvent_cleanWorld]
  rw [hL, ← ceremonyPhase_clean]
  exact restCover_core prims K circuits settings cells hsize compute budget D net b s
      (MpcCells.cleanWorld prims world)
    (MpcCells.noMpc_cleanCache prims _) n m (MpcCells.runReady_cleanWorld prims budget D ready) _ hz'
      x hx hfw'

end RestLeaf

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- `TopCover` from the lock step of one ceremony. -/
theorem topCover_of_started (started : CeremonyStarted prims K circuits settings) :
    TopCover prims K circuits settings (CircuitsAgree circuits) :=
  topCover_of_cells prims K circuits settings (ceremonyCells_of_started prims K circuits settings
      started)

/-- `RestCover` from the lock step of one ceremony. -/
theorem restCover_of_started (started : CeremonyStarted prims K circuits settings) :
    RestCover prims K circuits settings (CircuitsAgree circuits) :=
  restCover_of_cells prims K circuits settings (ceremonyCells_of_started prims K circuits settings
      started)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
