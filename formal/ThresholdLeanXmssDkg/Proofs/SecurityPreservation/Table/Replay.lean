module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Pieces
public import ThresholdLeanXmssDkg.Proofs.Correctness.Walk

/-!
# The replay stage

`replayStage` proves `ReplayStage`. After the first run of the top tree of the dealer each later
`worldDealer` gives the same dealer and changes no state (`worldDealer_replay`), because the world
only grows. `RunEqW c0` relates two computations with the same law from each world above `c0`, and
`RunEqR`, `RunEq2` are the same on the real state and on the state of the signing game.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-! ## The relation -/

/-- Two computations of the world with the same law from each world above `c0`. -/
def RunEqW (c0 : StreamState hs C) {α : Type} (x y : OracleComp (WorldSpec (RoSpec hs C)) α) :
    Prop :=
  ∀ w : StreamState hs C, c0 ≤ w →
    (simulateQ (streamWorld prims D) x).run w =ᵈ (simulateQ (streamWorld prims D) y).run w

/-- `RunEqW` from each real state. -/
def RunEqR (c0 : StreamState hs C) {σ α : Type} (x y : WorldRealM hs C σ α) : Prop :=
  ∀ rs, RunEqW prims D c0 (x.run rs) (y.run rs)

/-- `RunEqR` from each state of the signing game. -/
def RunEq2 (c0 : StreamState hs C) {σ α : Type} (x y : StateT (TsigState C) (WorldRealM hs C σ) α) :
    Prop :=
  ∀ st, RunEqR prims D c0 (x.run st) (y.run st)

variable {prims D} {c0 : StreamState hs C}

theorem RunEqW.refl {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α) :
    RunEqW prims D c0 x x := fun _ _ => .rfl

theorem RunEqW.bind {α β : Type} {x y : OracleComp (WorldSpec (RoSpec hs C)) α}
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : RunEqW prims D c0 x y) (hfg : ∀ a, RunEqW prims D c0 (f a) (g a)) :
    RunEqW prims D c0 (x >>= f) (y >>= g) := fun w hw => by
  simp only [simulateQ_bind, StateT.run_bind]
  refine ((h w hw).bind_left _).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  exact hfg z.1 z.2 (hw.trans (simulateQ_le prims D y w z hz))

theorem RunEqR.refl {σ α : Type} (x : WorldRealM hs C σ α) : RunEqR prims D c0 x x :=
  fun _ => RunEqW.refl _

theorem RunEqR.bind {σ α β : Type} {x y : WorldRealM hs C σ α} {f g : α → WorldRealM hs C σ β}
    (h : RunEqR prims D c0 x y) (hfg : ∀ a, RunEqR prims D c0 (f a) (g a)) :
    RunEqR prims D c0 (x >>= f) (y >>= g) := fun rs => by
  simp only [StateT.run_bind]
  exact (h rs).bind fun p => hfg p.1 p.2

theorem RunEqR.trans {σ α : Type} {x y z : WorldRealM hs C σ α} (h : RunEqR prims D c0 x y)
    (h' : RunEqR prims D c0 y z) : RunEqR prims D c0 x z :=
  fun rs w hw => (h rs w hw).trans (h' rs w hw)

theorem RunEq2.refl {σ α : Type} (x : StateT (TsigState C) (WorldRealM hs C σ) α) :
    RunEq2 prims D c0 x x :=
  fun _ => RunEqR.refl _

theorem RunEq2.bind {σ α β : Type} {x y : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f g : α → StateT (TsigState C) (WorldRealM hs C σ) β}
    (h : RunEq2 prims D c0 x y) (hfg : ∀ a, RunEq2 prims D c0 (f a) (g a)) :
    RunEq2 prims D c0 (x >>= f) (y >>= g) := fun st => by
  simp only [StateT.run_bind]
  exact (h st).bind fun p => hfg p.1 p.2

theorem RunEq2.lift {σ α : Type} {x y : WorldRealM hs C σ α} (h : RunEqR prims D c0 x y) :
    RunEq2 prims D c0 (StateT.lift x) (StateT.lift y) := fun st => by
  simp only [StateT.run_lift]
  exact h.bind fun a => RunEqR.refl _

theorem RunEq2.simulateQ {σ κ : Type} {spec : OracleSpec κ}
    {implL implR : QueryImpl spec (StateT (TsigState C) (WorldRealM hs C σ))}
    (h : ∀ t, RunEq2 prims D c0 (implL t) (implR t)) {α : Type} (oa : OracleComp spec α) :
    RunEq2 prims D c0 (simulateQ implL oa) (simulateQ implR oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using RunEq2.refl (pure a)
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

/-! ## The code with the dealer given -/

section Code

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ) (m : Mode) (publicParam : PublicParam)
  (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))

variable (prims D c0) in
/-- `worldDealer` gives `dealer` and changes no state from each world above `c0`. -/
def DealerReplays (σ : Type) (dealer : Dealt C (OracleComp (LocalSpec hs C))) : Prop :=
  ∀ (rs : RealState C σ) (w : StreamState hs C), c0 ≤ w →
    (simulateQ (streamWorld prims D)
        ((worldDealer prims (σ := σ) publicParam seeds dealt).run rs)).run w =
      pure ((dealer, rs), w)

variable {publicParam seeds dealt}

omit [Field E] [Algebra Bit E] in
theorem runEqR_worldDealer {σ α : Type} {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt σ dealer)
    (k : Dealt C (OracleComp (LocalSpec hs C)) → WorldRealM hs C σ α) :
    RunEqR prims D c0 (worldDealer prims publicParam seeds dealt >>= k) (k dealer) :=
  fun rs w hw => by
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hrep rs w hw, pure_bind]

theorem secRun_replay (net : NetAdversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt net.State dealer) (tree : Tree) :
    RunEqR prims D c0 (secRun prims K circuits settings m D net publicParam seeds dealt emu tree)
      (secRunD prims K circuits settings D m net dealer emu tree) := by
  unfold secRun secRunD
  refine RunEqR.bind (RunEqR.refl get) fun st => ?_
  split
  · exact runEqR_worldDealer hrep _
  · exact RunEqR.refl _

theorem secRuns_replay (net : NetAdversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt net.State dealer) (tree : Tree) :
    ∀ count, RunEqR prims D c0
      (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree count)
      (secRunsD prims K circuits settings runLimit D m net dealer emu tree count)
  | 0 => RunEqR.refl _
  | count + 1 => by
    simp only [secRuns, secRunsD]
    refine RunEqR.bind (RunEqR.refl get) fun st => ?_
    split
    · exact (secRun_replay K circuits settings m emu net hrep tree).bind fun _ =>
        secRuns_replay net hrep tree count
    · exact RunEqR.refl _

theorem secTreeRequest_replay (net : NetAdversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt net.State dealer)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    RunEq2 prims D c0
      (secTreeRequest prims K circuits settings runLimit m D net publicParam seeds dealt emu dealer b)
      (secTreeRequestD prims K circuits settings runLimit D m net emu dealer b) := by
  unfold secTreeRequest secTreeRequestD
  refine RunEq2.bind (RunEq2.refl _) fun answer => ?_
  split
  · exact (RunEq2.lift (secRuns_replay K circuits settings runLimit m emu net hrep _ 1)).bind
      fun _ => RunEq2.refl _
  · exact RunEq2.refl _

theorem secOracles_replay (net : NetAdversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt net.State dealer)
    (q : (Tsig.OperatorSpec C).Domain) :
    RunEq2 prims D c0
      (secOracles prims K circuits settings runLimit m D net publicParam seeds dealt emu dealer q)
      (secOraclesD prims K circuits settings runLimit D m net emu dealer q) := by
  cases q with
  | tree b => exact secTreeRequest_replay K circuits settings runLimit m emu net hrep b
  | _ => exact RunEq2.refl _

theorem secSigning_replay (A : Adversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt A.net.State dealer) :
    RunEqR prims D c0
      (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (secSigningD prims K circuits settings runLimit D m A dealer emu) := by
  unfold secSigning secSigningD
  refine RunEqR.bind (RunEqR.refl get) fun st => ?_
  rcases topHolder D st with _ | holder
  · exact RunEqR.refl _
  · refine (runEqR_worldDealer hrep _).trans ?_
    dsimp only
    refine RunEqR.bind (RunEq2.simulateQ (fun t => ?_) _ _) fun _ => RunEqR.refl _
    rcases t with t | q | q
    · simp only [QueryImpl.add_apply_inl]
      exact RunEq2.refl _
    · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      exact secOracles_replay K circuits settings runLimit m emu A.net hrep q
    · simp only [QueryImpl.add_apply_inr]
      exact RunEq2.refl _

theorem secRest_replay (A : Adversary (RoSpec hs C) C E)
    {dealer : Dealt C (OracleComp (LocalSpec hs C))}
    (hrep : DealerReplays prims D c0 publicParam seeds dealt A.net.State dealer) :
    RunEqR prims D c0 (secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu)
      (secRestD prims K circuits settings runLimit D m A dealer emu) := by
  unfold secRest secRestD
  refine RunEqR.bind (RunEqR.refl get) fun st => RunEqR.bind (RunEqR.refl _) fun v => ?_
  obtain ⟨state, ok⟩ := v
  exact RunEqR.bind (RunEqR.refl _) fun _ =>
    (secRuns_replay K circuits settings runLimit m (committed ok emu) A.net hrep .top
      runLimit).bind fun _ =>
      secSigning_replay K circuits settings runLimit m (committed ok emu) A hrep

end Code

/-! ## The stage -/

variable (prims D) in
theorem dealerReplays_of_support {σ : Type}
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C))
    (w : StreamState hs C) (z : Tsig.TopTree × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D) (dealerTop prims r.1 r.2.1)).run w)) :
    DealerReplays prims D z.2 r.1 r.2.1 r.2.2 σ (dealerOf prims r z.1) :=
  fun rs w' hw' => worldDealer_replay prims D r.1 r.2.1 r.2.2 w z hz w' hw' rs

theorem worldRun_bind_run {α β : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α}
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : ∀ w z, z ∈ support ((simulateQ (streamWorld prims D) x).run w) →
      (simulateQ (streamWorld prims D) (f z.1)).run z.2 =ᵈ
        (simulateQ (streamWorld prims D) (g z.1)).run z.2) :
    WorldRun (streamWorld prims D) (x >>= f) (x >>= g) := fun w => by
  simp only [simulateQ_bind, StateT.run_bind]
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => h w z hz

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

variable (prims) in
theorem replayStage : ReplayStage prims K circuits settings runLimit := fun _ D A => by
  unfold streamAccepts
  suffices h : WorldRun (streamWorld prims D) (dealerFirstGame prims K circuits settings runLimit D A)
      (givenDealerGame prims K circuits settings runLimit D A) by
    rw [(h (∅, ∅)).prEvent_eq]
  refine WorldRun.bind_right _ _ fun r => ?_
  refine worldRun_bind_run fun w z hz => ?_
  have hrep := dealerReplays_of_support prims D (σ := A.net.State) r w z hz
  refine RunEqW.bind (RunEqW.refl _) (fun o => ?_) z.2 le_rfl
  unfold dealtTail
  refine RunEqW.bind (RunEqW.refl _) fun te => ?_
  rw [StateT.run'_eq, StateT.run'_eq, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact (secRest_replay K circuits settings runLimit _ te.2 A hrep _).bind fun _ => RunEqW.refl _

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ) (Th : HashInput → HashOutput)
  (aes : Aes)

/-- The table hop of the typed world from `StructureStage`. -/
theorem tableHop_of_structureStage (h : StructureStage K circuits settings runLimit Th aes) :
    ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
      streamAccepts (Primitives.typed Th aes) D (dealtGame (Primitives.typed Th aes) K circuits
          settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal :=
  tableHop_of_dealerFirstForger K circuits settings runLimit Th aes
    (dealerFirstForger_of_stages K circuits settings runLimit Th aes
      (replayStage (Primitives.typed Th aes) K circuits settings runLimit) h)

end ThresholdLeanXmssSecurity.DkgSecurityProof
