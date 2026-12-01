module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.General
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.End

/-!
# The shared rest as a program with reads of the blind view

`PeekRep impl view x y`: the computation `y` with reads, run on `withPeek impl view` from the
blind view, gives the result of `x` under `impl`. The flag of `sharedRunWith` is the same on the
blind view (`globalEvent_blind`). `sharedRestOf_eq_program` is the representation of the rest.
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
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C)

attribute [local instance] inhabitedField

/-! ## The flag on the blind view -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem splitRegionCache_eraseSeedGen (P : SetupQuery C → Prop)
    (hP : ∀ q, P q → isSeedGenQuery q = false) (cache : hs.QueryCache) :
    splitRegionCache prims P (eraseSeedGen prims cache) = splitRegionCache prims P cache := by
  refine QueryCache.ext fun t => ?_
  by_cases h : SplitCell prims P t
  · have hn : ¬ IsSeedGenCell prims t := by
      rintro ⟨q', hq', e⟩
      obtain ⟨q, hq, rfl⟩ := h
      rw [prims.setupCell_injective e] at hq'
      simp [hP q hq] at hq'
    simp [splitRegionCache, eraseSeedGen, h, hn]
  · simp [splitRegionCache, h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The global events read no cell of the class of the seed generation. -/
theorem globalEvent_blind (w : StreamState hs C) :
    GlobalEvent prims (blind prims w) ↔ GlobalEvent prims w := by
  unfold GlobalEvent DomainCollision
  simp only [blind]
  rw [splitRegionCache_eraseSeedGen prims _ (fun q h => by
      cases q <;> simp_all [EchoDomain, isSeedGenQuery]; cases ‹Phase› <;> simp_all),
    splitRegionCache_eraseSeedGen prims _ (fun q h => by
      cases q <;> simp_all [DeriveDomain, isSeedGenQuery]; cases ‹Phase› <;> simp_all),
    splitRegionCache_eraseSeedGen prims _ (fun q h => by
      cases q <;> simp_all [CopyDomain, isSeedGenQuery]),
    splitRegionCache_eraseSeedGen prims _ (fun q h => by
      cases q <;> simp_all [SplitHashDomain, isSeedGenQuery])]

/-! ## The representation by a program with reads -/

section Rules

variable {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)

/-- The monad of a computation of the world with reads. -/
abbrev PeekM (hs : OracleSpec ι) (C : Committee) :=
  StateT (StreamState hs C) (OracleComp (PeekSpec hs C))

/-- The computation `y` with reads, run on `withPeek impl view` from the blind view of the state,
gives the result and the state of `x` under `impl`, and ends on the blind view of the end
state. -/
def PeekRep {β : Type} (x : StateT W M β) (y : PeekM hs C β) : Prop :=
  ∀ w, (simulateQ (withPeek prims impl view) (y.run (blind prims (view w)))).run w =
    (fun z => ((z.1, blind prims (view z.2)), z.2)) <$> x.run w

variable {prims impl view}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRep_pure {β : Type} (b : β) : PeekRep prims impl view (pure b) (pure b) := by
  intro w
  simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PeekRep.bind {α β : Type} {x : StateT W M α} {y : PeekM hs C α} {f : α → StateT W M β}
    {g : α → PeekM hs C β} (hxy : PeekRep prims impl view x y)
    (hfg : ∀ a, PeekRep prims impl view (f a) (g a)) :
    PeekRep prims impl view (x >>= f) (y >>= g) := by
  intro w
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hxy w, bind_map_left, StateT.run_bind,
    map_bind]
  exact bind_congr fun z => hfg z.1 z.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRep_query (t : (WorldSpec (RoSpec hs C)).Domain) :
    PeekRep prims impl view (impl t) (peekHandler t) := by
  intro w
  simp [peekHandler, withPeek, map_eq_bind_pure_comp]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world. -/
theorem peekRep_simulateQ {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    PeekRep prims impl view (simulateQ impl oa) (simulateQ peekHandler oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using peekRep_pure b
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (peekRep_query t).bind ih

variable (prims impl view) in
/-- `PeekRep` from each state of the game. -/
def PeekRepS {σ β : Type} (x : SharedM C M W σ β)
    (y : SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β) : Prop :=
  ∀ s, PeekRep prims impl view (x.run s) (y.run s)

variable (prims impl view) in
/-- `PeekRepS` from each state of the signing game. -/
def PeekRepT {σ β : Type} (x : StateT (TsigState C) (SharedM C M W σ) β)
    (y : StateT (TsigState C) (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ) β) :
    Prop :=
  ∀ st, PeekRepS prims impl view (x.run st) (y.run st)

variable {σ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PeekRepS.bind {α β : Type} {x : SharedM C M W σ α}
    {y : SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ α}
    {f : α → SharedM C M W σ β}
    {g : α → SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β}
    (hxy : PeekRepS prims impl view x y) (hfg : ∀ a, PeekRepS prims impl view (f a) (g a)) :
    PeekRepS prims impl view (x >>= f) (y >>= g) := fun s => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (hxy s).bind fun p => hfg p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_pure {β : Type} (b : β) :
    PeekRepS prims impl view (pure b : SharedM C M W σ β) (pure b) := fun _ => peekRep_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_get_bind {β : Type} {f : RealState C σ → SharedM C M W σ β}
    {g : RealState C σ → SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β}
    (h : ∀ s, PeekRepS prims impl view (f s) (g s)) :
    PeekRepS prims impl view (get >>= f) (get >>= g) := fun s => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact h s s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_set (t : RealState C σ) :
    PeekRepS prims impl view (set t : SharedM C M W σ PUnit) (set t) := fun _ => by
  simp only [StateT.run_set]
  exact peekRep_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_modify (f : RealState C σ → RealState C σ) :
    PeekRepS prims impl view (modify f : SharedM C M W σ PUnit) (modify f) := fun _ => by
  simp only [StateT.run_modify]
  exact peekRep_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_lift {β : Type} {x : StateT W M β} {y : PeekM hs C β}
    (h : PeekRep prims impl view x y) :
    PeekRepS prims impl view (StateT.lift x : SharedM C M W σ β) (StateT.lift y) := fun s => by
  simp only [StateT.run_lift]
  exact h.bind fun _ => peekRep_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the world in the game. -/
theorem peekRepS_inWorld {β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β) :
    PeekRepS prims impl view (inWorld impl oa : SharedM C M W σ β) (inWorld peekHandler oa) :=
  peekRepS_lift (peekRep_simulateQ oa)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A read of the view. The computation reads the full view and the program the blind view. -/
theorem peekRepS_read_bind {β : Type} {f : StreamState hs C → SharedM C M W σ β}
    {g : StreamState hs C → SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β}
    (h : ∀ u, PeekRepS prims impl view (f u) (g (blind prims u))) :
    PeekRepS prims impl view (StateT.lift (view <$> get) >>= f)
      (StateT.lift (id <$> get) >>= g) := fun s w => by
  have e := h (view w) s w
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_get, map_pure, pure_bind,
    id, StateT.run_pure] at e ⊢
  exact e

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PeekRepT.bind {α β : Type} {x : StateT (TsigState C) (SharedM C M W σ) α}
    {y : StateT (TsigState C) (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ) α}
    {f : α → StateT (TsigState C) (SharedM C M W σ) β}
    {g : α → StateT (TsigState C) (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ) β}
    (hxy : PeekRepT prims impl view x y) (hfg : ∀ a, PeekRepT prims impl view (f a) (g a)) :
    PeekRepT prims impl view (x >>= f) (y >>= g) := fun st => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (hxy st).bind fun p => hfg p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepT_pure {β : Type} (b : β) :
    PeekRepT prims impl view (pure b : StateT (TsigState C) (SharedM C M W σ) β) (pure b) :=
  fun _ => peekRepS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepT_lift {β : Type} {x : SharedM C M W σ β}
    {y : SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ β}
    (h : PeekRepS prims impl view x y) :
    PeekRepT prims impl view (StateT.lift x : StateT (TsigState C) (SharedM C M W σ) β)
      (StateT.lift y) := fun _ =>
  h.bind fun _ => peekRepS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepT_simulateQ {κ : Type} {spec : OracleSpec κ} {β : Type}
    (i₁ : QueryImpl spec (StateT (TsigState C) (SharedM C M W σ)))
    (i₂ : QueryImpl spec
      (StateT (TsigState C) (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ)))
    (h : ∀ t, PeekRepT prims impl view (i₁ t) (i₂ t)) (oa : OracleComp spec β) :
    PeekRepT prims impl view (simulateQ i₁ oa) (simulateQ i₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa using peekRepT_pure b
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepT_get_bind {β : Type}
    {f : RealState C σ → StateT (TsigState C) (SharedM C M W σ) β}
    {g : RealState C σ →
      StateT (TsigState C) (SharedM C (OracleComp (PeekSpec hs C)) (StreamState hs C) σ) β}
    (h : ∀ s, PeekRepT prims impl view (f s) (g s)) :
    PeekRepT prims impl view (StateT.lift get >>= f) (StateT.lift get >>= g) := fun st => by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact peekRepS_get_bind fun s => h s st

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_mapGet {β : Type} (f : RealState C σ → β) :
    PeekRepS prims impl view (f <$> (get : SharedM C M W σ _)) (f <$> get) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact peekRepS_get_bind fun _ => peekRepS_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A step of the signing oracles on the free copy. -/
theorem peekRepT_signLift {β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β) :
    PeekRepT prims impl view (sharedSignLift (σ := σ) impl x) (sharedSignLift peekHandler x) :=
  fun st => peekRepS_inWorld (free (x.run st))

end Rules

/-! ## The walk of the shared rest -/

section Walk

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
variable {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
  (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem blind_snd (w : StreamState hs C) : (blind prims w).2 = w.2 := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One recorded run. -/
theorem peekRepS_sharedRunWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (program : C.Party → RecM (RoSpec hs C) C E TreeOutput) (tree : Tree) :
    PeekRepS prims impl view (sharedRunWith prims K circuits settings impl view D net program tree)
      (sharedRunWith prims K circuits settings peekHandler id D net program tree) := by
  unfold sharedRunWith
  refine peekRepS_get_bind fun s => ?_
  refine peekRepS_read_bind fun before => ?_
  refine (peekRepS_inWorld _).bind fun r => ?_
  refine peekRepS_read_bind fun after => ?_
  simp only [blind_snd, globalEvent_blind]
  exact (peekRepS_inWorld _).bind fun _ => peekRepS_set _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One run in the real mode. -/
theorem peekRepS_sharedRun_real (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    PeekRepS prims impl view
      (sharedRun prims K circuits settings impl view Mode.real D net publicParam seeds dealt emu
        tree)
      (sharedRun prims K circuits settings peekHandler id Mode.real D net publicParam seeds dealt
        emu tree) := by
  unfold sharedRun
  refine peekRepS_get_bind fun s => ?_
  have hnot : ¬ s.runs tree < Mode.real.emulated tree := by simp [Mode.real]
  rw [ite_eq_right hnot, ite_eq_right hnot]
  exact peekRepS_sharedRunWith prims K circuits settings impl view D net _ tree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepS_sharedRuns_real (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, PeekRepS prims impl view
      (sharedRuns prims K circuits settings runLimit impl view Mode.real D net publicParam seeds
        dealt emu tree count)
      (sharedRuns prims K circuits settings runLimit peekHandler id Mode.real D net publicParam
        seeds dealt emu tree count)
  | 0 => peekRepS_pure ()
  | count + 1 => by
    have run := peekRepS_sharedRun_real prims K circuits settings impl view D net publicParam seeds
      dealt emu tree
    have rest := peekRepS_sharedRuns_real D net publicParam seeds dealt emu tree count
    unfold sharedRuns
    refine peekRepS_get_bind fun s => ?_
    by_cases h : mayRun runLimit D s tree
    · rw [ite_eq_left h, ite_eq_left h]
      exact run.bind fun _ => rest
    · rw [ite_eq_right h, ite_eq_right h]
      exact peekRepS_pure ()

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRepT_dealerOracles (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (d : Dealt C (OracleComp (LocalSpec hs C)))
    (q : Tsig.Request C) :
    PeekRepT prims impl view
      (sharedDealerOracles prims K circuits settings runLimit impl view Mode.real D A.net
        publicParam seeds dealt emu d q)
      (sharedDealerOracles prims K circuits settings runLimit peekHandler id Mode.real D A.net
        publicParam seeds dealt emu d q) := by
  unfold sharedDealerOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact peekRepT_pure _
  · dsimp only
    refine (peekRepT_signLift _).bind fun answer => ?_
    refine (peekRepT_lift (peekRepS_sharedRuns_real prims K circuits settings runLimit impl view D
      A.net publicParam seeds dealt emu _ 1)).bind fun _ => peekRepT_get_bind fun s => ?_
    split <;> exact peekRepT_pure _
  all_goals
    dsimp only
    refine (peekRepT_lift (peekRepS_modify _)).bind fun _ => peekRepT_get_bind fun s => ?_
    cases (s.operators i).keys <;> cases (s.operators i).top <;>
      cases (s.operators i).bottom (Tsig.treeOf e) <;>
      first | exact peekRepT_signLift _ | exact peekRepT_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing phase with the answers of the dealer, in the real mode. -/
theorem peekRepS_dealerSigning (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) :
    PeekRepS prims impl view
      (sharedSigning prims K circuits settings runLimit impl view false Mode.real D A publicParam
        seeds dealt emu)
      (sharedSigning prims K circuits settings runLimit peekHandler id false Mode.real D A
        publicParam seeds dealt emu) := by
  unfold sharedSigning
  refine peekRepS_get_bind fun s => ?_
  cases topHolder D s with
  | none => exact peekRepS_pure _
  | some out =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sharedDealer sharedLift
    simp only [bind_assoc, pure_bind]
    refine (peekRepS_inWorld _).bind fun top => ?_
    refine (peekRepT_simulateQ _ _ (fun t => ?_) _ _).bind fun p => ?_
    · rcases t with t | q | q
      · exact peekRepT_lift (peekRepS_inWorld _)
      · exact peekRepT_dealerOracles prims K circuits settings runLimit impl view D A publicParam
          seeds dealt emu _ q
      · rcases q with _ | state
        · exact peekRepT_lift (peekRepS_mapGet _)
        · exact peekRepT_lift (peekRepS_modify _)
    · exact peekRepS_inWorld _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem peekRep_sharedRestOf (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (state : A.net.State) (keys : C.Party → Option (Tsig.Keys C)) :
    PeekRep prims impl view
      (sharedRestOf prims K circuits settings runLimit impl view false D A state keys)
      (sharedRestOf prims K circuits settings runLimit peekHandler id false D A state keys) := by
  unfold sharedRestOf sharedRest
  have h := peekRepS_get_bind (prims := prims) (impl := impl) (view := view) fun s =>
    (peekRepS_inWorld (voteRound worldRoles D A.net s.adversary fun i =>
      ((s.operators i).keys).map fun (k : Tsig.Keys C) => prims.hash.voteSeed k.publicParam)).bind
      fun (v : A.net.State × Bool) => (peekRepS_set (votedStart D s v.1 v.2)).bind fun _ =>
    (peekRepS_sharedRuns_real prims K circuits settings runLimit impl view D A.net
      (gameParam D keys) (gameSeeds D keys) (fun i => (keys i).getD noKeys) (committed v.2 fun _ => none) .top
        runLimit).bind fun _ =>
        peekRepS_dealerSigning prims K circuits settings runLimit impl view D A (gameParam D keys)
          (gameSeeds D keys) (fun i => (keys i).getD noKeys) (committed v.2 fun _ => none)
  exact (h (startState D state keys)).bind fun p => by
    rcases p with ⟨win, s⟩
    exact peekRep_pure _

end Walk

/-! ## The representation -/

/-- The shared rest as a program with reads. -/
def sharedProgram (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) : OracleComp (PeekSpec hs C) (Bool × Bool) :=
  programOf (sharedRestOf prims K circuits settings runLimit peekHandler id false D A state keys)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation that a program with reads represents is the program on `withPeek`. -/
theorem run'_eq_programOf {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
    {impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)} {view : W → StreamState hs C}
    {β : Type} {x : StateT W M β} {y : PeekM hs C β} (h : PeekRep prims impl view x y) (w : W) :
    x.run' w = (simulateQ (withPeek prims impl view) (programOf y)).run' w := by
  have e := congrArg (fun m => (fun z => z.1.1) <$> m) (h w)
  simp only [Functor.map_map] at e
  simp only [programOf, StateT.run'_eq, simulateQ_bind, StateT.run_bind, StateT.run_map,
    simulateQ_map]
  rw [← e]
  simp [withPeek]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The representation of the shared rest. For each handler `impl` of the world over a lawful
monad and each view `view` of its state, the shared rest on `impl` is its program with reads on
`withPeek impl view`. -/
theorem sharedRestOf_eq_program (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) {M : Type → Type} [Monad M] [LawfulMonad M] {W : Type}
    (impl : QueryImpl (WorldSpec (RoSpec hs C)) (StateT W M)) (view : W → StreamState hs C)
    (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (w : W) :
    (sharedRestOf prims K circuits settings runLimit impl view false D A state keys).run' w =
      (simulateQ (withPeek prims impl view)
        (sharedProgram prims K circuits settings runLimit D A state keys)).run' w :=
  run'_eq_programOf prims
    (peekRep_sharedRestOf prims K circuits settings runLimit impl view D A state keys) w

/-- The cells of the log of a call of the world with reads. A read has no cell. -/
def peekCells : (PeekSpec hs C).Domain → List ι
  | .inl t => countedCells t
  | .inr _ => []

/-- `loggedWorld` with reads of the view `Prod.fst` is `streamWorld` with reads and the log. -/
theorem withPeek_loggedWorld (D : C.Coalition) :
    withPeek prims (loggedWorld prims D) Prod.fst =
      withLog (withPeek prims (streamWorld prims D) id) peekCells := by
  funext t
  rcases t with t | u
  · rfl
  · refine StateT.ext fun st => ?_
    simp [withPeek, withLog, peekCells]

/-- The shared rest in `loggedWorld` is its program with reads in `streamWorld`. -/
theorem sharedRestOf_logged (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (w : StreamState hs C) (log : List ι) :
    (sharedRestOf prims K circuits settings runLimit (loggedWorld prims D) Prod.fst false D A state
        keys).run' (w, log) =
      (simulateQ (withPeek prims (streamWorld prims D) id)
        (sharedProgram prims K circuits settings runLimit D A state keys)).run' w := by
  rw [sharedRestOf_eq_program, withPeek_loggedWorld, StateT.run'_eq, StateT.run'_eq,
    ← withLog_run _ peekCells _ w log, Functor.map_map]

end ThresholdLeanXmssSecurity.DkgSecurityProof
