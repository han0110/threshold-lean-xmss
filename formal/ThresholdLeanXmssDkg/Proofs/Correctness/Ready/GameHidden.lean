module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.OneKey
public import ThresholdLeanXmssDkg.Proofs.Correctness.HeadLaw
public import ThresholdLeanXmssDkg.Proofs.Correctness.CutBounds
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.GameSound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Cover.Glue

/-!
# The hidden keys at the end of the game

The program of a top tree, and the head and the tail of a bottom tree, each start with one PRSS
setup. So one run of `tree` adds at most `treeSetups tree` keys under each hidden name, when the
honest operators hold one parameter. `hiddenAtEnd` carries this bound to the end of the game.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open DigestBudgets (ClassBound StateBound)
open Draws (NoBad NoBadS SetupFirst)
open FirstCounts (remaining remaining_update mayRun_lt QuietKeeps FrameKeeps firstTreeRuns_walk
    firstSigning_walk)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] wrongOutput

/-! ## The programs of a tree start with a setup -/

section Programs

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] (D : C.Coalition)
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A local step of a computation that calls only `H` draws nothing. -/
theorem noBad_oracleStep {S : KeyName C → Seed → Prop} {β : Type}
    (oa : OracleComp (RoSpec hs C) β) (hq : AllQueriesSatisfy oa (HCall (hs := hs) (C := C))) :
    NoBad D S (oracleStep oa : PartyM (RoSpec hs C) C E RealSpec β) := by
  unfold NoBad oracleStep
  refine SetupBudgets.PBound.localStep (isQueryBoundP_liftComp_ro _ oa ?_)
  refine (isQueryBoundP_congr_pred fun _ => not_not).1 ((isQueryBoundP_zero_iff _ _).2
    (hq.mono fun t ht => ?_))
  rcases t with t | x
  · exact fun h => h
  · exact ht.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
include prims in
theorem noBad_failure {S : KeyName C → Seed → Prop} {β : Type} :
    NoBad D S (failure : PartyM (RoSpec hs C) C E RealSpec β) :=
  Draws.NoBad.of_class prims (DigestBudgets.ClassBound.failure (prims := prims) (c := .stream))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
include prims in
theorem noBad_pure {S : KeyName C → Seed → Prop} {β : Type} (a : β) :
    NoBad D S (pure a : PartyM (RoSpec hs C) C E RealSpec β) :=
  Draws.NoBad.of_class prims (DigestBudgets.ClassBound.pure (prims := prims) (c := .stream) a)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- One ceremony and then a program with no draw are a PRSS setup and then a program that draws
only under the keys of that setup. -/
theorem ceremonyProgram_bind_split {σ β : Type} (j : C.Party) (hj : j ∉ D.1)
    (c : CeremonyStart C σ) (g : CeremonyResult → PartyM (RoSpec hs C) C E RealSpec β)
    (hg : ∀ o S, NoBad D S (g o)) :
    ceremonyProgram prims K circuits settings j c >>= g = failure ∨
      ∃ R : PrssKeys C → PartyM (RoSpec hs C) C E RealSpec β,
        ceremonyProgram prims K circuits settings j c >>= g = prssSetup prims.hash j >>= R ∧
          ∀ prss, NoBad D (NameKey j prss) (R prss) := by
  rcases Draws.ceremonyProgram_setupFirst (D := D) prims K circuits settings c j hj with
    h | ⟨R, hR, hb⟩
  · left
    beta_reduce at h
    rw [h, failure_bind]
  · right
    beta_reduce at hR
    exact ⟨fun prss => R prss >>= g, by rw [hR, bind_assoc], fun prss =>
      Draws.NoBad.bind (hb prss) fun o => hg o _⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- One ceremony and then programs with no draw start with one setup. -/
theorem setupFirst_ceremony_bind {σ β : Type} (c : CeremonyStart C σ)
    (g : C.Party → CeremonyResult → PartyM (RoSpec hs C) C E RealSpec β)
    (hg : ∀ j o S, NoBad D S (g j o)) :
    SetupFirst D prims fun i => ceremonyProgram prims K circuits settings i c >>= g i := by
  intro j hj
  exact ceremonyProgram_bind_split D prims K circuits settings j hj c (g j) (hg j)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- One ceremony, then a local step of a computation that calls only `H`, then programs with no
draw, start with one setup. -/
theorem setupFirst_ceremony_oracle {σ β γ : Type} (c : CeremonyStart C σ)
    (search : C.Party → List (List Bit) → OracleComp (RoSpec hs C) γ)
    (hq : ∀ i x, AllQueriesSatisfy (search i x) (HCall (hs := hs) (C := C)))
    (k : C.Party → CeremonyResult → γ → PartyM (RoSpec hs C) C E RealSpec β)
    (hk : ∀ i o y S, NoBad D S (k i o y)) :
    SetupFirst D prims fun i => ceremonyProgram prims K circuits settings i c >>= fun o =>
      oracleStep (search i o.1) >>= k i o :=
  setupFirst_ceremony_bind D prims K circuits settings c _ fun i o S =>
    Draws.NoBad.bind (noBad_oracleStep D (search i o.1) (hq i o.1)) fun y => hk i o y S

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem noBad_topTail {S : KeyName C → Seed → Prop} (operator : OperatorState C)
    (o : CeremonyResult) : NoBad D S (topTail prims (E := E) operator o) := by
  rcases hk : operator.keys with _ | keys
  · have e : topTail prims (E := E) operator o = failure := by
      unfold topTail
      rw [hk]
    rw [e]
    exact noBad_failure D prims
  · have e : topTail prims (E := E) operator o =
        oracleStep (topOutputOf (roTsig prims) keys.publicParam (topEnds o.1)) := by
      unfold topTail
      rw [hk]
    rw [e]
    exact noBad_oracleStep D _ (allQueries_topOutputOf prims _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem noBad_secondTail {S : KeyName C → Seed → Prop} (operator : OperatorState C)
    (b : Fin (2 ^ LAYER_HEIGHT))
    (x : List (List Bit) × Digest × Randomizer × Vector (Fin CHAIN_LENGTH) V) (o : CeremonyResult) :
    NoBad D S (secondTail prims (E := E) operator b x o) := by
  rcases hk : operator.keys with _ | keys
  · have e : secondTail prims (E := E) operator b x o = failure := by
      unfold secondTail
      rw [hk]
    rw [e]
    exact noBad_failure D prims
  rcases ht : operator.top with _ | held
  · have e : secondTail prims (E := E) operator b x o = failure := by
      unfold secondTail
      rw [hk, ht]
    rw [e]
    exact noBad_failure D prims
  rw [secondTail_some prims operator b x o keys held hk ht]
  refine Draws.NoBad.bind (noBad_oracleStep D _ (allQueries_secondEnd prims _ _ _ _ _))
    fun out => ?_
  rcases out with _ | out
  · exact noBad_failure D prims
  · exact noBad_pure D prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The program of the top tree starts with one setup. -/
theorem treeProgram_top_setupFirst {σ : Type} (s : RealState C σ) :
    SetupFirst D prims fun i => treeProgram prims.hash K circuits settings i (s.operators i) .top := by
  rw [show (fun i => treeProgram prims.hash K circuits settings i (s.operators i) .top) =
      fun i => ceremonyProgram prims K circuits settings i (topStart s) >>=
        topTail prims (s.operators i) from
    funext fun i => treeProgram_top prims K circuits settings i s]
  exact setupFirst_ceremony_bind D prims K circuits settings (topStart s)
    (fun i => topTail prims (s.operators i)) fun j o _ => noBad_topTail D prims (s.operators j) o

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The head of a bottom tree starts with one setup. -/
theorem bottomHead_setupFirst {σ : Type} (s : RealState C σ) (b : Fin (2 ^ LAYER_HEIGHT)) :
    SetupFirst D prims fun i => CheckTiming.bottomHead prims K circuits settings i (s.operators i) b
      := by
  rw [show (fun i => CheckTiming.bottomHead prims K circuits settings i (s.operators i) b) =
      fun i => ceremonyProgram prims K circuits settings i (firstStart b s) >>= fun o =>
        oracleStep (headSearchHash prims (headParameter s i) b o.1) >>= fun g =>
          g.elim failure fun y => pure ((o.1, y), o.2) from
    funext fun i => by rw [bottomHead_eq prims K circuits settings b s i]; rfl]
  exact setupFirst_ceremony_oracle D prims K circuits settings (firstStart b s)
    (fun i x => headSearchHash prims (headParameter s i) b x)
    (fun i x => (allQueries_headSearchHash prims (headParameter s i) b x).mono fun t ht => by
      rcases t with t | t; exacts [trivial, ht.elim])
    (fun _ o g => g.elim failure fun y => pure ((o.1, y), o.2)) fun _ o g S => by
      rcases g with _ | y
      · exact noBad_failure D prims
      · exact noBad_pure D prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The tail of a bottom tree after the head results `heads` starts with one setup. -/
theorem bottomTail_setupFirst {σ : Type} (s : RealState C σ) (b : Fin (2 ^ LAYER_HEIGHT))
    (heads : C.Party → Option HeadResult) :
    SetupFirst D prims fun i => (heads i).elim failure (CheckTiming.bottomTail prims K circuits
        settings i (s.operators i) b) := by
  intro j hj
  beta_reduce
  rcases heads j with _ | x
  · exact Or.inl rfl
  · rw [Option.elim_some, bottomTail_split prims K circuits settings j s b s.adversary x]
    exact ceremonyProgram_bind_split D prims K circuits settings j hj _ _ fun o _ =>
      noBad_secondTail D prims (s.operators j) b x.1 o

end Programs

/-! ## The hidden keys of one run of a tree -/

section TreeRun

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

/-- The honest operators with keys hold one parameter. -/
def ParamAgree (D : C.Coalition) (operators : C.Party → OperatorState C) : Prop :=
  ∃ parameter : PublicParam, ∀ i, i ∉ D.1 → ∀ keys, (operators i).keys = some keys →
      keys.publicParam = parameter

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A world whose new hidden cells are under the cached answer of one input for each name has one
more key under each name. -/
theorem hiddenKeyBound_of_cellsIn {w w' : StreamState hs C} {m : ℕ}
    (input : KeyName C → SetupQuery C) (hb : HiddenKeyBound w.2 m)
    (hc : Draws.CellsIn (fun N k => (∃ ρ idx position, w.2 ((N, k), ρ, idx, position) ≠ none) ∨
      seedAt prims w'.1 (input N) = some k) w') :
    HiddenKeyBound w'.2 (m + 1) := by
  intro N
  obtain ⟨K0, hK0, hcells⟩ := hb N
  refine ⟨K0 ∪ (seedAt prims w'.1 (input N)).toFinset, ?_, fun key ρ idx position hcell => ?_⟩
  · calc (K0 ∪ (seedAt prims w'.1 (input N)).toFinset).card ≤
          K0.card + (seedAt prims w'.1 (input N)).toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ m + 1 := by
          gcongr
          cases seedAt prims w'.1 (input N) <;> simp
  · rcases hc N key ρ idx position hcell with ⟨ρ', idx', position', hold⟩ | hnew
    · exact Finset.mem_union_left _ (hcells key ρ' idx' position' hold)
    · exact Finset.mem_union_right _ (Option.mem_toFinset.2 hnew)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A phase whose honest programs start with a setup adds at most one key under each hidden name. -/
theorem phase_hiddenKeyBound (D : C.Coalition) {β : Type} (net : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : net.State) (program : C.Party → PartyM (RoSpec hs C) C E RealSpec β)
    (h : SetupFirst D prims program) (w : StreamState hs C) (m : ℕ) (hb : HiddenKeyBound w.2 m) :
    ∀ r ∈ support ((simulateQ (streamWorld prims D)
        (executePhase worldRoles D net fuel st program)).run w),
            HiddenKeyBound r.2.2 (m + 1) := by
  intro r hr
  obtain ⟨input, hc⟩ := Draws.executePhase_oneKey (D := D) prims net fuel st program h w r hr
  exact hiddenKeyBound_of_cellsIn prims input hb hc

/-- A computation with no call of `PRG` on the free copy keeps the hidden cache. -/
theorem simulateQ_hidden_eq (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec
    (RoSpec hs C)) α)
    (h : IsQueryBoundP oa (HonestIn prims .stream) 0) :
    ∀ w, ∀ y ∈ support ((simulateQ (streamWorld prims D) oa).run w), y.2.2 = w.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro w y hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  | query_bind t k ih =>
    intro w y hy
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map,
      StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    have ht : ¬ HonestIn prims (C := C) .stream t := by
      rcases h.1 with h1 | h1
      · exact h1
      · omega
    have hk := h.2 z.1
    simp only [ht, ↓reduceIte] at hk
    have hz' : z.2.2 = w.2 := by
      rcases t with ((u | p) | (u | q | x))
      · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
        rfl
      · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
        rfl
      · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
        rfl
      · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
        rfl
      · exact absurd rfl ht
    rw [ih z.1 hk z.2 y hy, hz']

/-- The phase of one run of `tree` adds at most `treeSetups tree` keys under each hidden name, when
the honest operators hold one parameter.
A bottom tree is split one time at the round count of its head. -/
theorem treePhase_hiddenKeyBound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (w : StreamState hs C) (m : ℕ)
    (hpar : ParamAgree D s.operators) (hb : HiddenKeyBound w.2 m) :
    ∀ r ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net
      (treeFuel circuits settings) s.adversary fun i => treeProgram prims.hash K circuits settings i
          (s.operators i) tree)).run w),
      HiddenKeyBound r.2.2 (m + treeSetups tree) := by
  intro r hr
  cases tree with
  | top =>
    exact phase_hiddenKeyBound prims D net _ _ _
      (treeProgram_top_setupFirst D prims K circuits settings s) w m hb r hr
  | bottom b =>
    obtain ⟨parameter, hparam⟩ := hpar
    have hn := headFuel circuits settings parameter b
    have hprog : (fun i => treeProgram prims.hash K circuits settings i (s.operators i) (.bottom b)) =
        fun i => CheckTiming.bottomHead prims K circuits settings i (s.operators i) b >>=
          CheckTiming.bottomTail prims K circuits settings i (s.operators i) b :=
      funext fun i => CheckTiming.treeProgram_bottom prims K circuits settings i (s.operators i) b
    have hfuel : treeFuel circuits settings = CheckTiming.firstRounds circuits settings parameter
        (.bottom b) +
        (treeFuel circuits settings - CheckTiming.firstRounds circuits settings parameter
            (.bottom b)) := by omega
    have hsplit := executePhase_split_net prims D net
      (CheckTiming.firstRounds circuits settings parameter (.bottom b))
      (treeFuel circuits settings - CheckTiming.firstRounds circuits settings parameter (.bottom b))
      s.adversary
      (fun i => CheckTiming.bottomHead prims K circuits settings i (s.operators i) b)
      (fun i => CheckTiming.bottomTail prims K circuits settings i (s.operators i) b)
      (fun i hi => CheckTiming.timed_bottomHead prims K circuits settings parameter i (s.operators i)
        b (hparam i hi)) w
    beta_reduce at hsplit
    rw [hprog, hfuel, OracleComp.support_eq_of_evalDistEq hsplit] at hr
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    have h1 := phase_hiddenKeyBound prims D net _ _ _
      (bottomHead_setupFirst D prims K circuits settings s b) w m hb r1 hr1
    have h2 := phase_hiddenKeyBound prims D net _ _ _
      (bottomTail_setupFirst D prims K circuits settings s b r1.1.2) r1.2 (m + 1) h1 r hr
    simpa [treeSetups, Nat.add_assoc] using h2

/-- One run of `tree` adds at most `treeSetups tree` keys under each hidden name, when the honest
operators hold one parameter.
The monitor writes no hidden cell. -/
theorem streamTreeRun_hiddenKeyBound (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) (s : RealState C net.State) (w : StreamState hs C) (m : ℕ)
    (hpar : ParamAgree D s.operators) (hb : HiddenKeyBound w.2 m) :
    ∀ z ∈ support ((streamTreeRun prims K circuits settings D net tree s).run w),
      HiddenKeyBound z.2.2 (m + treeSetups tree) := by
  intro z hz
  unfold streamTreeRun at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨r, hr, y, hy, rfl⟩ := hz
  have hmon : y.2.2 = r.2.2 := simulateQ_hidden_eq prims D _ ((noCall_iff _ _).1
    (GameCount.wrongOutput_noCall prims D _ (fun t ht h =>
      FirstCounts.monitorCall_not_adds prims (c := .stream) nofun ht
          (adds_of_honestIn prims h)) _ _ _)) r.2 y hy
  rw [show (((r.1, y.1), y.2) : _ × StreamState hs C).2.2 = y.2.2 from rfl, hmon]
  exact treePhase_hiddenKeyBound prims K circuits settings D net tree s w m hpar hb r hr

end TreeRun

/-! ## The walk of the game -/

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
      (runLimit : ℕ)
  (D : C.Coalition)

attribute [local instance] inhabitedField

/-- The potential of the walk.
The honest operators hold one parameter, and under each name the keys of the hidden cells with
the setups of the runs that remain are at most `k`. -/
def HiddenPot {σ : Type} (k : ℕ) (s : FirstState hs C σ) (w : StreamState hs C) : Prop :=
  ParamAgree D s.real.operators ∧ ∀ name, ∃ keys : Finset Seed,
    keys.card + remaining runLimit treeSetups s.real.runs ≤ k ∧
      ∀ key ρ idx position, w.2 ((name, key), ρ, idx, position) ≠ none → key ∈ keys

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem hiddenPot_mono {σ : Type} : ∀ k k' (s : FirstState hs C σ) (w : StreamState hs C), k ≤ k' →
    HiddenPot runLimit D k s w → HiddenPot runLimit D k' s w := by
  rintro k k' s w hk ⟨hp, h⟩
  exact ⟨hp, fun name => by
    obtain ⟨keys, hc, hcover⟩ := h name
    exact ⟨keys, hc.trans hk, hcover⟩⟩

/-- A computation of the world with no call of `PRG` on the free copy keeps the potential. -/
theorem inStream_hiddenMoves {σ β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β)
    (h : IsQueryBoundP oa (HonestIn prims .stream) 0) :
    FirstCounts.Moves (HiddenPot runLimit D) 0 (inStream (σ := σ) prims D oa) := by
  rintro k s w hs z hz
  simp only [inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
      support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have he := simulateQ_hidden_eq prims D oa h w y hy
  refine ⟨hs.1, fun name => ?_⟩
  obtain ⟨keys, hc, hcover⟩ := hs.2 name
  refine ⟨keys, by simpa using hc, fun key ρ idx position hcell => hcover key ρ idx position ?_⟩
  change y.2.2 _ ≠ none at hcell
  rwa [he] at hcell

/-- Each run of the run `run` adds at most `treeSetups tree` keys under each hidden name, when the
honest operators hold one parameter.
`streamTreeRun_hiddenKeyBound` states it for `streamTreeRun`. -/
def HiddenRun {σ : Type} (run : RunOf hs C σ) : Prop :=
  ∀ (tree : Tree) (s : RealState C σ) (w : StreamState hs C) (m : ℕ), ParamAgree D s.operators →
    HiddenKeyBound w.2 m → ∀ z ∈ support ((run tree s).run w), HiddenKeyBound z.2.2
        (m + treeSetups tree)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A run of `tree` that the game allows keeps the potential.
Its setups come from the runs that remain.
Its vote keeps the hidden streams. -/
theorem firstTreeRun_hiddenPot (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State)
    (hhidden : HiddenRun D run) (ready : RealState C net.State → StreamState hs C → Prop)
    (tree : Tree) (k : ℕ) (s : FirstState hs C net.State) (w : StreamState hs C)
    (hs : HiddenPot runLimit D k s w) (hrun : s.real.runs tree < runLimit) :
    ∀ z ∈ support (((firstTreeRunOf prims D net run ready tree).run s).run w),
      HiddenPot runLimit D k z.1.2 z.2 := by
  intro z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      bind_assoc,
    StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have he := simulateQ_hidden_eq prims D _ (FirstCounts.voteRound_honestIn prims .stream (by decide) D net
      x.1.1.1 _ fun j hashed hq => by
        obtain ⟨output, -, ho⟩ := Option.bind_eq_some_iff.1 hq
        exact FirstCounts.isVote_treeVote prims tree output hashed ho) x.2 y hy
  obtain ⟨hpar, hcells⟩ := hs
  have e := remaining_update runLimit treeSetups s.real.runs tree hrun
  have hb : HiddenKeyBound w.2 (k - remaining runLimit treeSetups s.real.runs) := fun name => by
    obtain ⟨keys, hc, hcover⟩ := hcells name
    exact ⟨keys, by omega, hcover⟩
  have hk : remaining runLimit treeSetups s.real.runs ≤ k := by
    obtain ⟨keys, hc, -⟩ := hcells (.parameter)
    omega
  have h := hhidden tree s.real w _ hpar hb x hx
  refine ⟨?_, fun name => ?_⟩
  · obtain ⟨parameter, hp⟩ := hpar
    exact ⟨parameter, fun i hi keys hkeys => hp i hi keys (by
      change ((s.real.operators i).keep (committed y.1.2 x.1.1.2 i) tree).keys = some keys at hkeys
      rwa [Ready.keep_keys] at hkeys)⟩
  · obtain ⟨keys, hc, hcover⟩ := h name
    refine ⟨keys, ?_, fun key ρ idx position hcell => hcover key ρ idx position ?_⟩
    · change keys.card + remaining runLimit treeSetups (Function.update s.real.runs tree
        (s.real.runs tree + 1)) ≤ k
      omega
    change y.2.2 _ ≠ none at hcell
    rwa [he] at hcell

/-- No computation makes a call of the empty predicate. -/
theorem isQueryBoundP_false {ι α : Type} {spec : OracleSpec ι}
    {h : DecidablePred fun _ : ι => False}
    (oa : OracleComp spec α) : @IsQueryBoundP _ _ _ oa (fun _ => False) h 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, fun u => by simpa only [↓reduceIte] using ih u⟩

theorem hiddenPot_quiet {σ : Type} : QuietKeeps prims D .stream (σ := σ)
    (HiddenPot runLimit D) := fun oa h =>
  inStream_hiddenMoves prims runLimit D oa (honestIn_of_adds prims h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem hiddenPot_frame {σ : Type} : FrameKeeps (hs := hs) (C := C) (σ := σ)
    (HiddenPot runLimit D) := by
  intro k s s' w hops hruns hpot
  obtain ⟨hpar, hcells⟩ := hpot
  refine ⟨by rw [hops]; exact hpar, fun name => ?_⟩
  obtain ⟨keys, hc, hcover⟩ := hcells name
  exact ⟨keys, by rw [hruns]; exact hc, hcover⟩

end Walk

/-! ## The hidden keys at the end of the game -/

section End

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
      (runLimit : ℕ)

attribute [local instance] inhabitedField

/-- The setups of `runLimit` runs of each tree are `gameSetups`. -/
theorem remaining_treeSetups : remaining runLimit treeSetups
    (fun _ => 0) = gameSetups runLimit := by
  simp only [remaining, Nat.sub_zero, treeSetups, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul,
    gameSetups]
  ring

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The honest operators that leave the seed generation with keys hold one parameter. -/
theorem paramAgree_start (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (state : A.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) (world : StreamState hs C)
    (hy : ((state, keys), world) ∈ support ((simulateQ (streamWorld prims D) (realExecution D A.net
      setupRounds (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec
          (Tsig.Keys C))) fun _ => ())).run (∅, ∅))) :
    ∃ parameter : PublicParam, ∀ i, i ∉ D.1 → ∀ ki, keys i = some ki → ki.publicParam = parameter := by
  unfold realExecution at hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  have e := hybridExecutePhase_real (worldRoles (hs := RoSpec hs C)) D (hybridOf A.net)
    noFunctionality setupRounds a.1 fun i =>
      (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))
  have hagree := SetupParameter.seedParameterAgree (E := E) prims D (hybridOf A.net) a.1 a.2
    ((state, keys), world) ((congrArg (fun X => ((state, keys), world) ∈
      support ((simulateQ (streamWorld prims D) X).run a.2)) e).mpr hy)
  by_cases h : ∃ j, j ∉ D.1 ∧ ∃ kj, keys j = some kj
  · obtain ⟨j, hj, kj, hkj⟩ := h
    exact ⟨kj.publicParam, fun i hi ki hki => hagree i j ki kj hi hj hki hkj⟩
  · exact ⟨⟨0, 0⟩, fun i hi ki hki => absurd ⟨i, hi, ki, hki⟩ h⟩

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The hidden keys at the end of `firstRunOf`, for each readiness test and each run with the bound
`HiddenRun`.
Each name has at most the setups of `runLimit` runs of each tree. -/
theorem firstRunOf_hiddenKeyBound (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (run : RunOf hs C A.net.State)
    (hhidden : HiddenRun D run) (ready : RealState C A.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (firstRunOf prims runLimit D A run ready),
      HiddenKeyBound r.2.2 (gameSetups runLimit) := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff, exists_eq_left,
      StateT.run_pure] at hr
  obtain ⟨t, ht, x, ⟨z, hz, hx⟩, rfl⟩ := hr
  have hseed := (GameCount.bound_iff _ _ _).1 (DigestBudgets.seedHonest prims (E := E)
      (c := .stream) nofun D A.net)
  have hworld : world.2 = ∅ := simulateQ_hidden_eq prims D _ hseed (∅, ∅) _ hy
  have hvote : t.2.2 = world.2 := simulateQ_hidden_eq prims D _
      (FirstCounts.voteRound_honestIn prims .stream (by decide) D A.net state
        (fun i => (keys i).map fun k : Tsig.Keys C => prims.hash.voteSeed k.publicParam)
        fun j hashed hq => by
          obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
          exact FirstCounts.isVote_voteSeed prims _) world t ht
  have hpot : HiddenPot runLimit D (remaining runLimit treeSetups (fun _ => 0))
      (⟨seedState D t.1.1 keys t.1.2, if (seedState D t.1.1 keys t.1.2).flag then some
          (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    obtain ⟨parameter, hp⟩ := paramAgree_start prims D A state keys world hy
    refine ⟨⟨parameter, fun i hi k hk => hp i hi k (Vote.committed_eq_some hk)⟩,
      fun name => ⟨∅, by simp; rfl, fun key ρ idx position h => ?_⟩⟩
    rw [hvote, hworld] at h
    exact absurd rfl h
  have hcall : ∀ t, FirstCounts.Moves (HiddenPot (σ := A.net.State) runLimit D) 0
      (inStream prims D (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))) := by
    intro t
    refine inStream_hiddenMoves prims runLimit D _ ?_
    rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
      OracleComp.lift (OracleSpec.query t) from rfl, adversary_query]
    change IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) : OracleComp
        (WorldSpec (RoSpec hs C)) _)
      (HonestIn prims .stream) 0
    rw [isQueryBoundP_query_iff]
    exact fun h => h.elim
  obtain ⟨-, hcells⟩ := FirstCounts.moves_bind
    (firstTreeRuns_walk prims runLimit D A.net (HiddenPot runLimit D) run ready .top
      (firstTreeRun_hiddenPot prims runLimit D A.net run hhidden ready .top) runLimit)
    (fun _ => firstSigning_walk prims runLimit D .stream nofun
      (DigestBudgets.signQuiet prims nofun) A run (HiddenPot runLimit D)
      (hiddenPot_mono runLimit D) ready
      (fun tree => firstTreeRun_hiddenPot prims runLimit D A.net run hhidden ready tree)
      (hiddenPot_quiet prims runLimit D) (hiddenPot_frame runLimit D) (fun _ => False)
          (fun _ h => h) (fun t => by simpa using hcall t) 0
      fun _ => isQueryBoundP_false _)
    _ _ t.2 hpot x (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨z, hz,
        hx⟩)
  intro name
  obtain ⟨keys', hc, hcover⟩ := hcells name
  refine ⟨keys', ?_, hcover⟩
  rw [← remaining_treeSetups runLimit]
  omega

/-- At the end of the game each hidden name has at most `gameSetups` keys. -/
theorem hiddenAtEnd : HiddenAtEnd prims K circuits settings runLimit := fun D A _ _ r hr =>
  firstRunOf_hiddenKeyBound prims runLimit D A.liftStreams _
    (fun tree s w m => streamTreeRun_hiddenKeyBound prims K circuits settings D A.liftStreams.net
      tree s w m) _ r hr

end End

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
