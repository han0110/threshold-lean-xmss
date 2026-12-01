module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Provenance
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Count

/-!
# The calls of the game that can make a digest cell

`callCell t` is the digest cell that the call `t` asks or programs. `dealtRun` with no emulated run
programs no digest cell (`noProgDigest_dealtRun`), so it makes at most
`q + gameBatches * n * termCount C` calls with a digest cell (`charged_dealtRun`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit (NoProg)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (HonestP)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- The salt and the history hash of a digest cell of `H`. -/
def digestOf (q : ι) : Option (List Bit × Seed) :=
  if h : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q then some h.choose else none

/-- The digest cell that a call asks or programs. -/
def callCell : (WorldSpec (RoSpec hs C)).Domain → Option (List Bit × Seed)
  | .inl (.inl (.inr (.inl q))) => digestOf prims q
  | .inl (.inr ⟨.inl q, _⟩) => digestOf prims q
  | .inr (.inr (.inl q)) => digestOf prims q
  | _ => none

/-- A call with a digest cell. -/
def Charged (t : (WorldSpec (RoSpec hs C)).Domain) : Prop := callCell prims t ≠ none

/-- A programming call on a digest cell. -/
def ProgDigest : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inr ⟨.inl q, _⟩) => ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q
  | _ => False

theorem exists_of_digestOf {q : ι} (h : digestOf prims q ≠ none) :
    ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q := by
  unfold digestOf at h
  split_ifs at h with hp
  · exact hp
  · exact absurd rfl h

theorem charged_cases (t : (WorldSpec (RoSpec hs C)).Domain) (h : Charged prims t) :
    (Logged t ∨ HonestP (DigestCall prims) t) ∨ ProgDigest prims t := by
  rcases t with ((u | q | x) | ⟨q | x, v⟩) | (u | q | x)
  all_goals try exact absurd rfl h
  · exact Or.inl (Or.inl trivial)
  · exact Or.inr (exists_of_digestOf prims h)
  · obtain ⟨p, hp⟩ := exists_of_digestOf prims h
    exact Or.inl (Or.inr ⟨p.1, p.2, hp.symm⟩)

/-! ## No programming call on a digest cell -/

section Game

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (D : C.Coalition)

/-- A step of the signing phase that makes no programming call from each state. -/
def NoProgT {σ α : Type} (m : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop :=
  ∀ st, NoProg (m.run st)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_pure {σ α : Type} (a : α) :
    NoProgT (pure a : StateT (TsigState C) (WorldRealM hs C σ) α) :=
  fun _ => UsedHit.NoProg.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_bind {σ α β : Type} {m : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f : α → StateT (TsigState C) (WorldRealM hs C σ) β} (h : NoProgT m)
    (hf : ∀ a, NoProgT (f a)) : NoProgT (m >>= f) :=
  fun t => by
    rw [StateT.run_bind]
    exact (h t).bind fun p => hf p.1 p.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_lift {σ α : Type} {m : WorldRealM hs C σ α} (h : NoProg m) :
    NoProgT (StateT.lift m : StateT (TsigState C) (WorldRealM hs C σ) α) := fun st => by
  rw [StateT.run_lift]
  exact h.bind fun _ => UsedHit.NoProg.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_get_bind {σ α : Type}
    {f : RealState C σ → StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : ∀ s, NoProgT (f s)) : NoProgT (StateT.lift get >>= f) :=
  noProgT_bind (noProgT_lift UsedHit.NoProg.get) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_signLift {σ β : Type} (x : StateT (TsigState C) (OracleComp (LocalSpec hs C)) β) :
    NoProgT (signLift (σ := σ) x) := fun _ =>
  UsedHit.NoProg.lift (Collision.noProgram_free _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_simulateQ {σ κ : Type} {spec : OracleSpec κ} {α : Type}
    (impl : QueryImpl spec (StateT (TsigState C) (WorldRealM hs C σ))) (h : ∀ t, NoProgT (impl t))
    (oa : OracleComp spec α) : NoProgT (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact noProgT_pure _
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    exact noProgT_bind (h t) fun u => ih u

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_secRuns (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (net : NetAdversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) (tree : Tree) :
    ∀ count, NoProg (secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu
      tree count)
  | 0 => UsedHit.NoProg.pure _
  | count + 1 => by
    unfold secRuns
    refine UsedHit.NoProg.get.bind fun s => ?_
    split_ifs
    · refine UsedHit.NoProg.bind ?_ fun _ =>
        noProg_secRuns m hm net publicParam seeds dealt emu tree count
      unfold secRun
      refine UsedHit.NoProg.get.bind fun s' => ?_
      rw [ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _)]
      exact noProg_treeRun prims K circuits settings D net tree
    · exact UsedHit.NoProg.pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProgT_secOracles (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C))
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (q : Tsig.Request C) :
    NoProgT (secOracles prims K circuits settings runLimit m D A.net publicParam seeds dealt emu
      dealer q) := by
  unfold secOracles
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · exact noProgT_pure _
  · dsimp only
    unfold secTreeRequest
    refine noProgT_bind (noProgT_signLift _) fun answer => ?_
    dsimp only
    split_ifs
    · exact noProgT_bind (noProgT_lift (noProg_secRuns prims K circuits settings runLimit D m hm
        A.net publicParam seeds dealt emu _ 1)) fun _ => noProgT_get_bind fun s => by
          split <;> exact noProgT_pure _
    · exact noProgT_get_bind fun s => by split <;> exact noProgT_pure _
  all_goals
    dsimp only
    unfold secSignRequest
    refine noProgT_bind (noProgT_lift (UsedHit.NoProg.modify _)) fun _ =>
      noProgT_get_bind fun s => ?_
    split
    · exact noProgT_signLift _
    · exact noProgT_pure _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noProg_secSigning (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) :
    NoProg (secSigning prims K circuits settings runLimit m D A publicParam seeds dealt emu) := by
  unfold secSigning
  refine UsedHit.NoProg.get.bind fun s => ?_
  split
  · exact UsedHit.NoProg.pure _
  · unfold worldDealer
    simp only [bind_assoc, pure_bind]
    refine (UsedHit.NoProg.lift (Collision.noProgram_free _)).bind fun top => ?_
    refine UsedHit.NoProg.bind (fun st => noProgT_simulateQ _ (fun t => ?_) _ _ st) fun z => ?_
    · rcases t with t | q | q
      · exact noProgT_lift (UsedHit.NoProg.lift (Collision.noProgram_adversary _))
      · exact noProgT_secOracles prims K circuits settings runLimit D m hm A publicParam seeds
          dealt emu _ q
      · rcases q with _ | state
        · exact noProgT_lift (fun _ => noCall_pure _ _)
        · exact noProgT_lift (UsedHit.NoProg.modify _)
    · exact UsedHit.NoProg.lift (Collision.noProgram_free _)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem noProgDigest_programSeed (q : SetupQuery C) (hq : ∀ salt history, q ≠ .digest salt history)
    (value : Seed) : NoCall (ProgDigest prims) (programSeed prims q value) := by
  unfold programSeed program counted
  rw [simulateQ_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  refine noCall_query _ _ ?_
  rintro ⟨p, hp⟩
  exact hq p.1 p.2 (prims.setupCell_injective hp).symm

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem progDigest_program (t : (WorldSpec (RoSpec hs C)).Domain) (h : ProgDigest prims t) :
    WorldProgramQuery t := by
  rcases t with ((_ | _ | _) | ⟨_ | _, _⟩) | _ <;> first | exact h.elim | trivial

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
/-- The seed generation of the simulator programs no digest cell. -/
theorem noProgDigest_worldSeedGen (net : NetAdversary (RoSpec hs C) C E) :
    NoCall (ProgDigest prims) (worldSeedGen prims D net) := by
  have np : ∀ {α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α},
      NoCall WorldProgramQuery oa → NoCall (ProgDigest prims) oa :=
    fun h => noCall_mono _ (progDigest_program prims) h
  unfold worldSeedGen
  refine noCall_bind _ (np (noProgram_observe _)) fun p => ?_
  obtain ⟨state, early⟩ := p
  refine noCall_bind _ (np (Collision.noProgram_free _)) fun x => ?_
  obtain ⟨publicParam, seeds, dealt⟩ := x
  refine noCall_bind _ (np (Collision.noProgram_free _)) fun parts => ?_
  refine noCall_bind _ (np (noProgram_startSteps D _)) fun steps => ?_
  refine noCall_bind _ (np (noProgram_stepRound_observed D net state steps)) fun r => ?_
  obtain ⟨⟨state', steps', sent⟩, calls⟩ := r
  refine noCall_bind _ (np (Collision.noProgram_free _)) fun high => ?_
  refine noCall_bind _ (noProgDigest_programSeed prims _ (fun _ _ h => by cases h) _) fun _ => ?_
  refine noCall_bind _ (noCall_mapM _ _ _ fun T => ?_) fun _ => ?_
  · split
    · exact noProgDigest_programSeed prims _ (fun _ _ h => by cases h) _
    · exact noCall_pure _ _
  refine noCall_bind _ (noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_) fun _ => ?_
  · split
    · exact noProgDigest_programSeed prims _ (fun _ _ h => by cases h) _
    · exact noCall_pure _ _
  exact noCall_bind _ (np (noProgram_executeRounds_observed D net _ state' steps')) fun _ =>
    noCall_pure _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With no emulated run, the rest of a game, with the vote of the seed generation, makes no
programming call. -/
theorem noProg_secRest (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (dealt : C.Party → Tsig.Keys C) (emu : C.Party → Option (Tsig.Keys C)) :
    NoProg (secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu) := by
  unfold secRest
  refine UsedHit.NoProg.get.bind fun s =>
    (UsedHit.NoProg.lift (Collision.noProgram_voteRound D A.net _ _)).bind fun v => ?_
  obtain ⟨state', ok⟩ := v
  exact (UsedHit.NoProg.set _).bind fun _ => UsedHit.NoProg.bind (noProg_secRuns prims K circuits
    settings runLimit D m hm A.net publicParam seeds dealt (committed ok emu) .top runLimit)
    fun _ => noProg_secSigning prims K circuits settings runLimit D m hm A publicParam seeds dealt
      (committed ok emu)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `dealtRun` with no emulated run programs no digest cell. -/
theorem noProgDigest_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) :
    NoCall (ProgDigest prims) (dealtRun prims K circuits settings runLimit m D A) := by
  unfold dealtRun
  refine noCall_bind _ (noProgDigest_worldSeedGen prims D A.net) fun x => ?_
  obtain ⟨state, publicParam, seeds, dealt, emu⟩ := x
  refine noCall_bind _ ?_ fun _ => noCall_pure _ _
  rw [StateT.run'_eq]
  refine noCall_map _ _ (noCall_mono _ (progDigest_program prims) ?_)
  exact noProg_secRest prims K circuits settings runLimit D m hm A publicParam seeds dealt emu _

omit [Fintype E] [DecidableEq E] in
/-- `dealtRun` with no emulated run makes at most `q + gameBatches * n * termCount C` calls with a
digest cell for an adversary with the hash budget `q`. -/
theorem charged_dealtRun (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
    (A : Adversary (RoSpec hs C) C E) (q : ℕ)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q) :
    IsQueryBoundP (dealtRun prims K circuits settings runLimit m D A) (Charged prims)
      (q + gameBatches settings runLimit * C.n * termCount C) := by
  have h₁ := FirstCounts.isQueryBoundP_add
    (r := fun t => Logged t ∨ HonestP (DigestCall prims) t) (fun _ h => h) _ _ _
    (LoggedCount.logged_dealtRun prims K circuits settings runLimit D m hm A q bounded)
    (digest_dealtRun prims K circuits settings runLimit D m hm A)
  exact (FirstCounts.isQueryBoundP_add (charged_cases prims) _ _ _ h₁
    ((noCall_iff _ _).1 (noProgDigest_dealtRun prims K circuits settings runLimit D m hm A))).mono
      (by omega)

end Game

end ThresholdLeanXmssSecurity.DkgSecurityProof
