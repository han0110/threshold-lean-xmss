module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ledger.Sound
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Budgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Glue

/-!
# The ledger of the coin keys at the end of the game

A run of `tree` with its monitor adds at most `treeFuel * step + treeCoins tree` charged inputs
and `treeCoins tree` expansion keys (`SoundRun`).
A vote adds at most `step` charged inputs and no expansion key.
`SoundPot` is the potential of the walk of `firstRunOf` with this ledger.
The module bounds the ledger at the end and proves `Ready.SoundAtEnd` at `streamTreeRun`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open FirstCounts DigestBudgets
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] wrongOutput

/-! ## The coin calls of one run of a tree -/

section Tree

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The ceremonies of a tree make at most `P` coin calls for each batch of the tree, when each run
of a job list of the protocol makes at most `P` for each of its batches. The lanes, PRF and mask
calls of the ceremony hash with the lanes hash `signLanes` make none. -/
theorem sflows_ceremonyOutput_of (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List (List Bit))))
    (P : ℕ)
    (hrun : ∀ (b : Fin (2 ^ LAYER_HEIGHT)) (encoding : Vector (Fin CHAIN_LENGTH) V) (jobs : List Job),
      (jobs = topJobs ∨ jobs = bottomJobs b ∨ jobs = signJobs b encoding) →
        SFlows prims (run jobs) ((chunks settings.batchSize jobs).length * P))
    (held : HeldTop) (tree : Tree) :
    SFlows prims (ceremonyOutput (laneCeremonyHash (E := E) prims (GameCount.signLanes prims))
      publicParam run held tree) (treeBatches settings tree * P) := by
  have hsig : HashClass.challenge ≠ .signing := nofun
  have hL : ∀ x, NoCall (InClass prims .challenge) (GameCount.signLanes prims x) :=
    fun x => noCall_of_onlySign prims hsig (GameCount.onlySign_signLanes prims x)
  have hv : ∀ {α : Type} (x : Quiet (E := E) prims .challenge α), SFlows prims (quietVal prims x) 0 :=
    fun x => SFlows.of_stateBound prims x.2
  have hmap : ∀ {β : Type} (b : β), quietVal prims (pure b : Quiet (E := E) prims .challenge β) = pure b :=
    fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : Quiet (E := E) prims .challenge β)
      (g : β → Quiet (E := E) prims .challenge γ),
      quietVal prims (x >>= g) = quietVal prims x >>= fun b => quietVal prims (g b) :=
    fun _ _ => rfl
  rw [← mapHash_quietHash prims _ hsig hL]
  cases tree with
  | top =>
    rw [treeBatches.eq_1]
    unfold ceremonyOutput
    refine (SFlows.bind prims (m := 0) (hrun ⟨0, Nat.two_pow_pos _⟩ (Vector.replicate V (digit 0)) topJobs
      (Or.inl rfl)) fun out => ?_).mono prims (Nat.add_zero _).le
    rcases out with _ | outputs
    · exact SFlows.pure prims _
    dsimp only
    rw [← topOutputOf_map_monad (m := Quiet (E := E) prims .challenge) (quietVal prims) hmap hbind,
      map_eq_bind_pure_comp]
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    · intro _
      exact SFlows.pure prims _
  | bottom b =>
    rw [treeBatches.eq_2, Nat.add_mul]
    unfold ceremonyOutput
    refine SFlows.bind prims (hrun b (Vector.replicate V (digit 0)) (bottomJobs b) (Or.inr (Or.inl rfl)))
      fun out => ?_
    rcases out with _ | outputs
    · exact (SFlows.pure prims _).mono prims (Nat.zero_le _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := Quiet (E := E) prims .challenge) (quietVal prims)
      hmap hbind]
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    intro root
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    intro base
    rw [show (mapHash (quietVal prims) (quietHash (E := E) prims _ hsig hL)).lanes =
      fun x => quietVal prims ((quietHash (E := E) prims _ hsig hL).lanes x) from rfl]
    rw [← findCodeword_map_monad (m := Quiet (E := E) prims .challenge) (quietVal prims) hmap hbind]
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    intro found
    rcases found with _ | ⟨randomizer, x⟩
    · exact (SFlows.pure prims _).mono prims (Nat.zero_le _)
    dsimp only
    rw [← chunks_signJobs settings b x]
    refine (SFlows.bind prims (m := 0) (hrun b x (signJobs b x) (Or.inr (Or.inr rfl))) fun out => ?_).mono
      prims (Nat.add_zero _).le
    rcases out with _ | values
    · exact SFlows.pure prims _
    dsimp only
    rw [← heldPath_map_monad (m := Quiet (E := E) prims .challenge) (quietVal prims) hmap hbind]
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    intro path
    rw [← layerRoot_map_monad (m := Quiet (E := E) prims .challenge) (quietVal prims) hmap hbind]
    refine SFlows.zero_bind prims ?_ ?_
    · exact hv _
    intro topRoot
    split_ifs
    · exact SFlows.pure prims _
    · exact SFlows.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The ceremonies of a tree at one operator make at most `batchCoins` coin calls for each batch of
the tree. Each job list of the protocol is admissible, the signature ceremony for each encoding. -/
theorem sflows_ceremonyOutput (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    SFlows prims (ceremonyOutput (laneCeremonyHash (E := E) prims (GameCount.signLanes prims))
      keys.publicParam (ceremonyRun (signHash prims) K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys) held tree)
      (treeBatches settings tree * batchCoins circuits settings) := by
  have e : (fun ctx (_ : ℕ) (_ : List Job) => realRunBuildingBlocks (G := RealSpec) prims.hash K ctx
      settings.mode) = fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode := by
    funext ctx _ _
    exact (realRunBuildingBlocks_withLanes K ctx settings.mode).symm
  have e' : ceremonyRun (G := RealSpec) prims.hash K circuits settings =
      ceremonyRun (signHash prims) K circuits settings :=
    (ceremonyRun_withLanes K circuits settings).symm
  refine sflows_ceremonyOutput_of prims settings keys.publicParam _ _ (fun b encoding jobs h st => ?_) held tree
  rw [← e, ← e']
  exact flows_ceremonyRun prims K circuits settings i keys jobs
    (admissible_of_protocol circuits settings b encoding jobs h) st

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The program of one operator in one run of `tree` makes at most `batchCoins` coin calls for each
batch of the tree. -/
theorem flows_treeProgram (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    Flows prims (treeProgram prims.hash K circuits settings i operator tree)
      (treeBatches settings tree * batchCoins circuits settings) := by
  have hnew : ∀ (keys : Tsig.Keys C) (held : HeldTop),
      Flows prims (newTree (signHash prims) K circuits settings i keys held tree :
        PartyM (RoSpec hs C) C E RealSpec _) (treeBatches settings tree * batchCoins circuits settings) := by
    intro keys held
    unfold newTree newTreeWith
    rw [ceremonyHash_withLanes]
    refine (Flows.bind prims (m := 0) ?_ fun out _ => ?_).mono prims (Nat.add_zero _).le
    · rw [StateT.run'_eq, map_eq_bind_pure_comp]
      exact (Flows.bind prims (m := 0) (sflows_ceremonyOutput prims K circuits settings i keys held tree (0, 0))
        fun _ _ => Flows.of_classBound prims (ClassBound.pure _)).mono prims (Nat.add_zero _).le
    · rcases out with _ | output
      · exact Flows.of_classBound prims ClassBound.failure
      · exact Flows.of_classBound prims (ClassBound.pure _)
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact hnew keys _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact (Flows.of_classBound prims ClassBound.failure).mono prims (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact hnew keys top

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of `HonestIn c` adds a cell of class `c`. -/
theorem adds_of_honestIn {c : HashClass} {t : (WorldSpec (RoSpec hs C)).Domain} (h : HonestIn prims c t) :
    Adds prims c t := by
  rcases t with (_ | _) | _
  · exact h.elim
  · exact h.elim
  · exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of `OwnAdds c` adds a cell of class `c`. -/
theorem adds_of_ownAdds {c : HashClass} {t : (WorldSpec (RoSpec hs C)).Domain} (h : OwnAdds prims c t) :
    Adds prims c t := by
  rcases t with (_ | _) | _
  · exact h
  · trivial
  · exact h.elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The monitor makes no call of `Q` when `Q` excludes each call of the monitor. -/
theorem wrongOutput_bound (D : C.Coalition) (Q : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (hQ : ∀ t, GameCount.MonitorCall prims t → ¬ Q t) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    IsQueryBoundP (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs)) Q 0 :=
  (noCall_iff _ _).1 (GameCount.wrongOutput_noCall prims D Q hQ keys tree outputs)

omit [Fintype E] [DecidableEq E] in
/-- The ledger of the phase of one run of `tree`. An adversary with `step` calls in class
`challenge` in a round adds at most `treeFuel * step` charged inputs, and the honest operators add
at most `coinKeysOf (treeBatches tree)` charged inputs and expansion keys, on every outcome. -/
theorem treePhase_soundCache (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .challenge) step) (tree : Tree)
    (s : RealState C net.State) (w : StreamState hs C) (seen : Finset ι) (keys : Finset Seed)
    (hseen : SoundCache prims 0 w.1 seen keys) :
    ∀ z ∈ support ((simulateQ (streamWorld prims D) (executePhase worldRoles D net
      (treeFuel circuits settings) s.adversary fun i =>
        treeProgram prims.hash K circuits settings i (s.operators i) tree)).run w),
      ∃ (seen' : Finset ι) (keys' : Finset Seed), SoundCache prims 0 z.2.1 seen' keys' ∧
        seen'.card ≤ seen.card +
          (treeFuel circuits settings * step + coinKeysOf circuits settings C (treeBatches settings tree)) ∧
        keys'.card ≤ keys.card + coinKeysOf circuits settings C (treeBatches settings tree) := by
  have hflow : WorldFlow prims (executePhase worldRoles D net (treeFuel circuits settings) s.adversary
      fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (coinKeysOf circuits settings C (treeBatches settings tree)) ∅ := by
    refine (worldFlow_executePhase prims D net _ _ _
      (fun _ => treeBatches settings tree * batchCoins circuits settings)
      (fun j _ => flows_treeProgram prims K circuits settings j _ tree) ∅).mono prims ?_ subset_rfl
    rw [sum_batchCoins]
  intro z hz
  obtain ⟨seen', keys', h', hc', hk'⟩ := simulateQ_soundCache prims D _ _ _ ∅ w seen keys
    (ownAdds_executePhase prims .challenge D net step hround _ _ _) hflow (Finset.empty_subset _) hseen z hz
  exact ⟨seen', keys', h', by omega, hk'⟩

omit [Fintype E] [DecidableEq E] in
/-- The ledger of one run of `tree` with its monitor. It is the ledger of the phase, and the
monitor adds no charged input and no expansion key. -/
theorem streamTreeRun_soundCache (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .challenge) step) (tree : Tree)
    (s : RealState C net.State) (w : StreamState hs C) (seen : Finset ι) (keys : Finset Seed)
    (hseen : SoundCache prims 0 w.1 seen keys) :
    ∀ z ∈ support ((streamTreeRun prims K circuits settings D net tree s).run w),
      ∃ (seen' : Finset ι) (keys' : Finset Seed), SoundCache prims 0 z.2.1 seen' keys' ∧
        seen'.card ≤ seen.card +
          (treeFuel circuits settings * step + coinKeysOf circuits settings C (treeBatches settings tree)) ∧
        keys'.card ≤ keys.card + coinKeysOf circuits settings C (treeBatches settings tree) := by
  have hmonitor : ∀ (Q : (WorldSpec (RoSpec hs C)).Domain → Prop), (∀ t, Q t → Adds prims .challenge t) →
      ∀ outputs : C.Party → Option TreeOutput,
        IsQueryBoundP (worldRoles.honest (wrongOutput prims.hash.toHash D (fun i => (s.operators i).keys)
          tree outputs)) Q 0 := fun Q hQ outputs =>
    wrongOutput_bound prims D Q (fun t ht hq => monitorCall_not_adds prims (c := .challenge) nofun ht (hQ t hq))
      _ _ _
  intro z hz
  unfold streamTreeRun at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, hr, y, hy, rfl⟩ := hz
  obtain ⟨seen₁, keys₁, h₁, hc₁, hk₁⟩ :=
    treePhase_soundCache prims K circuits settings D net step hround tree s w seen keys hseen r hr
  obtain ⟨seen₂, keys₂, h₂, hc₂, hk₂⟩ := simulateQ_soundCache prims D _ 0 0 ∅ r.2 seen₁ keys₁
    (hmonitor _ (fun _ h => adds_of_ownAdds prims h) _)
    (worldFlow_of_noHonestChallenge prims _ (hmonitor _ (fun _ h => adds_of_honestIn prims h) _) 0 ∅)
    (Finset.empty_subset _) h₁ y hy
  exact ⟨seen₂, keys₂, h₂, by omega, by omega⟩

end Tree

/-! ## The ledger of the coin keys through the game -/

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (step keysBound : ℕ)

attribute [local instance] inhabitedField

/-- The honest coin keys of one run of `tree`. -/
abbrev treeCoins (C : Committee) (tree : Tree) : ℕ := coinKeysOf circuits settings C (treeBatches settings tree)

/-- The potential of the walk. The ledger `SoundCache` holds with `seen` and `keys`, `seen` with the
charge of the runs that remain and their votes is at most `k`, and `keys` with the honest coin keys
of the runs that remain is at most `keysBound`. -/
def SoundPot {σ : Type} (k : ℕ) (s : FirstState hs C σ) (w : StreamState hs C) : Prop :=
  ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 w.1 seen keys ∧
    seen.card + remaining runLimit
      (fun tree => treeFuel circuits settings * step + treeCoins circuits settings C tree + step) s.real.runs ≤ k ∧
    keys.card + remaining runLimit (treeCoins circuits settings C) s.real.runs ≤ keysBound

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem soundPot_mono {σ : Type} : ∀ k k' (s : FirstState hs C σ) w, k ≤ k' →
    SoundPot prims circuits settings runLimit step keysBound k s w →
      SoundPot prims circuits settings runLimit step keysBound k' s w := by
  rintro k k' s w hk ⟨seen, keys, hseen, h1, h2⟩
  exact ⟨seen, keys, hseen, h1.trans hk, h2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem soundPot_frame {σ : Type} :
    FrameKeeps (hs := hs) (C := C) (σ := σ) (SoundPot prims circuits settings runLimit step keysBound) := by
  intro k s s' w _ hruns hpot
  obtain ⟨seen, keys, hseen, h1, h2⟩ := hpot
  refine ⟨seen, keys, hseen, ?_, ?_⟩
  · rw [hruns]
    exact h1
  · rw [hruns]
    exact h2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ownAdds_of_adds {c : HashClass} {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β} {n : ℕ}
    (h : IsQueryBoundP oa (Adds prims c) n) : IsQueryBoundP oa (OwnAdds prims c) n :=
  h.of_imp fun _ ht => adds_of_ownAdds prims ht

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem honestIn_of_adds {c : HashClass} {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β} {n : ℕ}
    (h : IsQueryBoundP oa (Adds prims c) n) : IsQueryBoundP oa (HonestIn prims c) n :=
  h.of_imp fun _ ht => adds_of_honestIn prims ht

/-- A computation of the world with at most `a` counted coin or expansion calls and no honest call
in class `challenge` moves the potential by `a`. -/
theorem inStream_soundMoves (D : C.Coalition) {σ β : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) β)
    (a : ℕ) (hown : IsQueryBoundP oa (OwnAdds prims .challenge) a)
    (hhonest : IsQueryBoundP oa (HonestIn prims .challenge) 0) :
    FirstCounts.Moves (SoundPot prims circuits settings runLimit step keysBound) a (inStream (σ := σ) prims D oa) := by
  rintro k s w ⟨seen, keys, hseen, h1, h2⟩ z hz
  simp only [inStream, StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨seen', keys', h', hc', hk'⟩ := simulateQ_soundCache prims D oa a 0 ∅ w seen keys hown
    (worldFlow_of_noHonestChallenge prims oa hhonest 0 ∅) (Finset.empty_subset _) hseen y hy
  exact ⟨seen', keys', h', by dsimp only; omega, by dsimp only; omega⟩

theorem soundPot_quiet (D : C.Coalition) {σ : Type} :
    QuietKeeps prims D .challenge (σ := σ) (SoundPot prims circuits settings runLimit step keysBound) :=
  fun oa h => inStream_soundMoves prims circuits settings runLimit step keysBound D oa 0
    (ownAdds_of_adds prims h) (honestIn_of_adds prims h)

/-- The ledger of each run of the run `run`. A run of `tree` adds at most `treeFuel * step` charged
inputs of the network and `treeCoins tree` charged inputs and expansion keys of the honest
operators. `streamTreeRun_soundCache` states it for `streamTreeRun`. -/
def SoundRun {σ : Type} (run : RunOf hs C σ) : Prop :=
  ∀ (tree : Tree) (s : RealState C σ) (w : StreamState hs C) (seen : Finset ι) (keys : Finset Seed),
    SoundCache prims 0 w.1 seen keys → ∀ z ∈ support ((run tree s).run w),
      ∃ (seen' : Finset ι) (keys' : Finset Seed), SoundCache prims 0 z.2.1 seen' keys' ∧
        seen'.card ≤ seen.card + (treeFuel circuits settings * step + treeCoins circuits settings C tree) ∧
        keys'.card ≤ keys.card + treeCoins circuits settings C tree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- An honest vote makes at most `step` counted calls in class `challenge` and no honest call in
class `challenge`. -/
theorem voteRound_challenge (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .challenge) step) (state : net.State)
    (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed))
    (hinput : ∀ j hashed, input j = some hashed → IsVote prims hashed) :
    IsQueryBoundP (voteRound worldRoles D net state input) (OwnAdds prims .challenge) step ∧
      IsQueryBoundP (voteRound worldRoles D net state input) (HonestIn prims .challenge) 0 :=
  ⟨Vote.voteRound_isQueryBoundP D net state input _ step hround fun j hashed hq => by
      obtain ⟨q, -, rfl⟩ := hinput j hashed hq
      exact isQueryBoundP_free_setup prims q _ 0 fun h => h.elim,
    voteRound_honestIn prims .challenge (by decide) D net state input hinput⟩

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A run of `tree` that the game allows keeps the potential. The charge of the run and of its vote
comes from the runs that remain. -/
theorem firstTreeRun_soundPot (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (run : RunOf hs C net.State) (hsound : SoundRun prims circuits settings step run)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .challenge) step)
    (ready : RealState C net.State → StreamState hs C → Prop) (tree : Tree)
    (k : ℕ) (s : FirstState hs C net.State) (w : StreamState hs C)
    (hpot : SoundPot prims circuits settings runLimit step keysBound k s w) (hrun : s.real.runs tree < runLimit) :
    ∀ z ∈ support (((firstTreeRunOf prims D net run ready tree).run s).run w),
      SoundPot prims circuits settings runLimit step keysBound k z.1.2 z.2 := by
  intro z hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨seen, keys, hcache, h1, h2⟩ := hpot
  obtain ⟨seen₁, keys₁, h₁, hc₁, hk₁⟩ := hsound tree s.real w seen keys hcache x hx
  obtain ⟨hown, hhonest⟩ := voteRound_challenge prims step D net hround x.1.1.1 _ fun j hashed hq => by
    obtain ⟨output, -, ho⟩ := Option.bind_eq_some_iff.1 hq
    exact isVote_treeVote prims tree output hashed ho
  obtain ⟨seen', keys', h', hc', hk'⟩ := simulateQ_soundCache prims D _ step 0 ∅ x.2 seen₁ keys₁ hown
    (worldFlow_of_noHonestChallenge prims _ hhonest 0 ∅) (Finset.empty_subset _) h₁ y hy
  have e1 := remaining_update runLimit
    (fun tree => treeFuel circuits settings * step + treeCoins circuits settings C tree + step) s.real.runs tree hrun
  have e2 := remaining_update runLimit (treeCoins circuits settings C) s.real.runs tree hrun
  refine ⟨seen', keys', h', ?_, ?_⟩
  · change seen'.card + remaining runLimit _ (Function.update s.real.runs tree (s.real.runs tree + 1)) ≤ k
    omega
  · change keys'.card + remaining runLimit _ (Function.update s.real.runs tree (s.real.runs tree + 1)) ≤
      keysBound
    omega

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The ledger at the end of `firstRunOf`, for each readiness test and each run with the ledger
`SoundRun`. The seed generation, each run of each tree up to `runLimit` and the forger charge their
calls, and the honest operators add at most the coin keys of `runLimit` runs of each tree. -/
theorem firstRunOf_soundCache (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (run : RunOf hs C A.net.State)
    (hsound : SoundRun prims circuits settings step run)
    (ready : RealState C A.net.State → StreamState hs C → Prop) (start forge : ℕ)
    (hstart : IsQueryBoundP A.net.start (InClass prims .challenge) start)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .challenge) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .challenge) forge) :
    ∀ r ∈ support (firstRunOf prims runLimit D A run ready),
      ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 r.2.1 seen keys ∧
        seen.card ≤ start + setupRounds * step + step + remaining runLimit
          (fun tree => treeFuel circuits settings * step + treeCoins circuits settings C tree + step) (fun _ => 0) +
            forge ∧
        keys.card ≤ remaining runLimit (treeCoins circuits settings C) (fun _ => 0) := by
  intro r hr
  unfold firstRunOf at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  simp only [StateT.run_get, support_pure, Set.mem_singleton_iff, exists_eq_left, StateT.run_pure] at hr
  obtain ⟨t, ht, x, ⟨z, hz, hx⟩, rfl⟩ := hr
  have hseedOwn := ownAdds_realExecution prims .challenge D A.net start step hstart hround setupRounds
    (fun i (_ : Unit) => (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) (fun _ => ())
  have hseedHonest := (GameCount.bound_iff _ _ _).1
    (seedHonest prims (E := E) (c := .challenge) nofun D A.net)
  obtain ⟨seen₀, keys₀, h₀, hc₀, hk₀⟩ := simulateQ_soundCache prims D _ _ 0 ∅ (∅, ∅) ∅ ∅ hseedOwn
    (worldFlow_of_noHonestChallenge prims _ hseedHonest 0 ∅) (Finset.empty_subset _)
    (SoundCache.of_covered prims 0 ∅ ∅ fun _ h => absurd rfl h) _ hy
  obtain ⟨hown, hhonest⟩ := voteRound_challenge prims step D A.net hround state
    (fun i => (keys i).map fun k : Tsig.Keys C => prims.hash.voteSeed k.publicParam)
    fun j hashed hq => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact isVote_voteSeed prims _
  obtain ⟨seen₁, keys₁, h₁, hc₁, hk₁⟩ := simulateQ_soundCache prims D _ step 0 ∅ world seen₀ keys₀ hown
    (worldFlow_of_noHonestChallenge prims _ hhonest 0 ∅) (Finset.empty_subset _) h₀ t ht
  let I := SoundPot (σ := A.net.State) prims circuits settings runLimit step
    (remaining runLimit (treeCoins circuits settings C) (fun _ => 0))
  have hcall : ∀ t, FirstCounts.Moves I (if LiftedForgeIn prims .challenge (σ := A.net.State) (.inl t) then 1 else 0)
      (inStream prims D (worldRoles.adversary (liftM ((unifSpec + RoSpec hs C).query t)))) := by
    intro t
    refine inStream_soundMoves prims circuits settings runLimit step _ D _ _ ?_ ?_
    · rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
        OracleComp.lift (OracleSpec.query t) from rfl, adversary_query]
      change IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) (OwnAdds prims .challenge) (if InClass prims .challenge t then 1 else 0)
      rw [isQueryBoundP_query_iff]
      split_ifs with ht
      · exact fun _ => Nat.one_pos
      · exact fun h => absurd h ht
    · rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
        OracleComp.lift (OracleSpec.query t) from rfl, adversary_query]
      change IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) :
        OracleComp (WorldSpec (RoSpec hs C)) _) (HonestIn prims .challenge) 0
      rw [isQueryBoundP_query_iff]
      exact fun h => h.elim
  have hpot : I (start + setupRounds * step + step + remaining runLimit
        (fun tree => treeFuel circuits settings * step + treeCoins circuits settings C tree + step) (fun _ => 0))
      (⟨seedState D t.1.1 keys t.1.2, if (seedState D t.1.1 keys t.1.2).flag then some (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    refine ⟨seen₁, keys₁, h₁, ?_, ?_⟩
    · change seen₁.card + remaining runLimit _ (fun _ => 0) ≤ _
      simp only [Finset.card_empty] at hc₀
      omega
    · change keys₁.card + remaining runLimit _ (fun _ => 0) ≤ _
      simp only [Finset.card_empty] at hk₀
      omega
  have htree := fun tree => firstTreeRun_soundPot prims circuits settings runLimit step
    (remaining runLimit (treeCoins circuits settings C) (fun _ => 0)) D A.net run hsound hround ready tree
  obtain ⟨seen, keys', hcache, h1, h2⟩ := FirstCounts.moves_bind
    (firstTreeRuns_walk prims runLimit D A.net I run ready .top (htree .top) runLimit)
    (fun _ => firstSigning_walk prims runLimit D .challenge nofun (signQuiet prims nofun) A run I
      (soundPot_mono prims circuits settings runLimit step _) ready htree
      (soundPot_quiet prims circuits settings runLimit step _ D) (soundPot_frame prims circuits settings runLimit step _)
      (LiftedForgeIn prims .challenge) (fun _ h => h) hcall forge hforge)
    _ _ t.2 hpot x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨z, hz, hx⟩)
  exact ⟨seen, keys', hcache, by omega, by omega⟩

end Walk

/-! ## The ledger at the end of the game -/

section End

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

attribute [local instance] inhabitedField

/-- The honest coin keys of `runLimit` runs of each tree are `gameCoinKeys`. -/
theorem remaining_treeCoins :
    remaining runLimit (treeCoins circuits settings C) (fun _ => 0) =
      gameCoinKeys circuits settings runLimit C := by
  simp only [remaining, Nat.sub_zero, treeCoins, coinKeysOf, gameCoinKeys, gameBatches]
  set M := maxBatch circuits settings fun jobs => halvings (tupleCount jobs)
  rw [show runLimit * (treeBatches settings .top + ∑ b : Fin (2 ^ LAYER_HEIGHT), treeBatches settings (.bottom b)) *
      C.n * (M + 2) = runLimit * (treeBatches settings .top * C.n * (M + 2)) +
        ∑ b : Fin (2 ^ LAYER_HEIGHT), runLimit * (treeBatches settings (.bottom b) * C.n * (M + 2)) by
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    ring]

theorem remaining_seenCost (step : ℕ) :
    remaining runLimit
        (fun tree => treeFuel circuits settings * step + treeCoins circuits settings C tree + step) (fun _ => 0) =
      runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings * step + runLimit * (1 + 2 ^ LAYER_HEIGHT) * step +
        remaining runLimit (treeCoins circuits settings C) (fun _ => 0) := by
  simp only [remaining, Nat.sub_zero, Nat.mul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- At the end of the game with the run `run` the coin keys and the expansions are within the
ledger, for each readiness test, when each run has the ledger `SoundRun` for each bound `step` of a
round of the network. -/
theorem soundAtEndOf (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (bounded : DkgTsigHashBounded circuits settings runLimit A q) (run : RunOf hs C A.liftStreams.net.State)
    (hsound : ∀ step, (∀ st sent, IsQueryBoundP (A.liftStreams.net.round st sent) (InClass prims .challenge) step) →
      SoundRun prims circuits settings step run)
    (ready : RealState C A.liftStreams.net.State → StreamState hs C → Prop) :
    ∀ r ∈ support (firstRunOf prims runLimit D A.liftStreams run ready),
      ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 r.2.1 seen keys ∧
        seen.card ≤ (startBudget circuits settings runLimit C q).coins ∧
        keys.card ≤ (startBudget circuits settings runLimit C q).keys := by
  intro r hr
  obtain ⟨start, step, forge, hsum, hst, hround, hf⟩ :=
    dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded .challenge
  dsimp only at hsum
  have hst' := isQueryBoundP_liftStreams_inClass prims .challenge _ _ hst
  have hround' := fun st sent => isQueryBoundP_liftStreams_inClass prims .challenge _ _ (hround st sent)
  obtain ⟨seen, keys, h, h1, h2⟩ := firstRunOf_soundCache prims circuits settings runLimit step D A.liftStreams
    run (hsound step hround') ready start forge hst' hround'
    (fun out => isQueryBoundP_forge_liftStreams prims .challenge A out forge (hf out)) r hr
  rw [remaining_seenCost, remaining_treeCoins] at h1
  rw [remaining_treeCoins] at h2
  have e : gameRounds circuits settings runLimit * step =
      setupRounds * step + step + runLimit * (1 + 2 ^ LAYER_HEIGHT) * treeFuel circuits settings * step +
        runLimit * (1 + 2 ^ LAYER_HEIGHT) * step := by
    unfold gameRounds
    ring
  refine ⟨seen, keys, h, ?_, h2⟩
  change seen.card ≤ q + gameCoinKeys circuits settings runLimit C
  omega

omit [Fintype E] [DecidableEq E] in
/-- At the end of the game the coin keys and the expansions are within the ledger. -/
theorem soundAtEnd : Ready.SoundAtEnd prims K circuits settings runLimit := fun D A q bounded r hr =>
  soundAtEndOf prims circuits settings runLimit D A q bounded _
    (fun step hround => streamTreeRun_soundCache prims K circuits settings D A.liftStreams.net step hround) _ r hr

end End

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
