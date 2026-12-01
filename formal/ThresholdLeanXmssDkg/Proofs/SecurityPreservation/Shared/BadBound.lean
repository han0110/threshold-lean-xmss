module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Cover
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.FirstRecord

/-!
# The bound of the flag of the real game with the shared event

`sharedBadBound_of_parts` proves `SharedBadBound`, the flag bound `flagError` with the shared event.
A first record splits into the seeds, a start that fails `PassReady`, a run with its event, and
the four collisions at its world.
`PassRunBound` is the bound `runError` of one recorded run from a start that passes `PassReady`,
from `PassLaw`, `PassFresh`, `PassTopCover` and `PassBottomBound`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The bound of one recorded run with the shared event from a ready start.
The top tree has one ceremony, and `passCeremonyBad` at `topStart` is its bound.
A bottom tree has the cut of the library before its second ceremony, and `passCeremonyBad` is
the bound of each of its two ceremonies. -/
def PassRunBound (Th : HashInput → HashOutput) : Prop :=
  0 < settings.batchSize → 0 < runLimit → CircuitsCompute C circuits Th →
    ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ), DkgTsigHashBounded circuits settings
        runLimit A q →
      PassRunBad prims K circuits settings D A.liftStreams.net (PassReady prims
          (startBudget circuits settings runLimit C q) D)
        (runError (E := E) circuits settings runLimit C q)

omit [DecidableEq E] in
/-- `PassRunBound` from `PassLaw`, `PassFresh`, `PassTopCover` and `PassBottomBound`.
The top tree is `PassTopCover` and `passCeremonyBad` at `topStart`, as `runBad_top` of the
library.
A bottom tree is `PassBottomBound`. -/
theorem passRunBound_of_parts (Th : HashInput → HashOutput) (law : PassLaw prims K circuits
    settings)
    (fresh : PassFresh prims K circuits settings)
    (top : PassTopCover prims K circuits settings) (bottom : PassBottomBound prims K circuits
        settings runLimit Th) :
    PassRunBound prims K circuits settings runLimit Th := by
  intro batch runs compute D A q bounded tree s world ready flag
  obtain ⟨start, step, forge, hsum, -, hround, -⟩ := dkgTsigHashBounded_liftStreams circuits
    settings runLimit bounded
  have hstep : ∀ st sent, IsQueryBoundP (A.liftStreams.net.round st sent) prims.Counted step :=
    fun st sent => isQueryBoundP_of_queryCostAtMost (hround st sent) fun t ht => by
      rcases t with _ | _
      · exact ht.elim
      · exact le_rfl
  have hq : gameRounds circuits settings runLimit * step ≤ q := by omega
  cases tree with
  | bottom b => exact bottom batch runs compute D A q bounded b s world ready flag
  | top =>
    have hcover := ENNReal.toReal_mono (prEvent_ne_top _) (top D A.liftStreams.net s world ready.1)
    have hready : CeremonyReady prims D (startBudget circuits settings runLimit C q)
        (topStart s) world := ready
    have hjobs : (topStart (σ := A.liftStreams.net.State) s).jobs = topJobs := by
        simp only [topStart]
    have hbatches : (chunks settings.batchSize (topStart (σ := A.liftStreams.net.State)
        s).jobs).length =
        treeBatches settings .top := by
      rw [hjobs]
      exact topBatches settings
    have hroom := ledgerRoom_first (C := C) circuits settings runLimit runs .top q step
        (treeFuel circuits settings)
      (chunks settings.batchSize (topStart (σ := A.liftStreams.net.State) s).jobs).length le_rfl
          hbatches.le hq
    have hfuel : CheckTiming.ceremonyRounds circuits settings (gameParam D (topStart s).keys)
        (topStart (σ := A.liftStreams.net.State) s).jobs ≤ treeFuel circuits settings := by
      rw [hjobs]
      exact topFuel circuits settings _
    have hbad := passCeremonyBad prims K circuits settings runLimit law fresh D A.liftStreams.net q
        step
      (treeFuel circuits settings) hstep _ (topStart s) world
      (admissible_of_protocol circuits settings 0 (Vector.replicate V (digit 0)) _
          (Or.inl hjobs)) hready hroom
      (padded_le circuits settings runLimit runs q step _ le_rfl hq) hfuel
    have hfresh := topFresh_le (C := C) runLimit
    rw [hbatches] at hbad hcover
    unfold runError
    unfold ceremonyFresh at hfresh hbad
    have hk : (startBudget circuits settings runLimit C q).hiddenKeys = gameSetups runLimit := rfl
    rw [hk] at hbad
    linarith

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] in
/-- A first record splits into the seeds, a start that does not pass the test, a run with its event,
and the four collisions at its world, as `firstProbWith_le`. -/
theorem first_le {σ : Type} (mx : ProbComp (FirstState hs C σ × StreamState hs C)) :
    (Pr{let r ← mx}[r.1.first ≠ none]).toReal ≤
      (Pr{let r ← mx}[∃ world, r.1.first = some (.seeds, world)]).toReal +
      (Pr{let r ← mx}[∃ tree index world, r.1.first = some (.unready tree index, world) ∧
        ¬ GlobalEvent prims world]).toReal +
      (Pr{let r ← mx}[∃ tree index world, r.1.first = some (.run tree index, world) ∧ ¬ GlobalEvent
          prims world]).toReal +
      ((Pr{let r ← mx}[∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims
          EchoDomain
          world.1]).toReal +
        (Pr{let r ← mx}[∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims
            DeriveDomain world.1]).toReal +
        (Pr{let r ← mx}[∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims
            CopyDomain
            world.1]).toReal +
        (Pr{let r ← mx}[∃ stage world, r.1.first = some (stage, world) ∧
          DomainCollision prims SplitHashDomain world.1]).toReal) := by
  have cover := prReal_mono mx (fun r => r.1.first ≠ none) (fun r =>
      (∃ world, r.1.first = some (.seeds, world)) ∨
      ((∃ tree index world, r.1.first = some (.unready tree index, world) ∧ ¬ GlobalEvent prims
          world) ∨
      ((∃ tree index world, r.1.first = some (.run tree index, world) ∧ ¬ GlobalEvent prims world) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims EchoDomain world.1) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims DeriveDomain
          world.1) ∨
      ((∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims CopyDomain world.1) ∨
      (∃ stage world, r.1.first = some (stage, world) ∧ DomainCollision prims SplitHashDomain
          world.1)))))))
    (by
      intro r _ hfirst
      obtain ⟨⟨stage, world⟩, hsome⟩ := Option.ne_none_iff_exists'.mp hfirst
      cases stage with
      | seeds => exact Or.inl ⟨world, hsome⟩
      | unready tree index =>
        by_cases hglobal : GlobalEvent prims world
        · rcases hglobal with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, world, hsome, h⟩)))))
        · exact Or.inr (Or.inl ⟨tree, index, world, hsome, hglobal⟩)
      | run tree index =>
        by_cases hglobal : GlobalEvent prims world
        · rcases hglobal with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, world, hsome, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, world, hsome, h⟩)))))
        · exact Or.inr (Or.inr (Or.inl ⟨tree, index, world, hsome, hglobal⟩)))
  refine cover.trans ((prReal_or7_le mx _ _ _ _ _ _ _).trans ?_)
  linarith

omit [DecidableEq E] in
/-- `SharedBadBound` from the hops of the game with the first record and the bound `run` of one
recorded run. -/
theorem sharedBadBound_of_hops (Th : HashInput → HashOutput)
    (flagFirst : PassFlagFirst prims K circuits settings runLimit)
    (seeds : PassSeedsHop prims K circuits settings runLimit)
    (echo : PassCollisionHop prims K circuits settings runLimit EchoDomain (echoError runLimit C))
    (reuse : PassCollisionHop prims K circuits settings runLimit DeriveDomain
        (reuseError runLimit C))
    (copy : PassCollisionHop prims K circuits settings runLimit CopyDomain
        (copyError settings runLimit C))
    (split : PassCollisionHop prims K circuits settings runLimit SplitHashDomain
        (splitError settings runLimit C))
    (union : PassRunsUnion prims K circuits settings runLimit)
    (ready : PassReadyHop prims K circuits settings runLimit)
    (run : PassRunBound prims K circuits settings runLimit Th) :
    SharedBadBound prims K circuits settings runLimit Th := by
  intro batch runs compute D A q bounded
  have h₁ := flagFirst D A.liftStreams (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D)
  have hsplit := first_le prims (passFirst prims K circuits settings runLimit D A.liftStreams
    (PassReady (σ := A.liftStreams.net.State) prims (startBudget circuits settings runLimit C q) D))
  have h₂ := seeds D A q (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) bounded
  have hsign : ∀ tree, 0 ≤ runError (E := E) circuits settings runLimit C q tree := fun tree =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (checkErrorMax_nonneg circuits settings runLimit q))
      (by unfold freshError; positivity)
  have h₃ := union D A.liftStreams (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) _ hsign
    (run batch runs compute D A q bounded)
  have h₄ := ready D A q bounded
  have h₅ := echo D A q (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) bounded
  have h₆ := reuse D A q (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) bounded
  have h₇ := copy D A q (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) bounded
  have h₈ := split D A q (PassReady (σ := A.liftStreams.net.State) prims
      (startBudget circuits settings runLimit C q) D) bounded
  unfold passCollision at h₅ h₆ h₇ h₈
  unfold passFirstProb at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold flagError
  linarith

/-- `SharedBadBound` from the three statements `PassLaw`, `PassReadyHop` and `PassFlagFirst`.
The other premises of `sharedBadBound_of_hops` are the theorems of the game with the first
record and the bound of one recorded run by `passRunBound_of_parts`, with `passFresh`,
`passTopCover` and `passBottomBound`. -/
theorem sharedBadBound_of_parts (Th : HashInput → HashOutput)
    (law : PassLaw prims K circuits settings)
    (ready : PassReadyHop prims K circuits settings runLimit)
    (flagFirst : PassFlagFirst prims K circuits settings runLimit) :
    SharedBadBound prims K circuits settings runLimit Th :=
  sharedBadBound_of_hops prims K circuits settings runLimit Th flagFirst
    (passSeedsHop prims K circuits settings runLimit)
    (passEchoHop prims K circuits settings runLimit) (passReuseHop prims K circuits settings
        runLimit)
    (passCopyHop prims K circuits settings runLimit) (passSplitHop prims K circuits settings
        runLimit)
    (passRunsUnion prims K circuits settings runLimit) ready
    (passRunBound_of_parts prims K circuits settings runLimit Th law
        (passFresh prims K circuits settings)
      (passTopCover prims K circuits settings)
      (passBottomBound prims K circuits settings runLimit Th law
          (passFresh prims K circuits settings)))

/-- `SharedBadBound` from the two statements `PassReadyHop` and `PassFlagFirst`, by
`sharedBadBound_of_parts` with `passLaw`. -/
theorem sharedBadBound_of_ready (Th : HashInput → HashOutput)
    (ready : PassReadyHop prims K circuits settings runLimit)
    (flagFirst : PassFlagFirst prims K circuits settings runLimit) :
    SharedBadBound prims K circuits settings runLimit Th :=
  sharedBadBound_of_parts prims K circuits settings runLimit Th
      (passLaw prims K circuits settings) ready flagFirst

/-- The bound of the shared bad event.
The flag of the real game with recorded runs has probability at most `flagError`. -/
theorem sharedBadBound (Th : HashInput → HashOutput) :
    SharedBadBound prims K circuits settings runLimit Th :=
  sharedBadBound_of_ready prims K circuits settings runLimit Th
      (passReadyHop prims K circuits settings runLimit)
    (passFlagFirst prims K circuits settings runLimit)

end ThresholdLeanXmssSecurity.DkgSecurityProof
