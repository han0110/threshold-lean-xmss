module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CellHit
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CompareErrors

/-!
# The comparison game with one independent seed for each hidden term

`compWorld parts seed` is `loggedWorld` where a free call of `H` at the derive input of a hidden
term `T` gives the independent seed `seed T`. `compRun` runs the prefix in `loggedWorld`, draws
`seed`, and runs the suffix in `compWorld`. `SeedClose` bounds the game by the comparison game
plus `compCloseError`, and `CompHit` bounds a hit there by `compHitError`. Both give `HitSeed`.
-/


@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## The prefix and the suffix -/

/-- The result of the prefix, namely the state and the log of the start, the parameter, the seeds
and
the keys of the dealer, and the parts of the emulated operators. -/
abbrev PrefixOut (hs : OracleSpec ι) (C : Committee) (σ : Type) :=
  (σ × CallLog hs) × (PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) ×
    (C.Party → Parts C)

/-- The result of `dealtRun`. -/
abbrev RunOut (C : Committee) :=
  Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) × (C.Party → Option (Tsig.Keys C))

/-- The start, the keys of the dealer and the parts. -/
def dealtPrefix (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) (PrefixOut hs C A.net.State) := do
  let a ← observe A.net.start
  let b ← free (liftComp (prawnsKeyGen (C := C)) _)
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) =>
    (sampleParts : ProbComp (Parts C))) _)
  pure (a, b, parts)

/-- The rest of the seed generation and the rest of the game after the prefix `x`. -/
def dealtSuffix (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (x : PrefixOut hs C A.net.State) : OracleComp (WorldSpec (RoSpec hs C)) (RunOut C) := do
  let (state, emu) ← seedGenRest prims D A.net x.1.1 x.1.2 x.2.1.1 x.2.1.2.2 x.2.2
  let keys := fun i => (emu i).map fun _ => x.2.1.2.2 i
  let win ← (secRest prims K circuits settings runLimit m D A x.2.1.1 x.2.1.2.1 x.2.1.2.2 emu).run'
    (startState D state keys)
  pure (win, x.2.1.1, x.2.1.2.1, x.2.1.2.2, emu)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem dealtPartsRun_split (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    dealtPartsRun prims K circuits settings runLimit m D A = (do
      let x ← dealtPrefix A
      let y ← dealtSuffix prims K circuits settings runLimit m D A x
      pure (x.2.2, y)) := by
  unfold dealtPartsRun dealtPrefix dealtSuffix
  simp only [bind_assoc, pure_bind]

/-! ## The comparison game -/

/-- The hidden term whose derive input on the parts `parts` is at the cell `q`, if one exists. -/
def hiddenTermOf (D : C.Coalition) (parts : C.Party → Parts C) (q : ι) : Option C.Term :=
  if h : ∃ T, ¬ KnownTo D.1 T ∧ q = prims.setupCell (hiddenInput parts T) then
    some (Classical.choose h)
  else none

omit [∀ t, SampleableType (hs.Range t)] in
theorem hiddenTermOf_cell {D : C.Coalition} {parts : C.Party → Parts C} {q : ι} {T : C.Term}
    (h : hiddenTermOf prims D parts q = some T) : q = prims.setupCell (hiddenInput parts T) := by
  unfold hiddenTermOf at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact (Classical.choose_spec hex).2

/-- `loggedWorld` where a free call of `H` at the derive input of a hidden term `T` gives `seed T`
and changes no state. -/
def compWorld (D : C.Coalition) (parts : C.Party → Parts C) (seed : C.Term → Seed) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (LogState hs C) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.inl q)) =>
      match h : hiddenTermOf prims D parts q with
      | some T => (pure (cast (congrArg hs.Range (hiddenTermOf_cell prims h).symm)
          ((prims.setupEquiv (hiddenInput parts T)).symm (seed T))) :
            StateT (LogState hs C) ProbComp (hs.Range q))
      | none => loggedWorld prims D (.inr (.inr (.inl q)))
  | t => loggedWorld prims D t

/-- The comparison game. The prefix runs in `loggedWorld`, the seeds of the hidden terms are drawn
uniformly, and the suffix runs in `compWorld`. -/
def compRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    ProbComp ((C.Party → Parts C) × (C.Term → Seed) × (RunOut C × LogState hs C)) := do
  let x ← (simulateQ (loggedWorld prims D) (dealtPrefix A)).run ((∅, ∅), [])
  let seed ← $ᵗ (C.Term → Seed)
  let z ← (simulateQ (compWorld prims D x.1.2.2 seed)
    (dealtSuffix prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1)).run x.2
  pure (x.1.2.2, seed, z)

/-- A counted call asks a PRF cell under the independent seed of a hidden term. -/
def CompHitOf (D : C.Coalition)
    (r : (C.Party → Parts C) × (C.Term → Seed) × (RunOut C × LogState hs C)) : Prop :=
  ∃ q ∈ r.2.2.2.2, ∃ (T : C.Term) (x : Tsig.Point), ¬ KnownTo D.1 T ∧ q = prims.prfCell (r.2.1 T) x

/-- The step from the game with the keys of the dealer to the comparison game. -/
def SeedClose : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    (Pr{let z ← (simulateQ (loggedWorld prims D) (dealtPartsRun prims K circuits settings runLimit
      ⟨true, fun _ => 0⟩ D A.liftStreams)).run ((∅, ∅), [])}[CellHitOf prims D z]).toReal ≤
      (Pr{let r ← compRun prims K circuits settings runLimit D A.liftStreams}[
        CompHitOf prims D r]).toReal + compCloseError C q

/-- The hit in the comparison game. -/
def CompHit : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    (Pr{let r ← compRun prims K circuits settings runLimit D A.liftStreams}[
      CompHitOf prims D r]).toReal ≤ compHitError C q

/-! ## The glue -/

omit [Fintype E] [DecidableEq E] in
/-- The two statements of the comparison give `CellHit`. -/
theorem cellHit_of_compare (close : SeedClose prims K circuits settings runLimit)
    (hit : CompHit prims K circuits settings runLimit) :
    CellHit prims K circuits settings runLimit := by
  intro D A q bounded
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hlog : IsQueryBoundP (dealtPartsRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩
        D A.liftStreams) Logged 0 := by
      have h := LoggedCount.logged_dealtRun prims K circuits settings runLimit D ⟨true, fun _ => 0⟩
        (fun _ => rfl) A.liftStreams 0
        ((dkgTsigHashBounded_liftStreams_iff circuits settings runLimit A 0).2
          ((dkgTsigHashBounded_iff_hashBounded circuits settings runLimit A 0).1 bounded))
      rw [← snd_dealtPartsRun] at h
      exact (isQueryBoundP_map_iff _ _ _).1 h
    have h0 : Pr{let z ← (simulateQ (loggedWorld prims D)
        (dealtPartsRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D
          A.liftStreams)).run ((∅, ∅), [])}[CellHitOf prims D z] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨q, hq, _⟩ => by
        have hl := log_length_le prims D _ 0 hlog _ z hz
        simp only [List.length_nil, Nat.add_zero, Nat.le_zero, List.length_eq_zero_iff] at hl
        rw [hl] at hq
        exact List.not_mem_nil hq
    rw [h0]
    simp [hitSeedError]
  · by_cases big : 1 ≤ hitSeedError C q
    · refine le_trans ?_ big
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    · have hsmall : hitSeedError C q < 1 := lt_of_not_ge big
      unfold hitSeedError at hsmall ⊢
      refine (close D A q bounded).trans ((add_le_add_left (hit D A q bounded) _).trans ?_)
      rw [add_comm]
      exact errors_le C q hq hsmall

omit [Fintype E] [DecidableEq E] in
/-- The two statements of the comparison give `HitSeed`. -/
theorem hitSeed_of_compare (close : SeedClose prims K circuits settings runLimit)
    (hit : CompHit prims K circuits settings runLimit) :
    HitSeed prims K circuits settings runLimit :=
  hitSeed_of_cellHit prims K circuits settings runLimit
    (cellHit_of_compare prims K circuits settings runLimit close hit)

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
