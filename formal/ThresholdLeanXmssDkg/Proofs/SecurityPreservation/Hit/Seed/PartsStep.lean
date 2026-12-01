module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.SeedTouch
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.RestEmu

/-!
# The split of `PartsStep` into a commit side and a derive side

`PartsStep` compares the run on the parts of a hidden term `T` shifted by `δ` with `partsRef`.
The runs differ in the honest commitments and in the derivations of `T`.
The middle run `pairRun` has the commitments of `partsRef` and the derivations of the shifted run.
`CommitSide` bounds the shifted run by `pairRun`, and `DeriveSide` bounds `pairRun` by `partsRef`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal (seedGenAt commitAddress termAddress
  seedGenRest_eq_normal partsShift)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-! ## The middle world -/

section World

variable (prims : Primitives hs C) (D : C.Coalition)

/-- A commitment cell of the seed generation between two honest operators. -/
def PairCell (q : ι) : Prop :=
  ∃ (i j : C.Party) (r : List Seed), i ∉ D.1 ∧ j ∉ D.1 ∧
    q = prims.setupCell (.commit .seedGen i j r)

/-- The state of `pairWorld`, namely the state of `loggedWorld`, the private cache and the flag. -/
abbrev PairState (hs : OracleSpec ι) (C : Committee) := LogState hs C × hs.QueryCache × Bool

/-- `flagAt X` where a free call of `H` at a commitment cell between two honest operators takes its
answer from the private cache and leaves the world as it is. -/
def pairWorld (X : ι) : QueryImpl (WorldSpec (RoSpec hs C)) (StateT (PairState hs C) ProbComp) :=
  fun t => match t with
  | .inr (.inr (.inl q)) =>
      if PairCell prims D q then StateT.mk fun s =>
        (fun r => (r.1, (s.1, r.2, s.2.2))) <$> (hs.randomOracle q).run s.2.1
      else StateT.mk fun s => (fun r => (r.1, (r.2, s.2))) <$>
        (loggedWorld prims D (.inr (.inr (.inl q)))).run s.1
  | t => StateT.mk fun s =>
      (fun r => (r.1, (r.2, s.2.1, s.2.2 || decide (TouchAt X t)))) <$> (loggedWorld prims D t).run s.1

end World

/-! ## The three runs -/

section Runs

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

/-- The parts with the term part of `T` shifted by `δ` at the holders of `T`. -/
abbrev shiftBy (T : C.Term) (δ : {k // k ∈ C.holders T} → Seed) :
    (C.Party → Parts C) → C.Party → Parts C :=
  shiftAll T (extendShift T δ)

/-- The run on the shifted parts in the form of `suffixAt`. The suffix asks the commit addresses and
the derive addresses of the shifted parts, in `flagAt` of the shifted hidden cell. -/
def shiftRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) : ProbComp Bool := do
  let x ← (simulateQ (loggedWorld prims D) (dealtPrefix A)).run ((∅, ∅), [])
  let z ← (simulateQ (flagAt prims D (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T)))
    (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1
      (commitAddress (shiftBy T δ x.1.2.2)) (termAddress D (shiftBy T δ x.1.2.2)))).run
      (x.2, (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome)
  pure z.2.2

/-- The middle run. The suffix asks the commit addresses of the unshifted parts and the derive
addresses of the shifted parts, in `pairWorld` of the shifted hidden cell. -/
def pairRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) : ProbComp Bool := do
  let x ← (simulateQ (loggedWorld prims D) (dealtPrefix A)).run ((∅, ∅), [])
  let z ← (simulateQ (pairWorld prims D (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T)))
    (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x.1
      (commitAddress x.1.2.2) (termAddress D (shiftBy T δ x.1.2.2)))).run
      (x.2, ∅, (x.2.1.1 (prims.setupCell (hiddenInput (shiftBy T δ x.1.2.2) T))).isSome)
  pure z.2.2.2

/-- For a term `T` with no corrupt holder and each shift `δ` of its holders, the touch at the
shifted hidden cell in the run on the shifted parts has at most the probability of the touch in
the middle run. The bound is a mean over the run from the empty start. -/
def CommitSide : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed), ¬ KnownTo D.1 T →
    Pr{let b ← shiftRun prims K circuits settings runLimit D A T δ}[b = true] ≤
      Pr{let b ← pairRun prims K circuits settings runLimit D A T δ}[b = true]

/-- For a term `T` with no corrupt holder and each shift `δ` of its holders, the touch at the
shifted hidden cell in the middle run has at most the probability that the reference run names
`δ`. The bound is a mean over the run from the empty start. -/
def DeriveSide : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed), ¬ KnownTo D.1 T →
    Pr{let b ← pairRun prims K circuits settings runLimit D A T δ}[b = true] ≤
      Pr{let r ← partsRef prims K circuits settings runLimit D A T}[
        δ ∈ partsNamed prims T r.1 r.2.2]

omit [Fintype E] [DecidableEq E] in
/-- The suffix on the shifted parts is `suffixAt` on the unshifted parts with the commit addresses and
the derive addresses of the shifted parts. -/
theorem dealtSuffix_shift (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (x : PrefixOut hs C A.net.State) (T : C.Term) (c : C.Party → Seed) (hT : ¬ KnownTo D.1 T) :
    dealtSuffix prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A (mapParts (shiftAll T c) x) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
        (commitAddress (shiftAll T c x.2.2)) (termAddress D (shiftAll T c x.2.2)) := by
  unfold dealtSuffix suffixAt mapParts
  rw [seedGenRest_eq_normal, partsShift prims D A.net x.1.1 x.1.2 x.2.1.1 x.2.1.2.2 x.2.2 T c hT]

omit [Fintype E] [DecidableEq E] in
theorem touchRunWith_eq_shiftRun (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) (hT : ¬ KnownTo D.1 T) :
    touchRunWith prims K circuits settings runLimit D A T (shiftBy T δ) =
      shiftRun prims K circuits settings runLimit D A T δ := by
  unfold touchRunWith shiftRun
  refine bind_congr fun x => ?_
  rw [dealtSuffix_shift prims K circuits settings runLimit D A x.1 T _ hT]

omit [Fintype E] [DecidableEq E] in
/-- `CommitSide` and `DeriveSide` give `PartsStep`. -/
theorem partsStep_of_sides (commit : CommitSide prims K circuits settings runLimit)
    (derive : DeriveSide prims K circuits settings runLimit) :
    PartsStep prims K circuits settings runLimit := by
  intro D A T δ hT
  rw [touchRunWith_eq_shiftRun prims K circuits settings runLimit D A T δ hT]
  exact (commit D A T δ hT).trans (derive D A T δ hT)

end Runs

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
