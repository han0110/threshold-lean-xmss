module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Cache
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Clash
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.RefDealer.Split

/-!
# The first hit under an emulated seed as a hit of a hidden cell

`CellHitOf` states that a counted call asks a PRF cell under the seed of the cache at the derive
input `hiddenInput parts T` of a hidden term `T`. `CellHit` bounds this event by `hitSeedError`,
and `hitSeed_of_cellHit` gives `HitSeed` from it.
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

/-- `dealtRun` with the parts of the emulated operators in its result. -/
def dealtPartsRun (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) ((C.Party → Parts C) ×
      (Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) × (C.Party → Option (Tsig.Keys
          C)))) := do
  let (state, early) ← observe A.net.start
  let (parameter, seeds, dealt) ← free (liftComp (prawnsKeyGen (C := C)) _)
  let parts ← free (liftComp (OverPermutation.sequenceFin fun (_ : C.Party) => (sampleParts :
      ProbComp (Parts C))) _)
  let (state, emu) ← seedGenRest prims D A.net state early parameter dealt parts
  let keys := fun i => (emu i).map fun _ => dealt i
  let win ← (secRest prims K circuits settings runLimit m D A parameter seeds dealt emu).run'
      (startState D state keys)
  pure (parts, (win, parameter, seeds, dealt, emu))

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem snd_dealtPartsRun (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Prod.snd <$> dealtPartsRun prims K circuits settings runLimit m D A =
      dealtRun prims K circuits settings runLimit m D A := by
  unfold dealtPartsRun dealtRun
  rw [worldSeedGen_eq]
  simp only [seedGenTail_eq_rest prims, map_bind, bind_assoc, pure_bind, map_pure]

/-- A counted call asks a PRF cell under the end value of the cache at the derive input of a hidden
term. -/
def CellHitOf (D : C.Coalition) (z : ((C.Party → Parts C) ×
    (Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) × (C.Party → Option (Tsig.Keys
        C)))) ×
      LogState hs C) : Prop :=
  ∃ q ∈ z.2.2, ∃ (T : C.Term) (v : Seed) (x : Tsig.Point), ¬ KnownTo D.1 T ∧
    seedAt prims z.2.1.1 (hiddenInput z.1.1 T) = some v ∧ q = prims.prfCell v x

/-- The bound of `CellHitOf` in the game with the keys of the dealer and no emulated run. -/
def CellHit : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    (Pr{let z ← (simulateQ (loggedWorld prims D) (dealtPartsRun prims K circuits settings runLimit
      ⟨true, fun _ => 0⟩ D A.liftStreams)).run ((∅, ∅), [])}[CellHitOf prims D z]).toReal ≤
      hitSeedError C q

omit [Fintype E] [DecidableEq E] in
/-- On the support of `dealtPartsRun`, `HitSeedOf` is inside `CellHitOf`. -/
theorem cellHitOf_of_hit (m : Mode) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (z : ((C.Party → Parts C) ×
      (Bool × PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C) × (C.Party → Option (Tsig.Keys
          C)))) ×
        LogState hs C)
    (hz : z ∈ support ((simulateQ (loggedWorld prims D) (dealtPartsRun prims K circuits settings
        runLimit m D A)).run
      ((∅, ∅), [])))
    (hit : ∃ q ∈ z.2.2, ∃ (i : C.Party) (keys : Tsig.Keys C) (T : C.Term) (x : Tsig.Point), i ∉ D.1
        ∧
      z.1.2.2.2.2.2 i = some keys ∧ i ∈ C.holders T ∧ ¬ KnownTo D.1 T ∧
        q = prims.prfCell (keys.seed T) x) :
    CellHitOf prims D z := by
  obtain ⟨q, hq, i, keys, T, x, hi, hk, hiT, hT, rfl⟩ := hit
  unfold dealtPartsRun at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, rfl⟩ := hz
  have hcache := termCached prims D A.net a.1.1 a.1.2 b.1.1 b.1.2.2 c.1 c.2 d hd i keys T hi hk hiT
      hT
  have hmono := ThresholdLeanXmssSecurity.DkgSecurityProof.loggedWorld_cache_le prims D _ d.2 e he
  exact ⟨_, hq, T, keys.seed T, x, hT, seedAt_mono prims hmono hcache, rfl⟩

omit [Fintype E] [DecidableEq E] in
/-- `CellHit` gives `HitSeed`. -/
theorem hitSeed_of_cellHit (cell : CellHit prims K circuits settings runLimit) :
    HitSeed prims K circuits settings runLimit := by
  intro D A q bounded
  refine le_trans ?_ (cell D A q bounded)
  generalize A.liftStreams = A
  unfold dealtProb
  have e₁ := congrArg (fun x => StateT.run x (((∅, ∅), []) : LogState hs C))
    (sharedDealt_erase prims D K circuits settings runLimit ⟨true, fun _ => 0⟩ A)
  have e₂ := congrArg (fun x => StateT.run (simulateQ (loggedWorld prims D) x) (((∅, ∅), []) :
      LogState hs C))
    (snd_dealtPartsRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A)
  simp only [StateT.run_map, simulateQ_map] at e₁ e₂
  have h₁ :
      Pr{let r ← (sharedDealt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D
        A).run ((∅, ∅), [])}[
      HitSeedOf prims D r] = Pr{let r ← (simulateQ (loggedWorld prims D)
        (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A)).run ((∅, ∅), [])}[
      ∃ q ∈ r.2.2, ∃ (i : C.Party) (keys : Tsig.Keys C) (T : C.Term) (x : Tsig.Point), i ∉ D.1 ∧
        r.1.2.2.2.2 i = some keys ∧ i ∈ C.holders T ∧ ¬ KnownTo D.1 T ∧
          q = prims.prfCell (keys.seed T) x] := by
    rw [← e₁, prEvent_map]
    rfl
  rw [h₁, ← e₂, prEvent_map]
  refine ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_mono_of_support _ _ _ fun z hz hit => ?_)
  exact cellHitOf_of_hit prims K circuits settings runLimit _ D A z hz hit

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare

