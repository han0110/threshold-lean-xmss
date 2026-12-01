module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Basics
public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Readiness

/-!
# The budget parts of the readiness at the test `RunReady`

Each start that `firstRunWith` at the test `RunReady` records as not ready fails a budget part.
The module bounds the four budget parts at such a start and three of them at the end of the
game.
The bounds of the split region and of the salts follow from the count of the class `digest`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace DigestBudgets

attribute [local instance] Classical.propDecidable

/-! ## The premises of the count of the classes `digest` and `copy` -/

section Premises

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C)
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem signQuiet_digest : FirstCounts.SignQuiet prims .digest := signQuiet prims (by decide)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem seedHonest_digest : FirstCounts.SeedHonest prims (E := E) .digest 0 :=
  seedHonest prims (by decide)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem treeHonest_digest :
    FirstCounts.TreeHonest prims K circuits settings .digest fun tree => treeBatches settings tree *
        termHashes C :=
  treeHonest prims K circuits settings (Or.inl rfl)
end Premises

end DigestBudgets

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

namespace Ready

/-! ## The invariant of readiness -/

section Game

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)
  (budget : StartBudget)

attribute [local irreducible] streamTreeRun wrongOutput

theorem firstTreeRun_keeps (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) :
    Keeps (Inv prims budget D) (firstTreeRunWith prims K circuits settings D net
        (RunReady prims budget D) tree) := by
  intro s world hs z hz
  unfold firstTreeRunWith at hz
  simp only [firstTreeRunOf, inStream, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      bind_assoc, StateT.run_set, StateT.run_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨hlive, hunready⟩ := hs
  have hvote : x.2 ≤ y.2 := simulateQ_le prims D _ x.2 y hy
  have hgrow : world ≤ y.2 :=
    le_trans (streamTreeRun_le prims K circuits settings D net tree s.real world x hx) hvote
  have hkeys : (fun j => ((s.real.operators j).keep (committed y.1.2 x.1.1.2 j) tree).keys) =
      fun j => (s.real.operators j).keys :=
    funext fun j => keep_keys _ _ _
  refine ⟨fun hn => ?_, fun tree' index w hw => ?_⟩
  · obtain ⟨hn₁, hn₂⟩ := orElse_eq_none hn
    obtain ⟨hfirst, -⟩ := orElse_eq_none hn₁
    have hbad : x.1.2 = false := by
      by_contra hb
      simp [hb] at hn₂
    obtain ⟨hseeds, htop⟩ := hlive hfirst
    refine ⟨?_, fun i hi held hheld => ?_⟩
    · change seedsDiffer D (fun j => ((s.real.operators j).keep
        (committed y.1.2 x.1.1.2 j) tree).keys) = false
      rw [hkeys]
      exact hseeds
    · change ((s.real.operators i).keep (committed y.1.2 x.1.1.2 i) tree).top = some held at hheld
      change ∃ w z, z ∈ support (freeRun prims D (refTop prims D
          fun j => ((s.real.operators j).keep (committed y.1.2 x.1.1.2 j) tree).keys) w) ∧
          held = ⟨z.1.2, z.1.1.root⟩ ∧ z.2 ≤ y.2
      rw [hkeys]
      have old : (s.real.operators i).top = some held →
          ∃ w z, z ∈ support (freeRun prims D (refTop prims D fun j => (s.real.operators j).keys)
            w) ∧ held = ⟨z.1.2, z.1.1.root⟩ ∧ z.2 ≤ y.2 := fun h => by
        obtain ⟨w₀, z₀, hz₀, hz₀1, hz₀2⟩ := htop i hi held h
        exact ⟨w₀, z₀, hz₀, hz₀1, le_trans hz₀2 hgrow⟩
      cases tree with
      | bottom b => exact old hheld
      | top =>
        cases hold : (s.real.operators i).top with
        | some t =>
          simp only [OperatorState.keep, hold, Ready.some_orElse] at hheld
          exact old (hold.trans hheld)
        | none =>
          simp only [OperatorState.keep, hold, Ready.none_orElse] at hheld
          obtain ⟨w₀, z₀, hz₀, hz₀2, hz₀3⟩ := streamTreeRun_top prims K circuits settings D net
              s.real world x hx
          rcases hout : committed y.1.2 x.1.1.2 i with _ | (⟨t, leaves⟩ | b)
          · simp [hout] at hheld
          · simp only [hout, Option.some.injEq] at hheld
            have hx' : x.1.1.2 i = some (.top t leaves) := Vote.committed_eq_some hout
            have heq := hz₀3 hbad i hi (by rw [hx']; rfl)
            rw [hx', Option.some.injEq, TreeOutput.top.injEq] at heq
            refine ⟨w₀, z₀, hz₀, ?_, le_trans (le_of_eq hz₀2) hvote⟩
            rw [← hheld, heq.1, heq.2]
          · simp [hout] at hheld
  · cases hfirst : s.first with
    | some v =>
      simp only [hfirst, Ready.some_orElse] at hw
      obtain ⟨hfail, hw'⟩ := hunready tree' index w (hfirst.trans hw)
      exact ⟨hfail, le_trans hw' hgrow⟩
    | none =>
      simp only [hfirst, Ready.none_orElse] at hw
      by_cases hready : RunReady prims budget D s.real world
      · simp only [hready, ite_true, Ready.none_orElse] at hw
        split_ifs at hw
        simp at hw
      · simp only [hready, ite_false, Ready.some_orElse] at hw
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
        exact ⟨fun hbudget => hready (runReady_of_live prims budget D s.real world
            (hlive hfirst) hbudget), hgrow⟩

theorem firstTreeRuns_keeps (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (tree : Tree) :
    ∀ count, Keeps (Inv prims budget D) (firstTreeRunsWith prims K circuits settings runLimit D net
        (RunReady prims budget D) tree count)
  | 0 => keeps_pure _
  | count + 1 => by
    unfold firstTreeRunsWith firstTreeRunsOf
    refine keeps_get_bind fun s => ?_
    split_ifs
    · exact keeps_bind (firstTreeRun_keeps prims K circuits settings budget D net tree) fun _ =>
        firstTreeRuns_keeps D net tree count
    · exact keeps_pure _

theorem firstTreeRequest_keeps (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    Keeps (Inv prims budget D) (firstTreeRequestWith prims K circuits settings runLimit D net
        (RunReady prims budget D) b) := by
  unfold firstTreeRequestWith firstTreeRequestOf
  refine keeps_bind (firstTreeRuns_keeps prims K circuits settings runLimit budget D net _ 1)
    fun _ => keeps_get_bind fun s => ?_
  split
  · exact keeps_bind (inStream_keeps prims budget D _) fun _ => keeps_pure _
  · exact keeps_pure _

theorem firstOracles_keeps (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (request : Tsig.Request C) :
    Keeps (Inv prims budget D) (firstOraclesWith prims K circuits settings runLimit D A
        (RunReady prims budget D) request) := by
  rcases request with i | b | ⟨i, J, leafIndex, message⟩ | ⟨i, J, leafIndex, message, parts⟩
  · exact keeps_pure _
  · exact firstTreeRequest_keeps prims K circuits settings runLimit budget D A.net b
  · exact firstSignRequest_keeps prims budget D i leafIndex _
  · exact firstSignRequest_keeps prims budget D i leafIndex _

theorem firstSigning_keeps (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    Keeps (Inv prims budget D) (firstSigningWith prims K circuits settings runLimit D A
        (RunReady prims budget D)) := by
  unfold firstSigningWith firstSigningOf
  refine keeps_get_bind fun s => ?_
  split
  · exact keeps_pure _
  · refine keeps_bind (keeps_simulateQ _ (fun t => ?_) _) fun _ => keeps_pure _
    rcases t with t | request | _ | state
    · exact inStream_keeps prims budget D _
    · exact firstOracles_keeps prims K circuits settings runLimit budget D A request
    · change Keeps _ ((fun s : FirstState hs C A.net.State => s.real.adversary) <$> get)
      rw [map_eq_bind_pure_comp]
      exact keeps_bind keeps_get fun _ => keeps_pure _
    · exact keeps_modify _ fun s w hs => hs

/-- Each start that `firstRunWith` records as not ready fails a budget part, and its world is
below the final world. -/
theorem firstRun_unreadyFails (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) :
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A
        (RunReady prims budget D)), UnreadyFails prims budget r.1.first r.2 := by
  intro r hr
  unfold firstRunWith firstRunOf at hr
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, mem_support_bind_iff, pure_bind,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨y, -, t, -, x, hx, rfl⟩ := hr
  rcases y with ⟨⟨state, keys⟩, world⟩
  have hstart : Inv prims budget D (⟨seedState D t.1.1 keys t.1.2,
      if (seedState D t.1.1 keys t.1.2).flag then some (.seeds, world) else none⟩ :
        FirstState hs C A.net.State) t.2 := by
    refine ⟨fun hn => ⟨?_, fun i _ held hheld => ?_⟩, fun tree index w hw => ?_⟩
    · have hflag : (seedState D t.1.1 keys t.1.2).flag = false := by
        by_contra hflag
        simp [hflag] at hn
      cases hok : t.1.2
      · simp [seedState, committed, seedsDiffer]
      · simp only [seedState, committed, hok, Bool.or_eq_false_iff] at hflag ⊢
        exact hflag.1
    · simp [seedState] at hheld
    · split_ifs at hw
      simp at hw
  exact (keeps_bind (firstTreeRuns_keeps prims K circuits settings runLimit budget D A.net .top
      runLimit)
    (fun _ => firstSigning_keeps prims K circuits settings runLimit budget D A) _ t.2 hstart x
    (by rw [StateT.run_bind, StateT.run_bind, mem_support_bind_iff]; exact hx)).2

end Game

/-! ## The budget parts -/

section Hop

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The split region at a start that `firstRunWith` records as not ready, with no global event, has
at most `splitBudget` cells. -/
def SplitAtUnready : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
        SplitCacheBound (splitRegionCache prims SplitHashDomain w.1)
            (startBudget circuits settings runLimit C q).split

/-- The coin keys and the expansions at a start that `firstRunWith` records as not ready, with no
global event, have the ledger `SoundCache` with at most `q + gameCoinKeys` charged inputs and
`gameCoinKeys` expansion keys. -/
def SoundAtUnready : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
        ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 w.1 seen keys ∧
          seen.card ≤ (startBudget circuits settings runLimit C q).coins ∧
          keys.card ≤ (startBudget circuits settings runLimit C q).keys

/-- The digests at a start that `firstRunWith` records as not ready, with no global event, have at
most `splitBudget` salts. -/
def SaltsAtUnready : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
        ∃ salts : Finset (List Bit), DigestSaltsCovered prims w.1 salts ∧
          salts.card ≤ (startBudget circuits settings runLimit C q).salts

/-- The hidden streams at a start that `firstRunWith` records as not ready, with no global event,
have at most `gameSetups` keys under each name. -/
def HiddenAtUnready : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∀ tree index w, r.1.first = some (.unready tree index, w) → ¬ GlobalEvent prims w →
        HiddenKeyBound w.2 (startBudget circuits settings runLimit C q).hiddenKeys

omit [Field E] [Algebra Bit E] in
theorem cell_ne_none_of_le {κ : Type} {spec : OracleSpec κ} {c c' : spec.QueryCache}
    (hle : c ≤ c') {x : κ} (h : c x ≠ none) :
    c' x ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  rw [hle hv]
  simp

/-- The split region at the end of `firstRunWith` has at most `splitBudget` cells. -/
def SplitAtEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      SplitCacheBound (splitRegionCache prims SplitHashDomain r.2.1)
          (startBudget circuits settings runLimit C q).split

/-- The coin keys and the expansions at the end of `firstRunWith` have the ledger `SoundCache` with
at most `q + gameCoinKeys` charged inputs and `gameCoinKeys` expansion keys. -/
def SoundAtEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∃ (seen : Finset ι) (keys : Finset Seed), SoundCache prims 0 r.2.1 seen keys ∧
        seen.card ≤ (startBudget circuits settings runLimit C q).coins ∧
        keys.card ≤ (startBudget circuits settings runLimit C q).keys

/-- The digests at the end of `firstRunWith` have at most `splitBudget` salts. -/
def SaltsAtEnd : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ r ∈ support (firstRunWith prims K circuits settings runLimit D A.liftStreams
        (RunReady prims (startBudget circuits settings runLimit C q) D)),
      ∃ salts : Finset (List Bit), DigestSaltsCovered prims r.2.1 salts ∧
        salts.card ≤ (startBudget circuits settings runLimit C q).salts

theorem splitAtUnready_of_end (h : SplitAtEnd prims K circuits settings runLimit) :
    SplitAtUnready prims K circuits settings runLimit := by
  intro D A q bounded r hr tree index w hw _
  have hle := (firstRun_unreadyFails prims K circuits settings runLimit _ D A.liftStreams r hr tree index w
      hw).2
  obtain ⟨S, hS, hcover⟩ := h D A q bounded r hr
  refine ⟨S, hS, fun x hx => hcover x ?_⟩
  simp only [splitRegionCache, QueryCache.ofFn_apply] at hx ⊢
  split_ifs at hx ⊢
  · exact cell_ne_none_of_le hle.1 hx
  · exact hx

theorem soundAtUnready_of_end (h : SoundAtEnd prims K circuits settings runLimit) :
    SoundAtUnready prims K circuits settings runLimit := by
  intro D A q bounded r hr tree index w hw _
  have hle := (firstRun_unreadyFails prims K circuits settings runLimit _ D A.liftStreams r hr tree index w
      hw).2
  obtain ⟨seen, keys, ⟨hcoin, hexpand⟩, hseen, hkeys⟩ := h D A q bounded r hr
  exact ⟨seen, keys, ⟨fun tag label bits hL hx => hcoin tag label bits hL
      (cell_ne_none_of_le hle.1 hx),
    fun key idx hx => hexpand key idx (cell_ne_none_of_le hle.1 hx)⟩, hseen, hkeys⟩

theorem saltsAtUnready_of_end (h : SaltsAtEnd prims K circuits settings runLimit) :
    SaltsAtUnready prims K circuits settings runLimit := by
  intro D A q bounded r hr tree index w hw _
  have hle := (firstRun_unreadyFails prims K circuits settings runLimit _ D A.liftStreams r hr tree index w
      hw).2
  obtain ⟨salts, hcover, hcard⟩ := h D A q bounded r hr
  exact ⟨salts, fun salt x hx => hcover salt x (cell_ne_none_of_le hle.1 hx), hcard⟩

end Hop

end Ready

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace FirstCounts

attribute [local instance] Classical.propDecidable

/-! ## The cells of a class -/

section Cells

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A cell of class `digest` is a cell of a running hash or of a salted digest. -/
theorem cellIn_digest_iff (t : ι) :
    GameCount.CellIn prims .digest t ↔ SplitCell prims SplitHashDomain t := by
  have hq : ∀ q : SetupQuery C, queryClass q = .digest ↔ SplitHashDomain q := by
    have hp : ∀ phase : Phase, phaseClass phase ≠ .digest := by
      intro phase
      cases phase <;> simp [phaseClass]
    intro q
    cases q <;> simp [queryClass, SplitHashDomain, hp]
  show CellInClass prims _ _ ↔ _
  constructor
  · rintro (⟨q, rfl, hc⟩ | ⟨-, -, h⟩)
    · exact ⟨q, (hq q).1 hc, rfl⟩
    · cases h
  · rintro ⟨q, hP, rfl⟩
    exact Or.inl ⟨q, rfl, (hq q).2 hP⟩

/-- The salt of the cell of a salted digest, and the empty salt for each other cell. -/
def saltOf (t : ι) : List Bit :=
  if h : ∃ salt x, prims.setupCell (.digest salt x) = t then h.choose else []

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem saltOf_digest (salt : List Bit) (x : Seed) : saltOf prims (prims.setupCell (.digest salt x)) = salt := by
  have h : ∃ salt' x', prims.setupCell (.digest salt' x') = prims.setupCell (.digest salt x) :=
    ⟨salt, x, rfl⟩
  unfold saltOf
  split
  · rename_i h'
    obtain ⟨x', hx'⟩ := h'.choose_spec
    have heq := prims.setupCell_injective hx'
    simp only [SetupQuery.digest.injEq] at heq
    exact heq.1
  · exact absurd h ‹_›

end Cells

/-! ## The count and its consumers -/

section Count

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-- The split region at the end of `firstRunWith` has at most `splitBudget` cells. -/
theorem splitAtEnd_of_count
    (h : FirstCount prims K circuits settings runLimit .digest
        (gameBatches settings runLimit * termHashes C)) :
    Ready.SplitAtEnd prims K circuits settings runLimit := by
  intro D A q bounded r hr
  obtain ⟨cells, hcard, hcover⟩ :=
    h D A _ _ (dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded) r hr
  refine ⟨cells, hcard, fun x hx => ?_⟩
  simp only [splitRegionCache, QueryCache.ofFn_apply] at hx
  split_ifs at hx with hd
  · exact hcover x ((cellIn_digest_iff prims x).2 hd) hx
  · exact absurd rfl hx

/-- The digests at the end of `firstRunWith` have at most `splitBudget` salts. -/
theorem saltsAtEnd_of_count
    (h : FirstCount prims K circuits settings runLimit .digest
        (gameBatches settings runLimit * termHashes C)) :
    Ready.SaltsAtEnd prims K circuits settings runLimit := by
  intro D A q bounded r hr
  obtain ⟨cells, hcard, hcover⟩ :=
    h D A _ _ (dkgTsigHashBounded_classBounded prims circuits settings runLimit bounded) r hr
  refine ⟨cells.image (saltOf prims), fun salt x hx => ?_, Finset.card_image_le.trans hcard⟩
  refine Finset.mem_image.2 ⟨prims.setupCell (.digest salt x), hcover _ ?_ hx,
    saltOf_digest prims salt x⟩
  exact (cellIn_digest_iff prims _).2 ⟨.digest salt x, trivial, rfl⟩

/-- The count of class `digest` with the honest bound `gameBatches * termHashes C`. -/
theorem firstCount_digest (hseed : SeedHonest prims (E := E) .digest 0)
    (htree : TreeHonest prims K circuits settings .digest fun tree => treeBatches settings tree *
        termHashes C)
    (hsign : SignQuiet prims .digest) :
    FirstCount prims K circuits settings runLimit .digest (gameBatches settings runLimit *
        termHashes C) := by
  have h := firstCount_of prims K circuits settings runLimit .digest (by decide)
      (by decide) 0 _ hseed htree hsign
  have e : 0 + runLimit * (treeBatches settings .top * termHashes C +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), treeBatches settings (.bottom b) * termHashes C) =
        gameBatches settings runLimit * termHashes C := by
    simp only [gameBatches, ← Finset.sum_mul]
    ring
  rwa [e] at h

/-- `Ready.SplitAtEnd` from the honest calls of class `digest`. -/
theorem splitAtEnd_of_premises (hseed : SeedHonest prims (E := E) .digest 0)
    (htree : TreeHonest prims K circuits settings .digest fun tree => treeBatches settings tree *
        termHashes C)
    (hsign : SignQuiet prims .digest) : Ready.SplitAtEnd prims K circuits settings runLimit :=
  splitAtEnd_of_count prims K circuits settings runLimit
    (firstCount_digest prims K circuits settings runLimit hseed htree hsign)

/-- `Ready.SaltsAtEnd` from the honest calls of class `digest`. -/
theorem saltsAtEnd_of_premises (hseed : SeedHonest prims (E := E) .digest 0)
    (htree : TreeHonest prims K circuits settings .digest fun tree => treeBatches settings tree *
        termHashes C)
    (hsign : SignQuiet prims .digest) : Ready.SaltsAtEnd prims K circuits settings runLimit :=
  saltsAtEnd_of_count prims K circuits settings runLimit
    (firstCount_digest prims K circuits settings runLimit hseed htree hsign)

end Count

end FirstCounts

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
