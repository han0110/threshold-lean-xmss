module

public import ThresholdLeanXmssDkg.Proofs.World
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckSound
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckSplit
public import ThresholdLeanXmssDkg.Proofs.SeedGen.StreamWorld

/-!
# The soundness event of the batch check

The bad event of the batch check is that an honest operator accepts the check of a batch with a
wrong tuple, in the world `streamWorld`.
`BatchCheckSound` states its bound.
The file also counts the calls of `H` by class and gives the sound induction of the check.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The game -/

/-- The context of operator `i` in a ceremony with the keys `keys i` and the PRSS keys `prss i`. -/
def batchCheckContext (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C)
    (i : C.Party) : Context C :=
  ⟨i, keys i, prss i⟩

/-- The real check of the tuples `x` of one batch on the network, with the adversary `net` from the
state `st`.
Each honest operator starts the check at the label `L` and the tag `tg`, with the values of its
tuples as its running values. -/
def batchCheckRun (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) (net : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (counts : List ℕ)
    (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State) :
    OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option Unit)) :=
  hybridExecutePhase worldRoles D net (noFunctionality) (checkRounds counts.sum) st fun i =>
    (check prims.hash K (batchCheckContext keys prss i) (realCheckBuildingBlocks prims.hash K
        (batchCheckContext keys prss i)) (x i)).run'
      ⟨filledHistory K i (x i), L, tg⟩

/-- A wrong tuple.
On the honest views of the tuples, a tuple has a position where `z` is not `x * y`. -/
def WrongTuple (D : C.Coalition) (x : C.Party → List (Tuple C)) : Prop :=
  ∃ m < (firstInput (fun i => if i ∈ D.1 then none else some (x i))).length,
    ∃ g < (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).count,
      shareValue (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).z g -
        shareValue (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).x g *
          shareValue (tupleAt (fun i => if i ∈ D.1 then none else some (x i)) m).y g ≠ 0

/-! ## The premises -/

/-- The premises on the hash cache at the start of the check are `SoundCache L cache seen keys`
and `DigestSaltsCovered prims cache salts`.
Also the history and digest cells of the cache are at most `split`, with no two equal outputs. -/
def BatchCheckCache (prims : Primitives hs C) (L : ℕ) (cache : hs.QueryCache) (seen : Finset ι)
    (keys : Finset Seed)
    (salts : Finset (List Bit)) (split : ℕ) : Prop :=
  SoundCache prims L cache seen keys ∧ DigestSaltsCovered prims cache salts ∧
    SplitCacheBound (splitRegionCache prims SplitHashDomain cache) split ∧
    ¬ CacheHasCollision (splitRegionCache prims SplitHashDomain cache)

/-- The hidden streams of the honest keys are fresh from label `L`.
For each honest operator and each hidden term that it holds or hidden pair that it is in, the
cache of the hidden streams has no cell of its key at a label from `L`. -/
def StreamsFresh (D : C.Coalition) (L : ℕ) (prss : C.Party → PrssKeys C)
    (hidden : HiddenCache C) : Prop :=
  ∀ i, i ∉ D.1 → ∀ ρ, L ≤ ρ → ∀ idx position : ℕ,
    (∀ T, i ∈ C.holders T → Hidden D (.term T) →
      hidden ((.term T, (prss i).term T), ρ, idx, position) = none) ∧
    ∀ j (h : j ≠ i), Hidden D (.pair (C.pairOf i j (Ne.symm h))) →
      hidden ((.pair (C.pairOf i j (Ne.symm h)), (prss i).pair j), ρ, idx, position) = none

/-- The honest operators agree on the PRSS keys.
Two honest holders of a term hold one key of it, and the two ends of an honest pair hold one key
of it. -/
def PrssKeysAgree (D : C.Coalition) (prss : C.Party → PrssKeys C) : Prop :=
  (∀ T i j, i ∉ D.1 → j ∉ D.1 → i ∈ C.holders T → j ∈ C.holders T → (prss i).term T =
      (prss j).term T) ∧
    ∀ i j, i ∉ D.1 → j ∉ D.1 → i ≠ j → (prss i).pair j = (prss j).pair i

/-- The error of the hiding of the salted digests in the step from the real check on drawn values to
the check in the hybrid model, with `salts` cached digest salts and no call after the check. -/
def batchCheckDigestError (C : Committee) (step salts count : ℕ) : ℝ :=
  ((C.terms.length * (salts + 4 * checkRounds count * step +
      (C.n + 1) * C.terms.length) : ℕ) : ℝ) / 2 ^ 256

/-- The error of the case with agreeing copies. `seen` counts the cached inputs that the check
charges, `keys` the earlier expansion keys, and `step` the calls of each adversary round.
The first two terms are the soundness of GS20, Lemmas 8 to 10, with the coin-key collisions. -/
def batchCheckSoundError (C : Committee) (count step seen keys salts : ℕ) : ℝ :=
  checkErrorOf (E := E) (coins count) (halvings count) (seen + checkRounds count * step) +
    soundHashError count (seen + checkRounds count * step + keys) +
    batchCheckDigestError C step salts count

omit [DecidableEq E] in
/-- The errors of the `halvings count + 2` coins of the soundness of the library, `soundError` of
`Proofs/CheckSound.lean` with `keys` earlier expansion keys and the `halvings count + 2` keys of
the check, are the first two terms of `batchCheckSoundError`. -/
theorem batchCheckSoundError_sum [SampleableType E] (K : Constants C E) (count q keys : ℕ) :
    soundError E q (keys + (halvings count + 2)) (coins count) +
      (halvings count + 1 : ℕ) * soundError E q (keys + (halvings count + 2)) 2 =
    ENNReal.ofReal (checkErrorOf (E := E) (coins count) (halvings count) q + soundHashError count
        (q + keys)) := by
  have hnonneg := add_nonneg (checkErrorOf_nonneg K (coins count) (halvings count) q)
    (soundHashError_nonneg count (q + keys))
  apply (ENNReal.toReal_eq_toReal_iff' (by
    exact ENNReal.add_ne_top.mpr ⟨soundError_ne_top K _ _ _, ENNReal.mul_ne_top (by simp)
        (soundError_ne_top K _ _ _)⟩)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add (soundError_ne_top K _ _ _) (ENNReal.mul_ne_top (by simp)
      (soundError_ne_top K _ _ _)),
    ENNReal.toReal_mul, soundError_toReal K, soundError_toReal K, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnonneg]
  unfold checkErrorOf soundHashError
  push_cast
  ring

/-! ## The claims -/

variable (prims : Primitives hs C)

/-- The outputs of `batchCheckRun` in `streamWorld`, from the hash cache `cache` and the cache
`hidden` of the hidden streams. -/
def batchCheckOutputs (K : Constants C E) (D : C.Coalition) (net : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (counts : List ℕ)
    (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State) (cache : hs.QueryCache)
    (hidden : HiddenCache C) : ProbComp (net.State × (C.Party → Option Unit)) :=
  StateT.run' (simulateQ (streamWorld prims D) (batchCheckRun prims K D net keys prss counts x L tg st))
      (cache, hidden)

variable (K : Constants C E)

/-- The soundness of the batch check in the case where the honest copies of the tuples agree. -/
def BatchCheckSound : Prop :=
  ∀ (D : C.Coalition) (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (step : ℕ),
    (∀ st sent, IsQueryBoundP (net.round st sent) prims.Counted step) →
    ∀ (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (counts : List ℕ)
      (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State) (cache : hs.QueryCache)
      (hidden : HiddenCache C) (seen : Finset ι) (expansionKeys : Finset Seed)
      (salts : Finset (List Bit)) (split : ℕ),
      TupleInputs K counts D x → WrongTuple D x →
      MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i)) →
      PrssKeysAgree D prss → StreamsFresh D L prss hidden →
      BatchCheckCache prims L cache seen expansionKeys salts split →
      (Pr{let out ← batchCheckOutputs prims K D net keys prss counts x L tg st cache hidden}[∃ i, i
          ∉ D.1 ∧
          out.2 i = some ()]).toReal ≤
        batchCheckSoundError (E := E) C counts.sum step seen.card expansionKeys.card salts.card

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

/-! ## The classes -/

/-- A class of the domains of `H` and `PRG`. -/
inductive HashClass
  /-- The commitments, the derived keys and the echo hashes of the seed generation. -/
  | seedGen
  /-- The commitments, the derived keys and the echo hashes of a PRSS setup. -/
  | prssSetup
  /-- The stream keys and the calls of `PRG`. -/
  | stream
  /-- The running hashes and the salted digests of the check. -/
  | digest
  /-- The coin keys and the expanded values of the challenges of the check. -/
  | challenge
  /-- The copy hashes of `OpenRep`. -/
  | copy
  /-- The domains that the signing also uses, namely `Th` off the inputs of the MPC, the PRF and the
  masks. -/
  | signing
  /-- The votes after the seed generation and after each run of a tree. -/
  | vote
  deriving DecidableEq

/-- The class of the domains of a setup in `phase`. -/
def phaseClass : Phase → HashClass
  | .seedGen => .seedGen
  | .prss => .prssSetup

/-- The class of a setup input of `H`. -/
def queryClass {C : Committee} : SetupQuery C → HashClass
  | .commit phase .. => phaseClass phase
  | .derive phase .. => phaseClass phase
  | .sharedKeys phase _ => phaseClass phase
  | .copy _ => .copy
  | .history _ => .digest
  | .digest .. => .digest
  | .streamKey _ => .stream
  | .coinKey .. => .challenge
  | .expand .. => .challenge
  | .voteSeed .. => .vote
  | .voteTop .. => .vote
  | .voteBottom .. => .vote

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- A cell of `H` in class `c`.
A setup cell has the class of its input; each other cell off the table of `Th` is a signing cell. -/
def CellInClass (c : HashClass) (t : ι) : Prop :=
  (∃ q, prims.setupCell q = t ∧ queryClass q = c) ∨
    ((∀ q, prims.setupCell q ≠ t) ∧ (prims.fixed t).isNone ∧ c = .signing)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem cellInClass_setupCell (c : HashClass) (q : SetupQuery C) :
    CellInClass prims c (prims.setupCell q) ↔ queryClass q = c := by
  constructor
  · rintro (⟨q', hq', hc⟩ | ⟨hn, _, _⟩)
    · rwa [prims.setupCell_injective hq'] at hc
    · exact absurd rfl (hn q)
  · exact fun h => Or.inl ⟨q, rfl, h⟩

/-- A call of a local computation in class `c`.
Private sampling and `Th` on an input of the MPC are in no class. -/
def InClass (c : HashClass) : (LocalSpec hs C).Domain → Prop
  | .inl _ => False
  | .inr (.inl t) => CellInClass prims c t
  | .inr (.inr _) => c = .stream

/-- A call of the adversary on the network in class `c`, namely a hash call in class `c`. -/
def NetInClass (c : HashClass) : (unifSpec + hs).Domain → Prop
  | .inl _ => False
  | .inr t => CellInClass prims c t

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call in a class costs one in `ownCost`. -/
theorem one_le_ownCost {c : HashClass} {t : (unifSpec + hs).Domain} (h : NetInClass prims c t) :
    1 ≤ ownCost (hs := hs) t := by
  rcases t with _ | _
  · exact h.elim
  · exact le_rfl

/-- A call of `forge` in class `c`, namely a hash call in class `c`. -/
def ForgeInClass {σ : Type} (c : HashClass) : ((unifSpec + hs) +
    (Tsig.OperatorSpec C + StateSpec σ)).Domain → Prop
  | .inl t => NetInClass prims c t
  | .inr _ => False

/-! ## A cost bound gives a count -/

/-- A cost bound gives a count of the calls of `p` when each call of `p` costs at least one. -/
theorem isQueryBoundP_of_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {cost : ι → ℕ} {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (h : QueryCostAtMost oa cost n) (hp : ∀ t, p t → 1 ≤ cost t) : IsQueryBoundP oa p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [QueryCostAtMost, isQueryBound_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun u => (ih u (h.2 u)).mono ?_⟩
    · by_cases ht : p t
      · have := hp t ht
        exact Or.inr (by omega)
      · exact Or.inl ht
    · by_cases ht : p t
      · have := hp t ht
        simp only [ht, ite_true]
        omega
      · simp only [ht, ite_false]
        omega

/-! ## The calls of a run of the world -/

/-- An honest call in class `c`, namely a call on the free copy. -/
def HonestIn (c : HashClass) : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inr t => InClass prims c t
  | _ => False

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The budget of an adversary in each class, in the form of `DkgTsigBounded`.
In class `c`, its start makes at most `start` calls, each round at most `step`, and `forge` at
most `forge` on every path.
For the most rounds of a game, the sum is at most `own c`. -/
def DkgTsigClassBounded (A : Adversary hs C E) (own : HashClass → ℕ) : Prop :=
  ∀ c, ∃ start step forge : ℕ, start + gameRounds circuits settings runLimit * step + forge ≤
      own c ∧
    IsQueryBoundP A.net.start (NetInClass prims c) start ∧
    (∀ state sent, IsQueryBoundP (A.net.round state sent) (NetInClass prims c) step) ∧
    (∀ out, IsQueryBoundP (A.forge out) (ForgeInClass prims c) forge)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity Finset
open scoped ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable inhabitedField

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] [SampleableType E] (prims : Primitives hs C)

omit [Fintype E] [DecidableEq E] [SampleableType E] in
/-- A wrong tuple has a position, so the batch has at least one position. -/
theorem wrongTuple_sum_ne_zero (K : Constants C E) {counts : List ℕ} {D : C.Coalition}
    {x : C.Party → List (Tuple C)} (hx : TupleInputs K counts D x) (hwrong : WrongTuple D x) :
    counts.sum ≠ 0 := by
  obtain ⟨m, hm, g, hg, _⟩ := hwrong
  rw [firstInput_length K hx] at hm
  rw [tupleAt_count K hx m, List.getD_eq_getElem _ _ hm] at hg
  have hle := List.le_sum_of_mem (List.getElem_mem hm)
  omega

/-- The sound induction of the check from the label `L`, the tag `tg` and a start cache with the
earlier coin key inputs `seen` and the earlier expansion keys `keys`. -/
def CheckSoundFrom (prims : Primitives hs C) (K : Constants C E) : Prop :=
  ∀ (counts : List ℕ) (D : C.Coalition) (A : CheckAdversary (RoSpec hs C) C E)
    (x : C.Party → List (Tuple C)) (step q L tg : ℕ) (st : A.State)
    (cache : hs.QueryCache) (seen : Finset ι) (keys : Finset Seed),
    TupleInputs K counts D x →
    (∀ state sent, IsQueryBoundP (A.round state sent) prims.Counted step) →
    (∀ state l, IsQueryBoundP (A.answer state l) prims.Counted step) →
    SoundCache prims L cache seen keys → seen.card + checkRounds counts.sum * step ≤ q →
    MultVerifyAgree D (fun i => if i ∈ D.1 then none else some (x i)) →
    WrongTuple D x →
    Pr{let out ←
      (simulateQ (prims.localAnswer)
        (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) (checkRounds counts.sum) st
          (fun i => (startProg prims K counts.sum (liftedPart (x i) (·.x)) (liftedPart (x i) (·.y))
            (liftedPart (x i) (·.z)) i).run' ⟨filledHistory K i (x i), L, tg⟩))).run' cache}[∃ i,
        i ∉ D.1 ∧ out.2 i = some ()] ≤
      ENNReal.ofReal (checkErrorOf (E := E) (coins counts.sum) (halvings counts.sum) q +
        soundHashError counts.sum (q + keys.card))

/-- The sound induction of the check holds from each label, tag and start cache with earlier keys.
The key budget is `keys.card + (halvings + 2)`, and the wrong tuple gives the positive count. -/
theorem checkSoundFrom (prims : Primitives hs C) (K : Constants C E) : CheckSoundFrom prims K := by
  intro counts D A x step q L tg st cache seen keys hx hr ha hc hb hagree hwrong
  have hpos := wrongTuple_sum_ne_zero K hx hwrong
  let H := keys.card + (halvings counts.sum + 2)
  let F := 1 + 2 * (sliceBits + halvingSteps (sliceWidth counts.sum)) + 6
  let rs : C.Party → RunState C := fun i => ⟨filledHistory K i (x i), L, tg⟩
  let g : C.Party → List E → RunM (RoSpec hs C) C E (CheckSpec C E) Unit := fun i τ => do
    StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
    sliceProg prims K τ counts.sum sliceBits 0 (fun T k => wordWeightOf K τ counts.sum k * liftedPart
        (x i) (·.x) T k)
      (liftedPart (x i) (·.y)) (conv K (localContext i) (claimOf K τ counts.sum (liftedPart (x i)
          (·.z))) 0) i
  let bad := soundInitialBad K D counts.sum (fun i => liftedPart (x i) (·.x))
    (fun i => liftedPart (x i) (·.y)) (fun i => liftedPart (x i) (·.z))
  have hF : checkRounds counts.sum = F + 1 := by unfold F checkRounds halvings; omega
  rw [hF]
  change Pr{let out ← (simulateQ (prims.localAnswer)
    (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) (F + 1) st
      (fun i => ((coinKey prims.hash K (hybridCheckBuildingBlocks prims.hash K i) >>= fun key => expand prims.hash K key
          (coins counts.sum)) >>= g i).run'
        (rs i)))).run' cache}[∃ i, i ∉ D.1 ∧ out.2 i = some ()] ≤ _
  apply le_trans (sound_start_phase prims K D A F step (coins counts.sum) ha st rs tg L
    (fun i hi => ⟨rfl, rfl⟩) g cache seen keys hc bad
    ((coins counts.sum : ℝ≥0∞) / (Fintype.card E - 2 : ℕ))
    (sound_initial_weights K counts D x hx hpos hagree hwrong)
    ((halvings counts.sum + 1 : ℕ) * soundError E q H 2) ?_) ?_
  · intro p τ key cache' seen' hc' hn' hgood
    unfold soundStartNext
    simp only [g, require_bind_run']
    by_cases hτ : ∀ b < sliceBits, τ.getD b 0 ≠ 0
    · simp only [ite_eq_left hτ]
      apply sound_sliceRest_all prims K D A τ step q H counts.sum hr ha (sliceWidth_pos hpos) hτ
        sliceBits 0 1 (by omega) p.1 (fun i => i ∈ p.2)
        (fun i => ⟨(rs i).history, (rs i).label + 1, (rs i).tag⟩) tg (L + 1)
        (fun i hi => ⟨rfl, rfl⟩)
      · exact hgood
      · exact hc'
      · simp only [checkRounds, halvings, Nat.add_mul, Nat.mul_add] at hb ⊢
        omega
      · have hk := Finset.card_insert_le key keys
        simp only [H, halvings]
        omega
    · simp only [ite_eq_right hτ, ite_self, executePhase_failure]
      simp
  · have hmono := soundError_mono (E := E) q H (coins counts.sum) seen keys (by omega) (by omega)
    calc
      _ ≤ soundError E q H (coins counts.sum) +
          (halvings counts.sum + 1 : ℕ) * soundError E q H 2 := by
        simpa only [add_assoc] using add_le_add hmono
          (le_refl ((halvings counts.sum + 1 : ℕ) * soundError E q H 2))
      _ = _ := batchCheckSoundError_sum K counts.sum q keys.card

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
