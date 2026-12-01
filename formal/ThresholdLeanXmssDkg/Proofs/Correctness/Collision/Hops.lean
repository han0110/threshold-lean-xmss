module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.Birthday
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.SetupBudgets

/-!
# The four collision hops of the game

This module proves `BlockCollisionHop` at the echo hashes, the derived keys, the copy hashes and
the history and digest cells, with `echoError`, `reuseError`, `copyError` and `splitError`.
Each hop is `Collision.firstCollisionOf_le` with the honest budget of its domain.
The instances at `streamTreeRun` give `CollisionHopW`.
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
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (prims : Primitives hs C)

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- A bound over `2^257` is at most the same bound over `2^256`. -/
theorem Collision.div_two_pow_257_le (x : ℝ) (hx : 0 ≤ x) : x / 2 ^ 257 ≤ x / 2 ^ 256 :=
  div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A setup cell off the domain `P` adds no cell of `P`. -/
theorem Collision.not_counted_setup (P : SetupQuery C → Prop) (q : SetupQuery C) (hq : ¬ P q) :
    ¬ SplitRegionCounted prims P (.inr (.inl (prims.setupCell q))) := by
  rintro ⟨t, ht, x, hx, hxt⟩
  have hfix : ¬ IsFixed prims (prims.setupCell q) := by simp [IsFixed, prims.fixed_setupCell]
  simp only [splitLocalHashInput, hfix, ↓reduceIte, Option.some.injEq] at ht
  subst ht
  rw [prims.setupCell_injective hxt] at hq
  exact hq hx

/-- The honest copy and digest prims cells of `runLimit` runs of each tree are the cells of
`gameBatches`. -/
theorem Collision.runs_termHashes :
    0 + runLimit * (treeBatches settings .top * termHashes C +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), treeBatches settings (.bottom b) * termHashes C) =
      gameBatches settings runLimit * termHashes C := by
  unfold gameBatches
  rw [← Finset.sum_mul]
  ring

/-- The collision hop of the domain `P` with the error `error` for each block run whose block keeps
the honest budgets of `P` of class `c` (`Collision.KeepsBudget`). -/
def BlockCollisionHop (c : HashClass) (P : SetupQuery C → Prop) (error : ℕ → ℝ) : Prop :=
  ∀ (prims : Primitives hs C) (D : C.Coalition) (A : Adversary hs C E) (q : ℕ)
    (ready : RealState C A.net.State → StreamState hs C → Prop),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ {β : Type} (block : Tree → RealState C A.net.State → OracleComp (WorldSpec (RoSpec hs C)) β)
      (out : β → A.net.State × (C.Party → Option TreeOutput))
          (event : StreamState hs C → β → StreamState hs C → Bool),
      Collision.KeepsBudget prims K circuits settings c P A.liftStreams.net block →
      (Pr{let r ← firstRunOf prims runLimit D A.liftStreams (blockRun prims D block out event) ready}[
          ∃ stage world, r.1.first = some (stage, world) ∧
            DomainCollision prims P world.1]).toReal ≤ error q

/-- `CollisionHopW` from the hop for each block run.
The block of `streamTreeRun` keeps the honest budgets. -/
theorem collisionHop_of_block {c : HashClass} (hc : c ≠ .signing) {P : SetupQuery C → Prop}
    (hPc : ∀ x, P x → queryClass x = c) {error : ℕ → ℝ}
    (h : BlockCollisionHop (hs := hs) K circuits settings runLimit c P error) :
    ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit P error := by
  intro prims D A q ready hA
  unfold firstCollisionWith firstProbWith firstRunWith
  rw [FirstCounts.streamTreeRun_eq_blockRun]
  exact h prims D A q ready hA _ _ _ (Collision.treeBlock_keepsBudget prims K circuits settings hc
    hPc D A.liftStreams.net)

/-- Each copy hash is in the class `copy`. -/
theorem copyDomain_class : ∀ x : SetupQuery C, CopyDomain x → queryClass x = .copy := fun x hx => by
  cases x <;> simp_all [CopyDomain, queryClass]

/-- Each history or digest prims cell is in the class `digest`. -/
theorem splitHashDomain_class : ∀ x : SetupQuery C, SplitHashDomain x → queryClass x = .digest := fun x
    hx => by
  cases x <;> simp_all [SplitHashDomain, queryClass]

/-- Each echo hash is in the class `prssSetup`. -/
theorem echoDomain_class : ∀ x : SetupQuery C, EchoDomain x → queryClass x = .prssSetup := fun x hx => by
  cases x <;> simp_all [EchoDomain, queryClass]
  rename_i ph _
  cases ph <;> simp_all [phaseClass]

/-- Each derived key is in the class `prssSetup`. -/
theorem deriveDomain_class : ∀ x : SetupQuery C, DeriveDomain x → queryClass x = .prssSetup := fun x hx
    => by
  cases x <;> simp_all [DeriveDomain, queryClass]
  rename_i ph _ _
  cases ph <;> simp_all [phaseClass]

/-- Two copy hashes collide at the world of the first record of a block run with probability at most
`copyError`. -/
theorem copyHopOf : BlockCollisionHop (hs := hs) K circuits settings runLimit .copy CopyDomain
    (copyError settings runLimit C) := by
  intro prims D A q ready hA β block out event hblock
  have hPc := copyDomain_class (C := C)
  have h := Collision.firstCollisionOf_le prims K circuits settings runLimit (c := .copy) (by decide)
      (by decide) CopyDomain hPc 0
    (fun tree => treeBatches settings tree * termHashes C)
    (Collision.honestBudget_of_class prims K circuits settings hPc 0 _ (DigestBudgets.seedHonest prims
        (by decide))
      (DigestBudgets.treeHonest prims K circuits settings (Or.inr rfl)))
    (DigestBudgets.signQuiet prims (by decide)) D A q ready hA block out event hblock
  rw [Collision.runs_termHashes] at h
  exact h.trans (Collision.div_two_pow_257_le _ (by positivity))

/-- Two copy hashes collide at the world of the first bad record with probability at most
`copyError`. -/
theorem copyHop :
    ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit CopyDomain
        (copyError settings runLimit C) :=
  collisionHop_of_block (hs := hs) K circuits settings runLimit (by decide) copyDomain_class
      (copyHopOf K circuits settings runLimit)

/-- Two history or digest prims cells collide at the world of the first record of a block run with
probability at most `splitError`. -/
theorem splitHopOf :
    BlockCollisionHop (hs := hs) K circuits settings runLimit .digest SplitHashDomain
        (splitError settings runLimit C) := by
  intro prims D A q ready hA β block out event hblock
  have hPc := splitHashDomain_class (C := C)
  have h := Collision.firstCollisionOf_le prims K circuits settings runLimit (c := .digest) (by decide)
      (by decide) SplitHashDomain
    hPc 0 (fun tree => treeBatches settings tree * termHashes C)
    (Collision.honestBudget_of_class prims K circuits settings hPc 0 _ (DigestBudgets.seedHonest prims
        (by decide))
      (DigestBudgets.treeHonest prims K circuits settings (Or.inl rfl)))
    (DigestBudgets.signQuiet prims (by decide)) D A q ready hA block out event hblock
  rw [Collision.runs_termHashes] at h
  refine h.trans (le_of_eq ?_)
  unfold splitError splitRisk splitBudget
  rw [show (2 : ℝ) ^ 257 = 2 * 2 ^ 256 from pow_succ' 2 256]
  push_cast
  ring

/-- Two history or digest prims cells collide at the world of the first bad record with probability at
most `splitError`. -/
theorem splitHop :
    ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit SplitHashDomain
        (splitError settings runLimit C) :=
  collisionHop_of_block (hs := hs) K circuits settings runLimit (by decide) splitHashDomain_class
    (splitHopOf K circuits settings runLimit)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The budget of a domain of the PRSS setups from the bound `R` of the setup of one operator.
The seed generation makes no call of the domain, and a run of `tree` makes the calls of
`treeSetups tree` setups at each of the `n` operators. -/
theorem Collision.setupBudget {P : SetupQuery C → Prop}
    (hPc : ∀ x, P x → queryClass x = .prssSetup) (R : ℕ)
    (hsetup : ∀ i, SetupBudgets.PBound (E := E) (SplitRegionCounted prims P)
      (prssSetup prims.hash i) R) :
    Collision.HonestBudget prims K circuits settings P 0 fun tree => C.n * (treeSetups tree * R) := by
  have hp : ∀ t, SplitRegionCounted prims P t → InClass prims .prssSetup t := fun t ht =>
      Collision.inClass_of_counted prims hPc ht
  refine ⟨fun D net => ?_, fun D net tree s => ?_⟩
  · have h := DigestBudgets.seedHonest prims (E := E) (c := .prssSetup) (by decide) D net
    rw [GameCount.bound_iff] at h ⊢
    exact h.of_imp fun t ht => by
      rcases t with _ | u
      · exact ht.elim
      · exact hp u ht
  · rw [GameCount.bound_iff]
    exact (SetupBudgets.treeHonestP K circuits settings prims hp R hsetup D net tree s).of_imp fun t ht
        => by
      rcases t with _ | u
      · exact ht.elim
      · exact ht

/-- The honest cells of `runLimit` runs of each tree with `R` cells for each setup of each
operator. -/
theorem Collision.runs_setups (R : ℕ) :
    0 + runLimit * (C.n * (treeSetups .top * R) +
      ∑ b : Fin (2 ^ LAYER_HEIGHT), C.n * (treeSetups (.bottom b) * R)) = gameSetups runLimit * C.n
          * R := by
  simp only [treeSetups, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold gameSetups
  ring

/-- Two echo hashes of the PRSS setups collide at the world of the first record of a block run with
probability at most `echoError`. -/
theorem echoHopOf : BlockCollisionHop (hs := hs) K circuits settings runLimit .prssSetup EchoDomain
    (echoError runLimit C) := by
  intro prims D A q ready hA β block out event hblock
  have hPc := echoDomain_class (C := C)
  have hsetup : ∀ i, SetupBudgets.PBound (E := E) (SplitRegionCounted prims EchoDomain)
      (prssSetup prims.hash i) (0 + C.parties.length * 1) := fun i =>
    SetupBudgets.prssSetup_pbound prims (fun t ht => Collision.inClass_of_counted prims hPc ht) i 0 1
      (fun j k l => Collision.not_counted_setup prims _ _ (by simp [EchoDomain]))
      (fun view => SetupBudgets.deriveKeys_zero prims i view fun kind l =>
        Collision.not_counted_setup prims _ _ (by simp [EchoDomain]))
      (fun l => SetupBudgets.setup_queryBound prims _ (.sharedKeys .prss l) _ rfl 1
        fun _ => Nat.one_pos)
  have h := Collision.firstCollisionOf_le prims K circuits settings runLimit (c := .prssSetup)
      (by decide) (by decide)
    EchoDomain hPc 0
    _ (Collision.setupBudget prims K circuits settings hPc _ hsetup) (DigestBudgets.signQuiet prims
        (by decide)) D A q ready hA
    block out event hblock
  rw [Collision.runs_setups, SetupAgree.parties_length] at h
  refine h.trans (le_of_eq ?_)
  unfold echoError
  congr 3
  ring

/-- Two echo hashes of the PRSS setups collide at the world of the first bad record with probability
at most `echoError`. -/
theorem echoHop :
    ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit EchoDomain
        (echoError runLimit C) :=
  collisionHop_of_block (hs := hs) K circuits settings runLimit (by decide) echoDomain_class
      (echoHopOf K circuits settings runLimit)

/-- Two derived keys of the PRSS setups collide at the world of the first record of a block run with
probability at most `reuseError`. -/
theorem reuseHopOf : BlockCollisionHop (hs := hs) K circuits settings runLimit .prssSetup DeriveDomain
    (reuseError runLimit C) := by
  intro prims D A q ready hA β block out event hblock
  have hPc := deriveDomain_class (C := C)
  have hsetup : ∀ i, SetupBudgets.PBound (E := E) (SplitRegionCounted prims DeriveDomain)
      (prssSetup prims.hash i) (C.terms.length + C.parties.length + C.parties.length * 0) :=
    fun i =>
    SetupBudgets.prssSetup_pbound prims (fun t ht => Collision.inClass_of_counted prims hPc ht) i _ 0
      (fun j k l => Collision.not_counted_setup prims _ _ (by simp [DeriveDomain]))
      (fun view => SetupBudgets.deriveKeys_count prims _ i view)
      (fun l => SetupBudgets.setup_queryBound prims _ (.sharedKeys .prss l) _ rfl 0
        fun h => absurd h (Collision.not_counted_setup prims _ _ (by simp [DeriveDomain])))
  have h := Collision.firstCollisionOf_le prims K circuits settings runLimit (c := .prssSetup)
      (by decide) (by decide)
    DeriveDomain hPc
    0 _ (Collision.setupBudget prims K circuits settings hPc _ hsetup) (DigestBudgets.signQuiet prims
        (by decide)) D A q ready hA
    block out event hblock
  rw [Collision.runs_setups, SetupAgree.parties_length, check_terms_length] at h
  refine h.trans (le_of_eq ?_)
  unfold reuseError termCount
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_assoc]

/-- Two derived keys of the PRSS setups collide at the world of the first bad record with
probability at most `reuseError`. -/
theorem reuseHop :
    ∀ prims : Primitives hs C, CollisionHopW prims K circuits settings runLimit DeriveDomain
        (reuseError runLimit C) :=
  collisionHop_of_block (hs := hs) K circuits settings runLimit (by decide) deriveDomain_class
    (reuseHopOf K circuits settings runLimit)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
