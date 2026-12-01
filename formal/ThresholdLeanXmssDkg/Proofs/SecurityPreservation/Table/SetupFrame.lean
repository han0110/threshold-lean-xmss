module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Games
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Partition
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.SeedTable.Partition

/-!
# The frame of the setup domains

The honest code of the signing phase on a hash of `Only P` makes only calls of `P`.
With the hash of `prims`, it makes no call of `SetupOnly`, so no setup cell of `H` and no `PRG`.
A world computation with only `WorldSafe` queries reads and writes only the cells of `s` of
`SeedPartition.merge (isSetupCell prims) s p`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash F_map_monad eval_map_monad topTree_map_monad
  bottomTree_map_monad honestSignature_map_monad signRound2With_map_monad)
open ThresholdLeanXmss.Reduction (signRound2With)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.GameCount (Only onlyVal allQueries_onlyVal)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## The honest code on a hash of `Only P` -/

section Generic

variable {κ : Type} {spec : OracleSpec κ} {C : Committee} {P : κ → Prop}

variable (H : Tsig.Hash C (Only (spec := spec) P))

theorem topTree_safe (publicParam : PublicParam) (seeds : C.Term → Seed) :
    AllQueriesSatisfy (Tsig.topTree (mapHash onlyVal H) publicParam seeds) P := by
  rw [← topTree_map_monad (m := Only (spec := spec) P) onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact allQueries_onlyVal _

end Generic

/-! ## The lanes hash of the scheme -/

section Lanes

variable {C : Committee} {m : Type → Type} [Monad m] {T : Tsig.Hash C m}
  {L : Array UInt64 → m EthLib.Cryptography.Hash.Keccak.Lanes4} (hL : LanesAgree T.lanes L)
include hL

theorem honestSignature_withLanes (dealer : Tsig.Dealer C) (e : LeafIndex) (message : Message) :
    Tsig.honestSignature { T with lanes := L } dealer e message =
      Tsig.honestSignature T dealer e message := by
  simp only [Tsig.honestSignature, bottomTree_withLanes hL, hL.otsSign_eq,
    thresholdPrf_withLanes hL, treePath_withLanes hL]

theorem signRound2With_withLanes (share : Tsig.Point → m Digest) (publicParam : PublicParam)
    (J : C.Quorum) (c : Digest) (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    signRound2With { T with lanes := L } share publicParam J c e message parts =
      signRound2With T share publicParam J c e message parts := by
  simp only [signRound2With, signCodeword_withLanes hL]

end Lanes

/-! ## The setup domains of `prims` -/

section World

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A cell of `H` of a setup input. -/
def isSetupCell (t : ι) : Bool := decide (∃ q, prims.setupCell q = t)

/-- A local call in a domain that only the setup uses, namely a setup cell of `H` or a call of
`PRG`. -/
def SetupOnly (t : (LocalSpec hs C).Domain) : Prop :=
  DkgCorrectnessProof.Partitioned.isPrivate prims (isSetupCell prims) t = true

/-- A query of the world that is no `SetupOnly` call on either copy and no programming query. -/
def WorldSafe : (WorldSpec (RoSpec hs C)).Domain → Prop
  | .inl (.inl t) => ¬ SetupOnly prims t
  | .inl (.inr _) => False
  | .inr t => ¬ SetupOnly prims t

/-- A call of `H` off the setup cells is no `SetupOnly` call. -/
theorem not_setupOnly_of_localSignCall (t : (LocalSpec hs C).Domain)
    (h : GameCount.LocalSignCall prims t) : ¬ SetupOnly prims t := by
  rcases t with n | c | x
  · exact h.elim
  · intro hs
    simp only [SetupOnly, DkgCorrectnessProof.Partitioned.isPrivate, isSetupCell,
      decide_eq_true_eq] at hs
    obtain ⟨q, hq⟩ := hs
    exact h q hq
  · exact h.elim

/-- A private sample is no `SetupOnly` call. -/
theorem not_setupOnly_inl (n : unifSpec.Domain) :
    ¬ SetupOnly prims (C := C) (.inl n) := by
  simp [SetupOnly, DkgCorrectnessProof.Partitioned.isPrivate]

/-- A local computation with no `SetupOnly` call makes only `WorldSafe` queries on the free
copy. -/
theorem free_safe {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : AllQueriesSatisfy oa fun t => ¬ SetupOnly prims t) :
    AllQueriesSatisfy (free oa) (WorldSafe prims) :=
  AllQueriesSatisfy.simulateQ h fun _ ht => (allQueriesSatisfy_query_iff _ _).2 ht

/-- A private sample on the local oracles is no `SetupOnly` call. -/
theorem liftComp_safe {β : Type} (pc : ProbComp β) :
    AllQueriesSatisfy (liftComp pc (LocalSpec hs C)) fun t => ¬ SetupOnly prims t := by
  induction pc using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftComp_bind]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2
      (not_setupOnly_inl prims n)) fun u => ih u

/-- The calls of `prims` with a lanes hash `L` off the setup cells, as computations with no
`SetupOnly` call. -/
def safeHash (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) :
    Tsig.Hash C (Only (spec := LocalSpec hs C) fun t => ¬ SetupOnly prims t) where
  lanes x := ⟨L x, ((GameCount.onlySign_iff prims _).1 (hL x)).mono
    (not_setupOnly_of_localSignCall prims)⟩
  prf seed x := ⟨prims.hash.toHash.prf seed x, ((GameCount.onlyHash prims).prf seed x).2.mono
    (not_setupOnly_of_localSignCall prims)⟩
  mask key x message J := ⟨prims.hash.toHash.mask key x message J,
    ((GameCount.onlyHash prims).mask key x message J).2.mono
      (not_setupOnly_of_localSignCall prims)⟩

theorem mapHash_safeHash
    (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) :
    mapHash onlyVal (safeHash prims L hL) = { prims.hash.toHash with lanes := L } :=
  rfl

theorem topTree_safe_prims (publicParam : PublicParam) (seeds : C.Term → Seed) :
    AllQueriesSatisfy (Tsig.topTree prims.hash.toHash publicParam seeds)
      fun t => ¬ SetupOnly prims t := by
  rw [← topTree_withLanes (GameCount.lanesAgree_signLanes prims), ← mapHash_safeHash prims _ (GameCount.onlySign_signLanes prims)]
  exact topTree_safe (safeHash prims _ (GameCount.onlySign_signLanes prims)) publicParam seeds

end World

end ThresholdLeanXmssSecurity.DkgSecurityProof
