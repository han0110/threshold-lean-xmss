module

public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheck.Streams
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckSound
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckSplit

/-!
# The frame of the stream calls, and the local split of the check

The lift of the covers through a coin and a whole check, and the check of batch `k` from the
cache of a ceremony, come first.
The split of the check on the local oracles follows.
The known rows of a check keep the covers, and each stream call of the wrapper of a batch keeps
the frame.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal Finset

section

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace CheckCovers

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

end CheckCovers

end ThresholdLeanXmssSecurity

end

end

section

open OracleComp OracleSpec ThresholdLeanXmss Finset ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

namespace LocalSplit

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

/-! ## The covers of a cache -/

section Covers

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {α : Type} (prims : Primitives hs C)

/-- The four domains of `H` that only a check fills, and a counted call. -/
def CheckDomain : SetupQuery C → Prop
  | .coinKey _ _ _ => True
  | .expand _ _ => True
  | .history _ => True
  | .digest _ _ => True
  | _ => False

/-- A call that can fill a cell of the domain `P`. -/
def Fills (P : SetupQuery C → Prop) (t : (LocalSpec hs C).Domain) : Prop :=
  ∃ q, soundQueryProjection prims t = some (prims.setupCell q) ∧ P q

/-- A local computation with at most `n` calls in the four domains adds at most `n` cells to the
part of `SoundCache` that a call fills.
The other calls add nothing. -/
theorem soundCache_local (prims : Primitives hs C) (oa : OracleComp (LocalSpec hs C) α) :
    ∀ n, IsQueryBoundP oa (Fills prims CheckDomain) n → ∀ (L : ℕ) (cache : hs.QueryCache)
      (seen : Finset ι) (keys : Finset Seed), SoundCache prims L cache seen keys →
    ∀ p ∈ support ((simulateQ (prims.localAnswer) oa).run cache),
      ∃ seen' : Finset ι, SoundCache prims L p.2 seen' keys ∧ seen'.card ≤ seen.card + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ L cache seen keys hc p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst p
    exact ⟨seen, hc, Nat.le_add_right _ _⟩
  | query_bind t f ih =>
    intro n hn L cache seen keys hc p hp
    rw [isQueryBoundP_query_bind_iff] at hn
    change p ∈ support ((prims.localAnswer t >>= fun u => simulateQ (prims.localAnswer)
        (f u)).run cache) at hp
    rw [StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s⟩, hu, hp⟩ := hp
    have he := localAnswer_sound_entries prims cache t (u, s) hu
    by_cases ht : Fills prims CheckDomain t
    · have hnpos := hn.1.resolve_left (not_not.mpr ht)
      obtain ⟨q, hq, _⟩ := id ht
      have hs : SoundCache prims L s (insert (prims.setupCell q) seen) keys := by
        constructor
        · intro tag label bits hL hk
          rcases he _ hk with h | h
          · exact Finset.mem_insert_of_mem (hc.1 _ _ _ hL h)
          · rw [hq] at h
            simp only [Option.toList_some, List.mem_singleton] at h
            exact h ▸ Finset.mem_insert_self _ _
        · intro key idx hk
          rcases he _ hk with h | h
          · exact (hc.2 _ _ h).imp_right Finset.mem_insert_of_mem
          · rw [hq] at h
            simp only [Option.toList_some, List.mem_singleton] at h
            exact Or.inr (h ▸ Finset.mem_insert_self _ _)
      have hu' := hn.2 u
      simp only [ht, ↓reduceIte] at hu'
      obtain ⟨seen', hs', hcard⟩ := ih u (n - 1) hu' L s _ keys hs p hp
      exact ⟨seen', hs', hcard.trans
        (by have := Finset.card_insert_le (prims.setupCell q) seen; omega)⟩
    · have hs : SoundCache prims L s seen keys := by
        constructor
        · intro tag label bits hL hk
          rcases he _ hk with h | h
          · exact hc.1 _ _ _ hL h
          · exact absurd ⟨SetupQuery.coinKey tag label bits, by simpa [eq_comm] using h, trivial⟩ ht
        · intro key idx hk
          rcases he _ hk with h | h
          · exact hc.2 _ _ h
          · exact absurd ⟨SetupQuery.expand key idx, by simpa [eq_comm] using h, trivial⟩ ht
      have hu' := hn.2 u
      simp only [ht, ↓reduceIte] at hu'
      exact ih u n hu' L s seen keys hs p hp

end Covers

end LocalSplit

end ThresholdLeanXmssSecurity

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss
noncomputable section

end

end

section
set_option autoImplicit false
open OracleComp OracleSpec ThresholdLeanXmss Finset
noncomputable section

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkStreamCalls

open RealNetworkPartyTables RealNetworkCheckAdversary RealNetworkCheckStream

attribute [local instance] Classical.propDecidable inhabitedField
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## A call of `PRG` -/

/-- A call of the local oracles that is not a call of `PRG`. -/
def OtherCall : (LocalSpec hs C).Domain → Prop
  | .inr (.inr _) => False
  | _ => True

/-- A program with only calls of `PRG`. -/
def OnlyStreams {α : Type} (oa : OracleComp (LocalSpec hs C) α) : Prop :=
  IsQueryBoundP oa (OtherCall (hs := hs)) 0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each call is a call of `PRG` or a call of `OtherCall`. -/
theorem stream_of_not_other (t : (LocalSpec hs C).Domain) (h : ¬ OtherCall t) : ∃ x : PrgInput C, t
    = .inr (.inr x) := by
  rcases t with n | q | x
  · exact (h trivial).elim
  · exact (h trivial).elim
  · exact ⟨x, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call that fills a cell of the four covered domains is not a call of `PRG`. -/
theorem other_of_fills (t : (LocalSpec hs C).Domain)
    (h : LocalSplit.Fills prims LocalSplit.CheckDomain t) : OtherCall t := by
  by_contra hn
  obtain ⟨x, rfl⟩ := stream_of_not_other t hn
  obtain ⟨q, hq, hd⟩ := h
  simp only [soundQueryProjection, Option.some.injEq] at hq
  obtain rfl := prims.setupCell_injective hq
  exact hd

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A digest prims call is not a call of `PRG`. -/
theorem other_of_digest (t : (LocalSpec hs C).Domain) (h : (DigestQuery prims) t) : OtherCall t := by
  by_contra hn
  obtain ⟨x, rfl⟩ := stream_of_not_other t hn
  simp [DigestQuery, digestSaltProjection] at h

namespace OnlyStreams

variable {α : Type} {oa : OracleComp (LocalSpec hs C) α}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program with only calls of `PRG` fills no cell of the four covered domains. -/
theorem fills (h : OnlyStreams oa) :
    IsQueryBoundP oa (LocalSplit.Fills prims LocalSplit.CheckDomain) 0 := by
  unfold OnlyStreams at h
  exact IsQueryBoundP.of_imp (other_of_fills prims) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program with only calls of `PRG` makes no digest prims call. -/
theorem digest (h : OnlyStreams oa) : IsQueryBoundP oa (DigestQuery prims) 0 := by
  unfold OnlyStreams at h
  exact IsQueryBoundP.of_imp (other_of_digest prims) h

end OnlyStreams

/-! ## The known streams -/

section Streams

variable [Field E] [Algebra Bit E]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The known streams make no call of `P`, when a stream of the codec makes none. -/
theorem knownStreams_zero {R : Type} [Zero R] (P : (LocalSpec hs C).Domain → Prop) (D : C.Coalition)
    (receivers : Finset C.Party) (codec : Codec (RoSpec hs C) C E R) (term : C.Term → Seed)
        (pair : C.Pair → Seed)
    (ρ idx count : ℕ) (hdraw : ∀ name key, IsQueryBoundP (codec.draw name key ρ idx count) P 0) :
    IsQueryBoundP (knownStreams D receivers codec term pair ρ idx count) P 0 := by
  have hterm := queryBound_mapM P (fun T => if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈
      C.holders T then
    codec.draw (.term T) (term T) ρ idx count else pure fun _ => 0) 0 C.terms fun T _ => by
      split_ifs
      · exact hdraw _ _
      · exact isQueryBoundP_pure _ _ 0
  have hpair := queryBound_mapM P (fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
      codec.draw (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1))))
        (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) ρ idx count
    else pure fun _ => 0) 0 C.parties fun j _ => by
      simpa using queryBound_mapM P (fun i =>
        if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
          codec.draw (.pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1))))
            (pair (C.pairOf i j (fun e => h.2.1 (e ▸ h.1)))) ρ idx count
        else pure fun _ => 0) 0 C.parties fun i _ => by
          split_ifs
          · exact hdraw _ _
          · exact isQueryBoundP_pure _ _ 0
  rw [Nat.mul_zero] at hterm hpair
  unfold knownStreams
  exact isQueryBoundP_bind (m := 0) hterm fun _ _ =>
    isQueryBoundP_bind (m := 0) hpair fun _ _ => isQueryBoundP_pure _ _ 0

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The known streams of bits have only calls of `PRG`. -/
theorem knownStreams_bits_only (D : C.Coalition) (receivers : Finset C.Party) (term : C.Term → Seed)
    (pair : C.Pair → Seed) (ρ idx count : ℕ) :
    OnlyStreams (liftComp (knownStreams D receivers (bitCodec prims.hash (E := E)) term pair ρ idx
        count) (LocalSpec hs C)) := by
  rw [OnlyStreams, liftComp_self]
  refine knownStreams_zero OtherCall D receivers (bitCodec prims.hash) term pair ρ idx count
    fun name key => ?_
  rw [bitDraw_prgHash prims]
  exact isQueryBoundP_liftComp_ro OtherCall _
    (isQueryBoundP_prgBits_zero (fun t => OtherCall (.inr t)) name key ρ idx count fun _ => id)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The known streams of elements have only calls of `PRG`. -/
theorem knownStreams_elements_only (K : Constants C E) (D : C.Coalition)
    (receivers : Finset C.Party)
    (term : C.Term → Seed) (pair : C.Pair → Seed) (ρ idx count : ℕ) :
    OnlyStreams (liftComp (knownStreams D receivers (elementCodec prims.hash K) term pair ρ idx count)
        (LocalSpec hs C)) := by
  rw [OnlyStreams, liftComp_self]
  refine knownStreams_zero OtherCall D receivers (elementCodec prims.hash K) term pair ρ idx count
    fun name key => ?_
  rw [elementDraw_prgHash prims]
  refine isQueryBoundP_liftComp_ro OtherCall _ ?_
  unfold roElementDraw
  exact isQueryBoundP_bind (m := 0)
    (isQueryBoundP_prgBits_zero (fun t => OtherCall (.inr t)) name key ρ idx
      (elementBits * count) fun _ => id)
    fun _ _ => isQueryBoundP_pure _ _ 0

end Streams

end ThresholdLeanXmssSecurity.RealNetworkStreamCalls

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkKnownRowsOnly

open RealNetworkPartyTables RealNetworkCheckAdversary RealNetworkCheckStream RealNetworkStreamCalls
    RealNetworkRowTables

attribute [local instance] Classical.propDecidable inhabitedField
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E] (prims : Primitives hs C)

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The known rows over `E` of a check have only calls of `PRG`. -/
theorem knownRowsE_only (K : Constants C E) (D : C.Coalition) (live : Finset C.Party)
    (term : C.Term → Seed) (pair : C.Pair → Seed) (Lc count : ℕ) :
    OnlyStreams (knownRowsE prims K D live term pair Lc count) := by
  unfold knownRowsE OnlyStreams
  rw [isQueryBoundP_map_iff]
  simpa using queryBound_mapM (OtherCall (hs := hs) (C := C)) (fun n =>
    liftComp (knownStreams D live (elementCodec prims.hash K) term pair (Lc + n) (checkStream
        (halvings count) n) 2)
      (LocalSpec hs C))
    0 (List.range (RealNetworkSchedule.checkLabels count)) fun n _ =>
      knownStreams_elements_only prims K D live term pair (Lc + n) _ 2

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The known row of the salts of a check has only calls of `PRG`. -/
theorem knownRowsB_only (D : C.Coalition) (live : Finset C.Party) (term : C.Term → Seed)
    (pair : C.Pair → Seed) (Lc count : ℕ) :
    OnlyStreams (knownRowsB prims (E := E) D live term pair Lc count) :=
  knownStreams_bits_only prims D live term pair _ 2 256

end ThresholdLeanXmssSecurity.RealNetworkKnownRowsOnly

end

end
