module

public import ThresholdLeanXmssDkg.Proofs.Correctness.BatchRecords
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Final
public import ThresholdLeanXmssDkg.Proofs.Correctness.OpeningReach

/-!
# The agreement of the opened outputs and of the input shares

`blockOutputs_agree_of_cache` states that two honest operators with the same copies in the cache
open the same outputs of a block.
The section `PassedShares` gives the histories of the honest operators on a recorded run
(`Histories`, `histories_recRun`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

/-! ## Two lengths of the outputs of a list of circuits -/

theorem main_length_flatMap_zipIdx {β : Type} (f : Circuit → List β) :
    ∀ (jobs : List Circuit) (n : ℕ),
      ((jobs.zipIdx n).flatMap fun p => (f p.1).map fun a => (p.2, a)).length = (jobs.map fun j =>
          (f j).length).sum
  | [], _ => by simp
  | j :: js, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, main_length_flatMap_zipIdx f js
        (n + 1)]
    simp

theorem main_outputsOf_length (jobs : List Circuit) :
    (outputsOf jobs).length = (jobs.map (·.outputs.length)).sum :=
  main_length_flatMap_zipIdx (·.outputs) jobs 0

end ThresholdLeanXmssSecurity

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace OpenedAgreement

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (prims : Primitives hs C)

/-- `assemble` reads the opened values only below the count of the outputs. -/
theorem assemble_congr (jobs : List Circuit) (opened opened' : ℕ → Bit)
    (hopened : ∀ g < (outputsOf jobs).length, opened g = opened' g) :
    ThresholdLeanXmssSecurity.assemble jobs opened = ThresholdLeanXmssSecurity.assemble jobs
        opened' := by
  unfold ThresholdLeanXmssSecurity.assemble
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨width, k⟩ := p
  refine ThresholdLeanXmssSecurity.vector_congr' width _ _ fun g hg => hopened _ ?_
  rw [main_outputsOf_length]
  set L := jobs.map (·.outputs.length)
  obtain ⟨hk, hw⟩ := List.mem_zipIdx_iff_getElem?.1 hp |> fun h => (List.getElem?_eq_some_iff.1 h)
  simp only at hk hw
  have h1 := List.sum_take_succ L k hk
  have h2 : (L.take (k + 1)).sum ≤ L.sum := List.Sublist.sum_le_sum (List.take_sublist _ _)
      (by simp)
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two honest blocks of the form `GhostBatch.BlockShape` with `H` fixed to one `h` and the same
circuits have the same batch outputs, when the sharing `vr` after `Rerand` agrees with `w`, the
honest `OpenRep` messages arrive as sent, and no copy collides. -/
theorem blockOutputs_agree (circuits : Circuits) (settings : Settings) (D : C.Coalition)
    (h : (t : ι) → hs.Range t) (w : Shares C Bit) (vr : C.Party → Shares C Bit) (i i' : C.Party)
    (hiD : i ∉ D.1) (hiD' : i' ∉ D.1) (keys keys' : Tsig.Keys C)
        (x y : BatchStart C × Mail C E × List (List Bit))
    (hx : GhostBatch.BlockShape K circuits settings prims h i keys x)
    (hy : GhostBatch.BlockShape K circuits settings prims h i' keys' y)
    (hcircuits : x.1.circuits = y.1.circuits) (hvx : x.1.v' = vr i) (hvy : y.1.v' = vr i')
    (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < (outputsOf x.1.circuits).length → vr j T g = w
        T g)
    (hinbox : ∀ j, j ∉ D.1 → j ≠ i → x.2.1 j = repOutbox K j (vr j) (outputsOf x.1.circuits).length
      (copyHashes prims h (vr j) (outputsOf x.1.circuits).length) i)
    (hinbox' : ∀ j, j ∉ D.1 → j ≠ i' → y.2.1 j = repOutbox K j (vr j)
        (outputsOf x.1.circuits).length
      (copyHashes prims h (vr j) (outputsOf x.1.circuits).length) i')
    (hcopy : CopySound K prims D h vr (outputsOf x.1.circuits).length i x.2.1)
    (hcopy' : CopySound K prims D h vr (outputsOf x.1.circuits).length i' y.2.1) :
    x.2.2 = y.2.2 := by
  have hcheck := hx.2.1
  have hcheck' := hy.2.1
  rw [hvx] at hcheck
  rw [hvy, ← hcircuits] at hcheck'
  rw [hx.2.2, hy.2.2, hvx, hvy, ← hcircuits]
  refine assemble_congr _ _ _ fun g hg => ?_
  obtain ⟨h1, h2⟩ := openedSums_agree K prims D h w vr _ hvr i i' hiD hiD' x.2.1 y.2.1 hinbox hinbox'
      hcheck hcheck'
    hcopy hcopy' g hg
  rw [h1, h2]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two cached setup inputs of the domain `P` with one seed give a collision in `P`. -/
theorem domainCollision_of_seedAt {P : SetupQuery C → Prop} {cache : hs.QueryCache}
    {q₁ q₂ : SetupQuery C} (hne : q₁ ≠ q₂) (hP₁ : P q₁) (hP₂ : P q₂) {d : Seed}
    (h₁ : seedAt prims cache q₁ = some d) (h₂ : seedAt prims cache q₂ = some d) :
    DomainCollision prims P cache := by
  obtain ⟨u₁, hu₁, e₁⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨u₂, hu₂, e₂⟩ := Option.map_eq_some_iff.1 h₂
  refine ⟨prims.setupCell q₁, prims.setupCell q₂, u₁, u₂, prims.setupCell_injective.ne hne, ?_, ?_,
    prims.setupEquiv_heq q₁ q₂ u₁ u₂ (e₁.trans e₂.symm)⟩
  · simp only [splitRegionCache, QueryCache.ofFn_apply]
    split_ifs with hc
    · exact hu₁
    · exact absurd ⟨q₁, hP₁, rfl⟩ hc
  · simp only [splitRegionCache, QueryCache.ofFn_apply]
    split_ifs with hc
    · exact hu₂
    · exact absurd ⟨q₂, hP₂, rfl⟩ hc

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest message of `OpenRep` with the copy hashes that a hash cache holds is the message with
the copy hashes of each `h` that agrees with the cache. -/
theorem inbox_of_cached (cache : hs.QueryCache) (h : (t : ι) → hs.Range t) (hagr : Agrees h cache)
    (j i : C.Party) (v : Shares C Bit) (count : ℕ) (message : Option (Msg E)) (digests : List Seed)
    (hmessage : message = repOutbox K j v count digests i)
    (hcells : List.Forall₂ (fun T d => seedAt prims cache (.copy (vector count
        (v T))) = some d) C.terms digests) :
    message = repOutbox K j v count (copyHashes prims h v count) i := by
  rw [hmessage, GhostBatch.forall₂_cached prims cache h hagr (fun T => .copy (vector count (v T)))
    hcells]
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
/-- The received copy of a term with a corrupt owner has a cell in the hash cache.
The hash check of `OpenRep` at `i` holds for each good `h'` that agrees with the cache, and an
honest holder `j` that is not the owner sent the copy hash of `h`.
A value of `h'` off the cache at the received copy breaks the check. -/
theorem receivedCopy_cached (cache : hs.QueryCache) (h : (t : ι) → hs.Range t)
    (hgood : Good prims h)
    (hagr : Agrees h cache) (i : C.Party) (v : Shares C Bit) (count : ℕ) (inbox : Mail C E)
    (hchecks : ∀ h', Good prims h' → Agrees h' cache →
      repCheck K i inbox (copyHashes prims h' (repCopy K i v count inbox) count))
    (j : C.Party) (vj : Shares C Bit) (hinbox : inbox j = repOutbox K j vj count
        (copyHashes prims h vj count) i)
    (T : C.Term) (hiT : i ∉ C.holders T) (hjT : j ∈ C.holders T) (hne : j ≠ K.owner T) :
    (seedAt prims cache (.copy (vector count (repCopy K i v count inbox T)))).isSome := by
  by_contra hnone
  simp only [Option.not_isSome_iff_eq_none, seedAt, Option.map_eq_none_iff] at hnone
  set q : SetupQuery C := .copy (vector count (repCopy K i v count inbox T)) with hqdef
  let other : Seed := if seedOf prims h (.copy (vector count (vj T))) = zeroSeed then ⟨1, 0, 0, 0⟩
    else zeroSeed
  let h' := Function.update h (prims.setupCell q) ((prims.setupEquiv q).symm other)
  have hne' : seedOf prims h' q ≠ seedOf prims h (.copy (vector count (vj T))) := by
    simp only [seedOf, h', Function.update_self, Equiv.apply_symm_apply, other]
    split_ifs with h0
    · rw [h0]; decide
    · exact Ne.symm h0
  have hg' : Good prims h' := fun x u hx => by
    by_cases hx' : x = prims.setupCell q
    · subst hx'
      rw [prims.fixed_setupCell] at hx
      cases hx
    · simp only [h']
      rw [Function.update_of_ne hx']
      exact hgood x u hx
  have ha' : Agrees h' cache := fun x u hx => by
    by_cases hx' : x = prims.setupCell q
    · subst hx'
      rw [hnone] at hx
      cases hx
    · simp only [h']
      rw [Function.update_of_ne hx']
      exact hagr x u hx
  have hc := hchecks h' hg' ha' T hiT j hjT hne
  dsimp only at hc
  rw [hinbox, main_open_hash_sent K i j vj count _ (by simp [copyHashes]) T hiT hjT hne,
    lookup_zip_idxOf C.terms _ (by simp [copyHashes]) T (mem_terms T), copyHashes_idxOf,
    copyHashes_idxOf] at hc
  exact hne' (Option.some.inj hc).symm

omit [∀ t, SampleableType (hs.Range t)] in
/-- The premise `CopySound` from a hash cache with no collision in `CopyDomain`.
The hash check of `OpenRep` at `i` holds for each good `h'` that agrees with the cache, and the
inbox holds the message of each other honest operator with the copy hashes that the cache holds. -/
theorem copySound_of_cache (D : C.Coalition) (cache : hs.QueryCache) (h : (t : ι) → hs.Range t)
    (hgood : Good prims h) (hagr : Agrees h cache) (w : Shares C Bit) (vr : C.Party → Shares C Bit)
    (count : ℕ) (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < count → vr j T g = w T g)
    (i : C.Party) (hiD : i ∉ D.1) (inbox : Mail C E)
    (hchecks : ∀ h', Good prims h' → Agrees h' cache →
      repCheck K i inbox (copyHashes prims h' (repCopy K i (vr i) count inbox) count))
    (hdeliver : ∀ j, j ∉ D.1 → j ≠ i → ∃ digests, inbox j = repOutbox K j (vr j) count digests i ∧
      List.Forall₂ (fun T d => seedAt prims cache (.copy (vector count (vr j T))) = some d) C.terms
        digests)
    (hcollision : ¬ DomainCollision prims CopyDomain cache) :
    CopySound K prims D h vr count i inbox := by
  have hinbox : ∀ j, j ∉ D.1 → j ≠ i → inbox j = repOutbox K j (vr j) count (copyHashes prims h
      (vr j) count) i := by
    intro j hj hji
    obtain ⟨digests, hin, hcells⟩ := hdeliver j hj hji
    exact inbox_of_cached K prims cache h hagr j i (vr j) count _ digests hin hcells
  intro T j hj hjT hh
  by_cases hiT : i ∈ C.holders T
  · refine ThresholdLeanXmssSecurity.vector_congr' count _ _ fun g hg => ?_
    simp only [repCopy, hiT, ↓reduceIte]
    exact (hvr j T g hj hjT hg).trans (hvr i T g hiD hiT hg).symm
  by_cases hown : K.owner T ∉ D.1
  · refine ThresholdLeanXmssSecurity.vector_congr' count _ _ fun g hg => ?_
    have hne : i ≠ K.owner T := fun e => hiT (e ▸ K.owner_held T)
    simp only [repCopy, hiT, hinbox _ hown (Ne.symm hne), repOutbox, hne, ↓reduceIte,
      Msg.part, List.getElem?_cons_zero, Msg.bitAt]
    rw [getD_flatMap_vector _ _ _ T (List.mem_filter.2 ⟨mem_terms T, by simp [hiT]⟩)
      (terms_nodup.filter _) g hg]
    exact (hvr j T g hj hjT hg).trans (hvr _ T g hown (K.owner_held T) hg).symm
  have hne : j ≠ K.owner T := fun e => hown (e ▸ hj)
  have hji : j ≠ i := fun e => hiT (e ▸ hjT)
  obtain ⟨digests, -, hcells⟩ := hdeliver j hj hji
  obtain ⟨d, hd⟩ : ∃ d : Seed, seedAt prims cache (.copy (vector count (vr j T))) = some d :=
    Option.isSome_iff_exists.1 (GhostBatch.forall₂_cell prims cache _ hcells T (mem_terms T))
  obtain ⟨vb, hvb⟩ : ∃ vb : Seed, seedAt prims cache (.copy (vector count (repCopy K i
      (vr i) count inbox T))) = some vb :=
    Option.isSome_iff_exists.1 (receivedCopy_cached K prims cache h hgood hagr i
        (vr i) count inbox hchecks j (vr j)
      (hinbox j hj hji) T hiT hjT hne)
  by_contra hvec
  apply hcollision
  have hseed : ∀ {q : SetupQuery C} {x : Seed}, seedAt prims cache q = some x → seedOf prims h q = x :=
    fun {q x} hx => by
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [seedOf, hagr _ _ hu]
  refine domainCollision_of_seedAt prims (fun e => hvec (SetupQuery.copy.inj e)) trivial trivial hd
    ?_
  rw [hvb, ← hseed hvb, ← hh, hseed hd]

omit [∀ t, SampleableType (hs.Range t)] in
/-- The cache form of `blockOutputs_agree`. Blocks of `i` and `i'` with the same circuits and the
shape for each good `h'` that agrees with the cache have equal outputs, when `vr` agrees with `w`,
each inbox holds the honest messages with the copy hashes of the cache, and no copy collides. -/
theorem blockOutputs_agree_of_cache (circuits : Circuits) (settings : Settings) (D : C.Coalition)
    (cache : hs.QueryCache) (h : (t : ι) → hs.Range t) (hgood : Good prims h)
        (hagr : Agrees h cache)
    (w : Shares C Bit) (vr : C.Party → Shares C Bit) (i i' : C.Party) (hiD : i ∉ D.1)
        (hiD' : i' ∉ D.1)
    (keys keys' : Tsig.Keys C) (x y : BatchStart C × Mail C E × List (List Bit))
    (hx : ∀ h', Good prims h' → Agrees h' cache → GhostBatch.BlockShape K circuits settings prims h' i
        keys x)
    (hy : ∀ h', Good prims h' → Agrees h' cache → GhostBatch.BlockShape K circuits settings prims h' i'
        keys' y)
    (hcircuits : x.1.circuits = y.1.circuits) (hvx : x.1.v' = vr i) (hvy : y.1.v' = vr i')
    (hvr : ∀ j T g, j ∉ D.1 → j ∈ C.holders T → g < (outputsOf x.1.circuits).length → vr j T g = w
        T g)
    (hdeliver : ∀ j, j ∉ D.1 → j ≠ i → ∃ digests,
      x.2.1 j = repOutbox K j (vr j) (outputsOf x.1.circuits).length digests i ∧
      List.Forall₂ (fun T d => seedAt prims cache (.copy (vector (outputsOf x.1.circuits).length
          (vr j T))) = some d)
        C.terms digests)
    (hdeliver' : ∀ j, j ∉ D.1 → j ≠ i' → ∃ digests,
      y.2.1 j = repOutbox K j (vr j) (outputsOf x.1.circuits).length digests i' ∧
      List.Forall₂ (fun T d => seedAt prims cache (.copy (vector (outputsOf x.1.circuits).length
          (vr j T))) = some d)
        C.terms digests)
    (hcollision : ¬ DomainCollision prims CopyDomain cache) :
    x.2.2 = y.2.2 := by
  have hchecks : ∀ h', Good prims h' → Agrees h' cache → repCheck K i x.2.1
      (copyHashes prims h' (repCopy K i (vr i) (outputsOf x.1.circuits).length x.2.1)
          (outputsOf x.1.circuits).length) :=
    fun h' hg' ha' => hvx ▸ (hx h' hg' ha').2.1
  have hchecks' : ∀ h', Good prims h' → Agrees h' cache → repCheck K i' y.2.1
      (copyHashes prims h' (repCopy K i' (vr i') (outputsOf x.1.circuits).length y.2.1)
          (outputsOf x.1.circuits).length) := by
    intro h' hg' ha'
    have := (hy h' hg' ha').2.1
    rwa [hvy, ← hcircuits] at this
  have hinbox : ∀ j, j ∉ D.1 → j ≠ i → x.2.1 j = repOutbox K j (vr j)
      (outputsOf x.1.circuits).length
      (copyHashes prims h (vr j) (outputsOf x.1.circuits).length) i := fun j hj hji => by
    obtain ⟨digests, hin, hcells⟩ := hdeliver j hj hji
    exact inbox_of_cached K prims cache h hagr j i (vr j) _ _ digests hin hcells
  have hinbox' : ∀ j, j ∉ D.1 → j ≠ i' → y.2.1 j = repOutbox K j (vr j)
      (outputsOf x.1.circuits).length
      (copyHashes prims h (vr j) (outputsOf x.1.circuits).length) i' := fun j hj hji => by
    obtain ⟨digests, hin, hcells⟩ := hdeliver' j hj hji
    exact inbox_of_cached K prims cache h hagr j i' (vr j) _ _ digests hin hcells
  exact blockOutputs_agree K prims circuits settings D h w vr i i' hiD hiD' keys keys' x y
      (hx h hgood hagr)
    (hy h hgood hagr) hcircuits hvx hvy hvr hinbox hinbox'
    (copySound_of_cache K prims D cache h hgood hagr w vr _ hvr i hiD x.2.1 hchecks hdeliver
        hcollision)
    (copySound_of_cache K prims D cache h hgood hagr w vr _ hvr i' hiD' y.2.1 hchecks' hdeliver'
        hcollision)

end OpenedAgreement

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace PassedShares

attribute [local instance] Classical.propDecidable

/-! ## The step with no run -/

section Core

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (prims : Primitives hs C)

/-- A peer reshare fills prims each position of a filled term. -/
theorem filter_filled (T : C.Term) (hT : T ∈ filledTerms K) (count : ℕ) :
    (List.range count).filter (fun g => (filler K .peer T g).isSome) = List.range count := by
  obtain ⟨p, -, hp⟩ := Finset.mem_map.1 hT
  refine List.filter_eq_self.2 fun g _ => ?_
  simp only [filler, List.find?_isSome, decide_eq_true_eq]
  exact ⟨p, by simp [Committee.parties], hp⟩

/-- The filled history of the tuples of a batch at a filled term is the filled history of its AND
layers followed by `v'` at each output position. -/
theorem filledHistory_batchTuples (i : C.Party) (T : C.Term) (hiT : i ∈ C.holders T)
    (hT : T ∈ filledTerms K)
    (mode : ReshareMode) (cs : List Circuit) (inputs : List (C.Term → List Bit))
        (zs : ℕ → Shares C Bit)
    (v' : Shares C Bit) :
    filledHistory K i (batchTuples K mode cs inputs zs v') T =
      filledHistory K i (layerPrefix K mode cs inputs zs (depth cs)).2 T ++
        (List.range (outputsOf cs).length).map (v' T) := by
  simp only [batchTuples, filledHistory, hiT, ↓reduceIte, List.flatMap_append,
      List.flatMap_singleton,
    filter_filled K T hT]

/-- The filled history of the AND layers of a batch at a held term has a length that depends only on
the mode and the circuits. -/
theorem layerHistory_length (i i' : C.Party) (T : C.Term) (hiT : i ∈ C.holders T)
    (hiT' : i' ∈ C.holders T)
    (mode : ReshareMode) (cs : List Circuit) (inputs inputs' : List (C.Term → List Bit))
    (zs zs' : ℕ → Shares C Bit) :
    (filledHistory K i (layerPrefix K mode cs inputs zs (depth cs)).2 T).length =
      (filledHistory K i' (layerPrefix K mode cs inputs' zs' (depth cs)).2 T).length := by
  simp only [filledHistory, hiT, hiT', ↓reduceIte, List.length_flatMap, List.length_map,
      layerPrefix_tuples,
    List.map_map, Function.comp_def]

/-- The step with no run.
Two starts with one mode and one circuit list and with the same filled history of a filled term
`T` hold the same `v'` at `T` below the output count. -/
theorem filled_agree (i i' : C.Party) (T : C.Term) (hiT : i ∈ C.holders T) (hiT' : i' ∈ C.holders T)
    (hT : T ∈ filledTerms K) (mode : ReshareMode) (cs : List Circuit) (inputs inputs' : List
        (C.Term → List Bit))
    (zs zs' : ℕ → Shares C Bit) (v v' : Shares C Bit)
    (h : filledHistory K i (batchTuples K mode cs inputs zs v) T =
      filledHistory K i' (batchTuples K mode cs inputs' zs' v') T) :
    ∀ g < (outputsOf cs).length, v T g = v' T g := by
  rw [filledHistory_batchTuples K i T hiT hT, filledHistory_batchTuples K i' T hiT' hT] at h
  have hseg := (List.append_inj h (layerHistory_length K i i' T hiT hiT' mode cs inputs inputs' zs
      zs')).2
  intro g hg
  have := congrArg (·[g]?) hseg
  simpa [List.getElem?_map, List.getElem?_range hg] using this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal digest cells give equal histories when the hash cache has no collision in
`SplitHashDomain`. -/
theorem history_eq_of_digests (cache : hs.QueryCache)
    (hno : ¬ DomainCollision prims SplitHashDomain cache)
    (h h' : List Bit) (salt salt' : List Bit) (hh hh' d : Seed)
    (c₁ : seedAt prims cache (.history h) = some hh)
    (c₂ : seedAt prims cache (.digest salt hh) = some d)
    (c₁' : seedAt prims cache (.history h') = some hh')
    (c₂' : seedAt prims cache (.digest salt' hh') = some d) : h = h' := by
  by_contra hne
  apply hno
  by_cases hhh : hh = hh'
  · subst hhh
    exact OpenedAgreement.domainCollision_of_seedAt prims
      (fun e => hne (SetupQuery.history.inj e)) trivial trivial c₁ c₁'
  · exact OpenedAgreement.domainCollision_of_seedAt prims
      (fun e => hhh (SetupQuery.digest.inj e).2) trivial trivial c₂ c₂'

end Core

/-! ## The history at each recorded start -/

section Walk

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (prims : Primitives hs C)

/-- The history of a start is the filled history of the tuples of its batch. -/
def StartHistory (b : BatchStart C) : Prop :=
  b.state.history = filledHistory K b.ctx.self (batchTuples K b.mode b.circuits b.inputs b.zs b.v')

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The layers and `Rerand` of a recorded batch end at the filled history of the tuples of the
batch. -/
theorem head_history (ctx : Context C) (mode : ReshareMode) (cs : List Circuit) (inputs : List
    (C.Term → List Bit))
    (L k : ℕ) (q₁ : (ℕ → Shares C Bit) × RunState C)
    (h₁ : some q₁ ∈ support ((recLayers K (realRunBuildingBlocks
        (G := RealSpec) prims.hash K ctx mode) cs inputs
      (depth cs)).run ⟨fun _ => [], L, k⟩).run)
    (q₂ : Shares C Bit × RunState C)
    (h₂ : some q₂ ∈ support (((realRunBuildingBlocks (G := RealSpec) prims.hash K ctx mode).rerand
        (outputShares K cs
      (layerPrefix K mode cs inputs q₁.1 (depth cs)).1) (outputsOf cs).length).run q₁.2).run) :
    q₂.2.history = filledHistory K ctx.self (batchTuples K mode cs inputs q₁.1 q₂.1) := by
  have hf := foldlM_layerBody_eq K (realRunBuildingBlocks (G := RealSpec) prims.hash K ctx mode) cs inputs
      (depth cs)
  have h₁' : some (layerPrefix K mode cs inputs q₁.1 (depth cs), q₁.2) ∈ support
      ((((List.range (depth cs)).foldlM (layerBody K (realRunBuildingBlocks
          (G := RealSpec) prims.hash K ctx mode) cs)
        (inputs, [])).run ⟨fun _ => [], L, k⟩).run) := by
    rw [hf, StateT.run_map]
    simp only [OptionT.run_map, support_map, Set.mem_image]
    exact ⟨some q₁, h₁, rfl⟩
  have he : (⟨fun _ => [], L, k⟩ : RunState C) =
      ⟨filledHistory K ctx.self ([] : List (Tuple C)), L + ([] : List (Tuple C)).length, k⟩ := by
    congr 1
    funext T
    simp [filledHistory]
  rw [he] at h₁'
  obtain ⟨hs', -⟩ := layers_support prims.hash K ctx mode cs _ (inputs, []) L k _ h₁'
  have hr := rerand_support prims.hash K ctx mode _ _ _ q₂ h₂
  dsimp only at hs'
  rw [hr, hs']
  have hrec := record_history K ctx.self (layerPrefix K mode cs inputs q₁.1 (depth cs)).2
    ⟨outputShares K cs (layerPrefix K mode cs inputs q₁.1 (depth cs)).1, one K, q₂.1,
        (outputsOf cs).length, .peer⟩
    (L + (layerPrefix K mode cs inputs q₁.1 (depth cs)).2.length) k
  simp only at hrec
  rw [hrec]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One recorded batch records only starts with `StartHistory`. -/
theorem recBatch_history (ctx : Context C) (publicParam : PublicParam) (jobs : List Job)
    (L k : ℕ) (z)
    (hz : z ∈ support ((recBatch prims.hash K circuits settings ctx publicParam jobs).run
      (L, k)).run.run) :
    ∀ b ∈ startsOf z.2, StartHistory K b := by
  simp only [recBatch, StateT.run_bind, StateT.run_get, pure_bind, RecM.liftS, StateT.run_mk,
      StateT.run_lift] at hz
  rcases BatchCounters.mem_support_lift_bind _ _ z hz with rfl | ⟨p, -, h₂⟩
  · simp [startsOf]
  rcases BatchCounters.mem_support_lift_bind _ _ _ h₂ with rfl | ⟨p₁, hp₁, h₃⟩
  · simp [startsOf]
  rcases BatchCounters.mem_support_lift_bind _ _ _ h₃ with rfl | ⟨p₂, hp₂, h₄⟩
  · simp [startsOf]
  obtain ⟨-, hq₁⟩ := mem_support_lift_run _ _ _ hp₁
  obtain ⟨-, hq₂⟩ := mem_support_lift_run _ _ _ hp₂
  have hh := head_history K prims ctx settings.mode _ p.1 L k p₁.1 hq₁ p₂.1 hq₂
  obtain ⟨hstarts, -⟩ := BatchCounters.recCheckOpen_counters K prims _ k _ z h₄
  intro b hb
  rw [hstarts, List.mem_singleton] at hb
  subst hb
  exact hh

/-- Each start that a recorded program on the counters records has `StartHistory`. -/
def Histories {β : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) : Prop :=
  ∀ st z, z ∈ support ((x.run st).run.run) → ∀ b ∈ startsOf z.2, StartHistory K b

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem histories_pure {β : Type} (b : β) : Histories K (pure b : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) := by
  intro st z hz
  simp at hz
  subst hz
  simp [startsOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem histories_bind {β γ : Type} (x : StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E) β) (f : β → StateT (ℕ × ℕ)
    (RecM (RoSpec hs C) C E) γ)
    (hx : Histories K x) (hf : ∀ b, Histories K (f b)) : Histories K (x >>= f) := by
  intro st z hz
  rw [StateT.run_bind] at hz
  obtain ⟨z₁, h₁, ⟨-, rfl⟩ | ⟨a, -, z₂, h₂, rfl⟩⟩ := mem_support_recM_bind _ _ z hz
  · exact hx st z₁ h₁
  · intro b hb
    rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.RecordedOpening.startsOf_append, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hx st z₁ h₁ b hb
    · exact hf a.1 a.2 z₂ h₂ b hb

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem histories_liftS {β : Type} (y : PartyM (RoSpec hs C) C E RealSpec β) :
    Histories K (RecM.liftS (StateT.lift y : StateT (ℕ × ℕ) (PartyM
        (RoSpec hs C) C E RealSpec) β)) := by
  intro st z hz
  rw [(BatchCounters.mem_support_lift _ z hz).1]
  simp [startsOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem histories_recRun (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    Histories K (recRun prims.hash K circuits settings i keys jobs) :=
  histories_bind K _ _ (histories_liftS K _) fun _ =>
    closed_batched (m := StateT (ℕ × ℕ) (RecM (RoSpec hs C) C E)) (fun x => Histories K x) (histories_pure K)
        (histories_bind K) _ _
      (fun js => fun ⟨L, k⟩ z hz => recBatch_history K circuits settings prims _ _ js L k z hz) jobs

end Walk

/-! ## The agreement of the shares after `Rerand` -/

section Agreement

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (prims : Primitives hs C)
  (budget : StartBudget)

/-- The digests that operator `j` with the start `b` sends in the digest prims round.
For each held term `T` the digest prims is the cell `.digest salt hh` of the cache, where `hh` is the
cell `.history` of a history that extends the history of `b`. -/
def HonestDigests (cache : hs.QueryCache) (j : C.Party) (b : BatchStart C)
    (digests : List Seed) : Prop :=
  ∃ hist : C.Term → List Bit, ∀ T, j ∈ C.holders T → b.state.history T <+: hist T ∧
    ∃ salt hh d, seedAt prims cache (.history (hist T)) = some hh ∧
      seedAt prims cache (.digest salt hh) = some d ∧
      digests[C.terms.idxOf T]? = some d

omit [Field E] [Algebra Bit E] in
/-- Two prefixes of one list with one length are equal. -/
theorem prefix_eq {α : Type} {l₁ l₂ l : List α} (h₁ : l₁ <+: l) (h₂ : l₂ <+: l)
    (hlen : l₁.length = l₂.length) :
    l₁ = l₂ :=
  (List.prefix_of_prefix_length_le h₁ h₂ hlen.le).eq_of_length hlen

end Agreement

end PassedShares

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

section
open ThresholdLeanXmss

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmssSecurity

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-- The PRF cells of a seed at the points are in a hash cache. -/
def PrfCached (cache : hs.QueryCache) (seed : Seed) (points : List Tsig.Point) : Prop :=
  ∀ x ∈ points, (cache (prims.prfCell seed x)).isSome

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PrfCached.mono {c c' : hs.QueryCache} (hle : c ≤ c') {seed : Seed}
    {points : List Tsig.Point}
    (h : PrfCached prims c seed points) : PrfCached prims c' seed points := fun x hx => by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h x hx)
  simp [hle hu]

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end

