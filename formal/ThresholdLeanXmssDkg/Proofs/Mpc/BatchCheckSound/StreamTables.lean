module

public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheck.Streams
public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheckSound.Event

/-!
# The check on drawn tables

`batchCheckRun` runs the real check in `streamWorld`.
This file moves that run to the form of the check on drawn tables, writes the join in its output
form (`batchCheckJoinOut`), and gives the handler rows and the prefetch row of the join.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-! ## The keys of the honest operators -/

/-- The key of a term at its first honest holder. -/
def batchCheckTermKey (D : C.Coalition) (prss : C.Party → PrssKeys C) (T : C.Term) : Seed :=
  (prss (ThresholdLeanXmssSecurity.refHolder D T)).term T

/-- The key of a pair at its first end if that end is honest, and at its second end if not. -/
def batchCheckPairKey (D : C.Coalition) (prss : C.Party → PrssKeys C) (p : C.Pair) : Seed :=
  if p.1.1 ∉ D.1 then (prss p.1.1).pair p.1.2 else (prss p.1.2).pair p.1.1

/-- The pair of two operators in order is the pair of its two ends. -/
theorem pairOf_of_lt (p : C.Pair) (h : p.1.1 ≠ p.1.2) : C.pairOf p.1.1 p.1.2 h = p := by
  unfold Committee.pairOf
  simp only [p.2, dite_true]

/-- Under `PrssKeysAgree`, each honest operator holds the keys `batchCheckTermKey` and
`batchCheckPairKey`. -/
theorem holdsDealt_batchCheck {D : C.Coalition} {prss : C.Party → PrssKeys C}
    (hagree : PrssKeysAgree D prss)
    (i : C.Party) (hi : i ∉ D.1) :
    RealNetworkPartyTables.HoldsDealt (batchCheckTermKey D prss) (batchCheckPairKey D prss) i (prss
        i) := by
  refine ⟨fun T hT => ?_, fun j hj => ?_⟩
  · simp only [dealtPrssKeys, hT, ite_true, batchCheckTermKey]
    exact hagree.1 T i (ThresholdLeanXmssSecurity.refHolder D T) hi
        (ThresholdLeanXmssSecurity.refHolder_spec D T).2 hT
      (ThresholdLeanXmssSecurity.refHolder_spec D T).1
  · simp only [dealtPrssKeys, hj, dite_false, batchCheckPairKey]
    unfold Committee.pairOf
    by_cases hij : i < j
    · simp only [hij, dite_true, hi, not_false_eq_true, ite_true]
    · simp only [hij, dite_false]
      by_cases hjD : j ∈ D.1
      · simp only [hjD, not_true_eq_false, ite_false]
      · simp only [hjD, not_false_eq_true, ite_true]
        exact hagree.2 i j hi hjD (Ne.symm hj)

/-! ## The cells of the rows of the check -/

/-- The index of a cell of the rows of the check.
It is a hidden name with a position of a row over `E` or a position of the salts. -/
abbrev RowIx (D : C.Coalition) (count : ℕ) :=
  {name : KeyName C // Hidden D name} ×
    ((Fin (RealNetworkSchedule.checkLabels count) × Fin (elementBits * 2)) ⊕ Fin 256)

/-- The cell of an index, under the keys `term` and `pair`, from the label `L`.
The row at position `k` reads the stream `checkStream`, and the salts read the stream 2, as
`rowTables` reads them. -/
def rowCell (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed) (L count : ℕ) :
    RowIx D count → (KeyName C × Seed) × ℕ × ℕ × ℕ
  | (name, .inl (k, g)) => ((name.1, (dealtKey term pair name.1).getD zeroSeed), L + k.val,
      RealNetworkCheckStream.checkStream (halvings count) k.val, g.val)
  | (name, .inr g) =>
      ((name.1, (dealtKey term pair name.1).getD zeroSeed), L + (2 * halvings count + 3), 2, g.val)

/-- The cells of the rows, in the order of `Fintype.equivFin`. -/
def rowAddr (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed) (L count : ℕ) :
    Fin (Fintype.card (RowIx D count)) → (KeyName C × Seed) × ℕ × ℕ × ℕ :=
  rowCell D term pair L count ∘ (Fintype.equivFin (RowIx D count)).symm

theorem checkStream_lt_two (R n : ℕ) : RealNetworkCheckStream.checkStream R n < 2 := by
  unfold RealNetworkCheckStream.checkStream
  split_ifs <;> omega

theorem rowCell_injective (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) : Function.Injective (rowCell D term pair L count) := by
  rintro ⟨⟨n₁, h₁⟩, a₁⟩ ⟨⟨n₂, h₂⟩, a₂⟩ h
  rcases a₁ with ⟨k₁, g₁⟩ | g₁ <;> rcases a₂ with ⟨k₂, g₂⟩ | g₂ <;>
    simp only [rowCell, Prod.mk.injEq] at h
  · obtain ⟨⟨rfl, -⟩, hk, -, hg⟩ := h
    have hk' : k₁ = k₂ := Fin.ext (by omega)
    subst hk'
    rw [Fin.ext hg]
  · exact absurd h.2.2.1 (ne_of_lt (checkStream_lt_two _ _))
  · exact absurd h.2.2.1.symm (ne_of_lt (checkStream_lt_two _ _))
  · obtain ⟨⟨rfl, -⟩, -, -, hg⟩ := h
    rw [Fin.ext hg]

theorem rowAddr_injective (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) : Function.Injective (rowAddr D term pair L count) :=
  (rowCell_injective D term pair L count).comp (Fintype.equivFin _).symm.injective

/-- `StreamsFresh` gives each cell of the rows no value in the hidden cache. -/
theorem rowCell_fresh {D : C.Coalition} {L : ℕ} {prss : C.Party → PrssKeys C}
    {hidden : HiddenCache C}
    (hfresh : StreamsFresh D L prss hidden) (count : ℕ) (ix : RowIx D count) :
    hidden (rowCell D (batchCheckTermKey D prss) (batchCheckPairKey D prss) L count ix) = none := by
  obtain ⟨⟨name, hn⟩, a⟩ := ix
  have hcell : ∀ ρ idx pos, L ≤ ρ →
      hidden ((name, (dealtKey (batchCheckTermKey D prss) (batchCheckPairKey D prss) name).getD zeroSeed),
          ρ, idx, pos) = none := by
    intro ρ idx pos hρ
    cases name with
    | parameter => exact hn.elim
    | term T =>
      obtain ⟨hT, hTD⟩ := ThresholdLeanXmssSecurity.refHolder_spec D T
      exact ((hfresh (ThresholdLeanXmssSecurity.refHolder D T) hTD ρ hρ idx pos).1 T hT hn)
    | pair p =>
      have hne : p.1.2 ≠ p.1.1 := ne_of_gt p.2
      have h := (hfresh p.1.1 hn.1 ρ hρ idx pos).2 p.1.2 hne
      rw [pairOf_of_lt p (Ne.symm hne)] at h
      simp only [dealtKey, Option.getD_some, batchCheckPairKey]
      rw [ite_eq_left hn.1]
      exact h hn
  rcases a with ⟨k, g⟩ | g
  · exact hcell _ _ _ (Nat.le_add_right L k.val)
  · exact hcell _ _ _ (Nat.le_add_right L _)

/-! ## The exit from the world with uniform streams -/

/-- The program of the check of operator `i` in `batchCheckRun`. -/
def batchCheckProgram (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C)
    (prss : C.Party → PrssKeys C)
    (x : C.Party → List (Tuple C)) (L tg : ℕ) (i : C.Party) : PartyM
        (RoSpec hs C) C E RealSpec Unit :=
  (check prims.hash K (batchCheckContext keys prss i) (realCheckBuildingBlocks prims.hash K
      (batchCheckContext keys prss i)) (x i)).run'
    ⟨filledHistory K i (x i), L, tg⟩

variable (prims : Primitives hs C)

omit [Field E] [Algebra Bit E] in
/-- A phase on the world with the table `c` on the free copy is the phase on the local oracles with
the table in each honest program. -/
theorem worldTable_executePhase (D : C.Coalition) (c : HiddenCache C) {O Lk Rk α : Type}
    (A : HybridAdversary (RoSpec hs C) C E Lk Rk) (F : Functionality
        (RoSpec hs C) C PEmpty O Lk Rk) (fuel : ℕ) (st : A.State)
    (p : C.Party → PartyM (RoSpec hs C) C E (CallSpec PEmpty O) α) :
    simulateQ (prims.worldAnswer) (simulateQ (RealNetworkTablePush.tableImpl D c)
        (hybridExecutePhase worldRoles D A F fuel st p)) =
      simulateQ (prims.localAnswer)
        (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st fun i => RealNetworkTablePush.tableProgram D c
            (p
            i)) := by
  have hroles : mapRoles (prims.worldAnswer) (mapRoles (RealNetworkTablePush.tableImpl D c)
      worldRoles) =
      mapRoles (prims.localAnswer) (RealNetworkTablePush.tableRoles D c) := by
    unfold mapRoles
    congr 1
    · funext β oa
      change simulateQ (prims.worldAnswer) (simulateQ (RealNetworkTablePush.tableImpl D c)
          (worldRoles.adversary oa)) =
        simulateQ (prims.localAnswer) oa
      rw [RealNetworkTablePush.tableImpl_adversary, simulateQ_world_adversary']
    · funext β oa
      change simulateQ (prims.worldAnswer) (simulateQ (RealNetworkTablePush.tableImpl D c) (free
          oa)) =
        simulateQ (prims.localAnswer) (simulateQ (RealNetworkTablePush.tableLocal D c) oa)
      rw [RealNetworkTablePush.tableImpl_free]
      exact simulateQ_free _ _ _
  rw [simulateQ_executePhase_mapRoles, simulateQ_executePhase_mapRoles, hroles,
    ← simulateQ_executePhase_mapRoles, RealNetworkTablePush.tablePush]

/-- The exit from `streamWorld`.
The cells of the rows of the check under the honest keys and a finite set of other cells are
drawn first.
Then each honest program reads its hidden streams from that table, on the local oracles. -/
theorem batchCheckOutputs_table (K : Constants C E) (D : C.Coalition) (net : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (counts : List ℕ)
    (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State) (cache : hs.QueryCache)
    (hidden : HiddenCache C) (hfresh : StreamsFresh D L prss hidden) :
    ∃ (m : ℕ) (extra : Fin m → (KeyName C × Seed) × ℕ × ℕ × ℕ),
      batchCheckOutputs prims K D net keys prss counts x L tg st cache hidden =ᵈ
        (($ᵗ (Fin m → Bit)) >>= fun junk => ($ᵗ (Fin (Fintype.card
            (RowIx D counts.sum)) → Bit)) >>= fun vals =>
          (simulateQ (prims.localAnswer) (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D net (noFunctionality)
              (checkRounds counts.sum) st
            fun i => RealNetworkTablePush.tableProgram D
              (cacheFin (rowAddr D (batchCheckTermKey D prss) (batchCheckPairKey D prss) L
                  counts.sum) vals
                (cacheFin extra junk hidden)) (batchCheckProgram prims K keys prss x L tg i))).run'
                    cache) := by
  obtain ⟨m, extra, -, -, -, h⟩ := RealNetworkTablePush.streamWorld_exit prims D
    (batchCheckRun prims K D net keys prss counts x L tg st) (rowAddr D (batchCheckTermKey D prss)
        (batchCheckPairKey D prss) L counts.sum)
    (rowAddr_injective _ _ _ _ _) cache hidden (fun j => rowCell_fresh hfresh _ _)
  refine ⟨m, extra, ?_⟩
  have h' := h.map Prod.fst
  simp only [Functor.map_map, map_bind] at h'
  unfold batchCheckOutputs
  rw [StateT.run'_eq]
  refine h'.trans (EvalDistEq.bind_right _ fun junk => EvalDistEq.bind_right _ fun vals => ?_)
  rw [StateT.run'_eq, batchCheckRun, worldTable_executePhase]
  rfl

/-! ## The phase of the check as a phase of the join -/

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A map of each honest program is a map of the outputs of the phase. -/
theorem executePhase_map {Lk Rk α β : Type} (D : C.Coalition) (A : HybridAdversary
    (RoSpec hs C) C E Lk Rk)
    (F : Functionality (RoSpec hs C) C PEmpty PEmpty Lk Rk) (fuel : ℕ) (st : A.State)
    (p : C.Party → PartyM (RoSpec hs C) C E RealSpec α) (f : α → β) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st (fun i => f <$> p i) =
      (fun r => (r.1, fun i => (r.2 i).map f)) <$> hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st p :=
          by
  rw [hybridExecutePhase_real, hybridExecutePhase_real]
  unfold executePhase
  rw [startSteps_map ThresholdLeanXmss.Dkg.publicRoles (fun _ _ => rfl), bind_map_left, map_bind]
  exact bind_congr fun steps =>
    executeRounds_map ThresholdLeanXmss.Dkg.publicRoles (fun _ _ => rfl) D A.toNetAdversary f fuel st steps

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The table form of a map is the map of the table form. -/
theorem tableProgram_map {κ : Type} {G : OracleSpec κ} (D : C.Coalition) (c : HiddenCache C)
    {α β : Type}
    (p : PartyM (RoSpec hs C) C E G α) (f : α → β) :
    RealNetworkTablePush.tableProgram D c (f <$>
        p) = f <$> RealNetworkTablePush.tableProgram D c p := by
  rw [map_eq_bind_pure_comp, RealNetworkTablePush.tableProgram_bind, map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  unfold RealNetworkTablePush.tableProgram
  apply OptionT.ext
  simp

/-- The start state of the check of operator `v`. -/
def batchCheckStart (K : Constants C E) (x : C.Party → List (Tuple C)) (L tg : ℕ)
    (v : C.Party) : RunState C :=
  ⟨filledHistory K v (x v), L, tg⟩

/-- The outputs of a phase of the join as the outputs of the batch check. -/
def batchCheckOut {σ β : Type} (r : σ × (C.Party → Option β)) : σ × (C.Party → Option Unit) :=
  (r.1, fun i => (r.2 i).map fun _ => ())

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The phase of the batch check on a table is the left phase `realCheckPhase` of the join, with
each operator as its own input. -/
theorem batchCheckPhase_eq (K : Constants C E) (D : C.Coalition) (net : HybridAdversary
    (RoSpec hs C) C E PEmpty
    PEmpty)
    (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (table : HiddenCache C) (fuel : ℕ)
    (x : C.Party → List (Tuple C)) (L tg : ℕ) (st : net.State) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D net (noFunctionality) fuel st
        (fun i => RealNetworkTablePush.tableProgram D table (batchCheckProgram prims K keys prss x L tg
            i)) =
      batchCheckOut <$> RealNetworkCheckJoin.realCheckPhase prims K D net
          (noFunctionality) keys table fuel (fun i => some i) x
        (batchCheckStart K x L tg) prss st := by
  unfold RealNetworkCheckJoin.realCheckPhase batchCheckOut
  rw [← executePhase_map]
  refine executePhase_congr _ _ _ _ _ _ _ fun i _ => ?_
  simp only [Option.elim_some, RealNetworkPartyTables.tableProgram_eq, tableProgram_map,
      batchCheckProgram, StateT.run'_eq]
  rw [← tableProgram_map, ← tableProgram_map]
  congr 1
  simp [batchCheckStart, batchCheckContext]

/-! ## The join and the tables -/

variable (K : Constants C E)

/-- The tables of the check, drawn uniform, as a computation with no oracle.
It is `drawTables`. -/
def drawTablesProb [SampleableType E] (m : ℕ) : ProbComp (RealNetworkSchedule.DrawTables C E
    m) := do
  let freshE ← $ᵗ (Fin m → C.Term → Fin 2 → E)
  let freshPairE ← $ᵗ (Fin m → C.Pair → Fin 2 → E)
  let freshB ← $ᵗ (C.Term → Fin 256 → Bit)
  let freshPairB ← $ᵗ (C.Pair → Fin 256 → Bit)
  pure ⟨freshE, freshPairE, freshB, freshPairB⟩

/-- Uniform cells of the rows of the check give the drawn tables, for a use that reads the tables
only at the hidden names.
The cells are under the keys `term` and `pair` from the label `L`. -/
def RowTablesUniform [SampleableType E] : Prop :=
  ∀ (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed) (L count : ℕ) (β : Type)
    (G : RealNetworkSchedule.DrawTables C E (RealNetworkSchedule.checkLabels count) → ProbComp β),
    (∀ t t', RealNetworkCheckJoin.HiddenAgree D t t' → G t = G t') →
    (($ᵗ (Fin (Fintype.card (RowIx D count)) → Bit)) >>= fun vals =>
        G (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals ∅) term
            pair L count)) =ᵈ
      (drawTablesProb (RealNetworkSchedule.checkLabels count) >>= G)

omit [Field E] [Algebra Bit E] in
/-- The table with the cells of the rows has the value `vals` at each cell of the rows. -/
theorem cacheFin_rowCell (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) (vals : Fin (Fintype.card (RowIx D count)) → Bit) (c : HiddenCache C)
        (ix : RowIx D count) :
    cacheFin (rowAddr D term pair L count) vals c (rowCell D term pair L count ix) =
      some (vals (Fintype.equivFin _ ix)) := by
  have h : rowCell D term pair L count ix = rowAddr D term pair L count
      (Fintype.equivFin _ ix) := by
    simp only [rowAddr, Function.comp_apply, Equiv.symm_apply_apply]
  rw [h]
  exact cacheFin_at _ (rowAddr_injective D term pair L count) vals c _

omit [Field E] [Algebra Bit E] in
/-- A bit of a row over `E` of the table with the cells of the rows. -/
theorem tableBit_rowE (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) (vals : Fin (Fintype.card (RowIx D count)) → Bit) (c : HiddenCache C)
    (name : {name : KeyName C // Hidden D name}) (k : Fin (RealNetworkSchedule.checkLabels count))
        (pos : ℕ)
    (hp : pos < elementBits * 2) :
    tableBit (cacheFin (rowAddr D term pair L count) vals c) term pair name.1 (L + k.val)
        (RealNetworkCheckStream.checkStream (halvings count) k.val) pos =
      vals (Fintype.equivFin _ (name, .inl (k, ⟨pos, hp⟩))) := by
  have h := cacheFin_rowCell D term pair L count vals c (name, .inl (k, ⟨pos, hp⟩))
  simp only [rowCell] at h
  simp only [tableBit, h, Option.getD_some]

omit [Field E] [Algebra Bit E] in
/-- A bit of the row of the salts of the table with the cells of the rows. -/
theorem tableBit_rowB (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) (vals : Fin (Fintype.card (RowIx D count)) → Bit) (c : HiddenCache C)
    (name : {name : KeyName C // Hidden D name}) (g : Fin 256) :
    tableBit (cacheFin (rowAddr D term pair L count) vals c) term pair name.1 (L +
        (2 * halvings count + 3)) 2
        g.val = vals (Fintype.equivFin _ (name, .inr g)) := by
  have h := cacheFin_rowCell D term pair L count vals c (name, .inr g)
  simp only [rowCell] at h
  simp only [tableBit, h, Option.getD_some]

/-- The positions of two elements. -/
theorem elementPos_two (g : Fin 2) (e : Fin elementBits) : elementBits * g.val + e.val <
    elementBits * 2 := by
  have hg : g.val + 1 ≤ 2 := g.2
  have he := e.2
  calc elementBits * g.val + e.val < elementBits * g.val + elementBits := by omega
    _ = elementBits * (g.val + 1) := by ring
    _ ≤ elementBits * 2 := Nat.mul_le_mul_left _ hg

/-- The rows of a table read only the cells of the rows at the hidden names.
So the cells of the table outside the rows do not change them there. -/
theorem rowTables_hiddenAgree (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) (vals : Fin (Fintype.card (RowIx D count)) → Bit) (c : HiddenCache C) :
    RealNetworkCheckJoin.HiddenAgree D
      (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals c) term pair L
          count)
      (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals ∅) term pair L
          count) := by
  have hbitE := tableBit_rowE D term pair L count vals
  have hbitB := tableBit_rowB D term pair L count vals
  have hpos := elementPos_two
  refine ⟨fun k T hT => ?_, fun k p hp => ?_, fun T hT => ?_, fun p hp => ?_⟩
  · funext g
    exact congrArg K.encode.symm (funext fun e =>
      (hbitE c ⟨.term T, hT⟩ k _ (hpos g e)).trans (hbitE ∅ ⟨.term T, hT⟩ k _ (hpos g e)).symm)
  · funext g
    exact congrArg K.encode.symm (funext fun e =>
      (hbitE c ⟨.pair p, hp⟩ k _ (hpos g e)).trans (hbitE ∅ ⟨.pair p, hp⟩ k _ (hpos g e)).symm)
  · funext g
    dsimp only [RealNetworkRowTables.rowTables]
    exact (hbitB c ⟨.term T, hT⟩ g).trans (hbitB ∅ ⟨.term T, hT⟩ g).symm
  · funext g
    dsimp only [RealNetworkRowTables.rowTables]
    exact (hbitB c ⟨.pair p, hp⟩ g).trans (hbitB ∅ ⟨.pair p, hp⟩ g).symm

/-! ## The uniform tables -/

/-- A hidden term. -/
abbrev HiddenTerm (D : C.Coalition) := {T : C.Term // Hidden D (.term T)}

/-- A hidden pair. -/
abbrev HiddenPair (D : C.Coalition) := {p : C.Pair // Hidden D (.pair p)}

/-- The tables with the values `hE`, `hP`, `hB` and `hPB` at the hidden names, and zero at the other
names. -/
def hiddenTables (D : C.Coalition) {m : ℕ} (hE : Fin m → HiddenTerm D → Fin 2 → E)
    (hP : Fin m → HiddenPair D → Fin 2 → E) (hB : HiddenTerm D → Fin 256 → Bit)
        (hPB : HiddenPair D → Fin 256 → Bit) :
    RealNetworkSchedule.DrawTables C E m where
  freshE k T g := if h : Hidden D (.term T) then hE k ⟨T, h⟩ g else 0
  freshPairE k p g := if h : Hidden D (.pair p) then hP k ⟨p, h⟩ g else 0
  freshB T g := if h : Hidden D (.term T) then hB ⟨T, h⟩ g else 0
  freshPairB p g := if h : Hidden D (.pair p) then hPB ⟨p, h⟩ g else 0

omit [Field E] [Algebra Bit E] in
/-- A uniform sample that is read through the first part of a bijection with a product is a uniform
sample of that part. -/
theorem uniform_fst_bind {X Y Z β : Type} [SampleableType X] [SampleableType Y] [SampleableType Z]
    (φ : X ≃ Y × Z) (F : Y → ProbComp β) :
    (($ᵗ X) >>= fun x => F (φ x).1) =ᵈ (($ᵗ Y) >>= F) := by
  have h1 := SampleableType.map_uniformSample_evalDistEq_of_bijective φ.bijective
  have e : (($ᵗ X) >>= fun x => F (φ x).1) = ((φ <$> ($ᵗ X)) >>= fun p => F p.1) := by
      rw [bind_map_left]
  rw [e]
  refine (EvalDistEq.bind_left h1 _).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun y => OracleComp.EvalDistEq.bind_const _ _

/-- The split of each row of a table into its hidden part and its other part. -/
def rowSplit {I A B : Type} (σ : I ≃ A × B) (m : ℕ) : (Fin m → I) ≃ (Fin m → A) × (Fin m → B) :=
  (Equiv.arrowCongr (Equiv.refl _) σ).trans (Equiv.arrowProdEquivProdArrow _ _ _)

/-- The split of a table of the terms into the hidden terms and the other terms. -/
def termSplit (D : C.Coalition) (Y : Type) :
    (C.Term → Y) ≃ (HiddenTerm D → Y) × ({T : C.Term // ¬ Hidden D (.term T)} → Y) :=
  Equiv.piEquivPiSubtypeProd (fun T => Hidden D (.term T)) fun _ => Y

/-- The split of a table of the pairs into the hidden pairs and the other pairs. -/
def pairSplit (D : C.Coalition) (Y : Type) :
    (C.Pair → Y) ≃ (HiddenPair D → Y) × ({p : C.Pair // ¬ Hidden D (.pair p)} → Y) :=
  Equiv.piEquivPiSubtypeProd (fun p => Hidden D (.pair p)) fun _ => Y

omit [Algebra Bit E] in
/-- The drawn tables, for a use that reads them only at the hidden names, are uniform values at the
hidden names. -/
theorem drawTables_hidden [SampleableType E] (D : C.Coalition) (m : ℕ) {β : Type}
    (G : RealNetworkSchedule.DrawTables C E m → ProbComp β)
    (hG : ∀ t t', RealNetworkCheckJoin.HiddenAgree D t t' → G t = G t') :
    (drawTablesProb m >>= G) =ᵈ
      (($ᵗ (Fin m → HiddenTerm D → Fin 2 → E)) >>= fun hE => ($ᵗ
          (Fin m → HiddenPair D → Fin 2 → E)) >>= fun hP =>
        ($ᵗ (HiddenTerm D → Fin 256 → Bit)) >>= fun hB => ($ᵗ
            (HiddenPair D → Fin 256 → Bit)) >>= fun hPB =>
          G (hiddenTables D hE hP hB hPB)) := by
  have hagree : ∀ fE fP fB fPB, G ⟨fE, fP, fB, fPB⟩ =
      G (hiddenTables D (fun k T => fE k T.1) (fun k p => fP k p.1) (fun T => fB T.1)
          (fun p => fPB p.1)) :=
    fun fE fP fB fPB => hG _ _ ⟨fun k T hT => by simp [hiddenTables, hT], fun k p hp => by
        simp [hiddenTables, hp],
      fun T hT => by simp [hiddenTables, hT], fun p hp => by simp [hiddenTables, hp]⟩
  have e : (drawTablesProb m >>= G) = (($ᵗ (Fin m → C.Term → Fin 2 → E)) >>= fun fE =>
      ($ᵗ (Fin m → C.Pair → Fin 2 → E)) >>= fun fP => ($ᵗ (C.Term → Fin 256 → Bit)) >>= fun fB =>
        ($ᵗ (C.Pair → Fin 256 → Bit)) >>= fun fPB =>
          G (hiddenTables D (fun k T => fE k T.1) (fun k p => fP k p.1) (fun T => fB T.1)
              (fun p => fPB p.1))) := by
    simp only [drawTablesProb, bind_assoc, pure_bind]
    exact bind_congr fun fE => bind_congr fun fP => bind_congr fun fB => bind_congr fun fPB =>
        hagree fE fP fB fPB
  rw [e]
  refine (uniform_fst_bind (rowSplit (termSplit D (Fin 2 → E)) m) fun hE =>
    ($ᵗ (Fin m → C.Pair → Fin 2 → E)) >>= fun fP => ($ᵗ (C.Term → Fin 256 → Bit)) >>= fun fB =>
      ($ᵗ (C.Pair → Fin 256 → Bit)) >>= fun fPB =>
        G (hiddenTables D hE (fun k p => fP k p.1) (fun T => fB T.1) (fun p => fPB p.1))).trans ?_
  refine EvalDistEq.bind_right _ fun hE => ?_
  refine (uniform_fst_bind (rowSplit (pairSplit D (Fin 2 → E)) m) fun hP =>
    ($ᵗ (C.Term → Fin 256 → Bit)) >>= fun fB => ($ᵗ (C.Pair → Fin 256 → Bit)) >>= fun fPB =>
      G (hiddenTables D hE hP (fun T => fB T.1) (fun p => fPB p.1))).trans ?_
  refine EvalDistEq.bind_right _ fun hP => ?_
  refine (uniform_fst_bind (termSplit D (Fin 256 → Bit)) fun hB =>
    ($ᵗ (C.Pair → Fin 256 → Bit)) >>= fun fPB => G (hiddenTables D hE hP hB
        (fun p => fPB p.1))).trans ?_
  refine EvalDistEq.bind_right _ fun hB => ?_
  exact uniform_fst_bind (pairSplit D (Fin 256 → Bit)) fun hPB => G (hiddenTables D hE hP hB hPB)

/-- The cells of the rows at the hidden terms or at the hidden pairs, for the positions `X`. -/
def namePart (D : C.Coalition) (X : Type) :
    {name : KeyName C // Hidden D name} × X ≃ HiddenTerm D × X ⊕ HiddenPair D × X :=
  (Equiv.prodCongr (hiddenNameSum D) (Equiv.refl X)).trans (Equiv.sumProdDistrib _ _ X)

/-- The cells of the rows in four parts.
They are the rows over `E` and the salts, each at the hidden terms and at the hidden pairs. -/
def rowParts (D : C.Coalition) (count : ℕ) :
    RowIx D count ≃
      (HiddenTerm D × (Fin (RealNetworkSchedule.checkLabels count) × Fin (elementBits * 2)) ⊕
        HiddenPair D × (Fin (RealNetworkSchedule.checkLabels count) × Fin (elementBits * 2))) ⊕
      (HiddenTerm D × Fin 256 ⊕ HiddenPair D × Fin 256) :=
  (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (namePart D _) (namePart D _))

/-- The bits of the rows over `E` of the names `I`, decoded into two elements at each label. -/
def rowDecodeE (K : Constants C E) (I : Type) (m : ℕ) :
    (I × (Fin m × Fin (elementBits * 2)) → Bit) ≃ (Fin m → I → Fin 2 → E) :=
  (Equiv.curry I _ Bit).trans ((Equiv.arrowCongr (Equiv.refl I)
    ((Equiv.curry (Fin m) (Fin (elementBits * 2)) Bit).trans
      (Equiv.arrowCongr (Equiv.refl _) (elementSplit K 2)))).trans (Equiv.piComm _))

/-- The uniform bits of the cells of the rows as the values of the tables at the hidden names. -/
def rowDecode (K : Constants C E) (D : C.Coalition) (count : ℕ) :
    (Fin (Fintype.card (RowIx D count)) → Bit) ≃
      (Fin (RealNetworkSchedule.checkLabels count) → HiddenTerm D → Fin 2 → E) ×
        (Fin (RealNetworkSchedule.checkLabels count) → HiddenPair D → Fin 2 → E) ×
          (HiddenTerm D → Fin 256 → Bit) × (HiddenPair D → Fin 256 → Bit) :=
  (Equiv.arrowCongr ((Fintype.equivFin _).symm.trans (rowParts D count)) (Equiv.refl Bit)).trans
    (((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
        (Equiv.sumArrowEquivProdArrow _ _ _)
      (Equiv.sumArrowEquivProdArrow _ _ _))).trans
      ((Equiv.prodCongr (Equiv.prodCongr (rowDecodeE K _ _) (rowDecodeE K _ _))
        (Equiv.prodCongr (Equiv.curry _ _ Bit) (Equiv.curry _ _ Bit))).trans
            (Equiv.prodAssoc _ _ _)))

theorem rowDecode_term (D : C.Coalition) (count : ℕ) (vals : Fin (Fintype.card
    (RowIx D count)) → Bit)
    (k : Fin (RealNetworkSchedule.checkLabels count)) (T : HiddenTerm D) :
    (rowDecode K D count vals).1 k T =
      elementSplit K 2 (fun j => vals (Fintype.equivFin _ (⟨.term T.1, T.2⟩, .inl (k, j)))) := rfl

theorem rowDecode_pair (D : C.Coalition) (count : ℕ) (vals : Fin (Fintype.card
    (RowIx D count)) → Bit)
    (k : Fin (RealNetworkSchedule.checkLabels count)) (p : HiddenPair D) :
    (rowDecode K D count vals).2.1 k p =
      elementSplit K 2 (fun j => vals (Fintype.equivFin _ (⟨.pair p.1, p.2⟩, .inl (k, j)))) := rfl

theorem rowDecode_termB (D : C.Coalition) (count : ℕ) (vals : Fin (Fintype.card
    (RowIx D count)) → Bit)
    (T : HiddenTerm D) (g : Fin 256) :
    (rowDecode K D count vals).2.2.1 T g = vals (Fintype.equivFin _
        (⟨.term T.1, T.2⟩, .inr g)) := rfl

theorem rowDecode_pairB (D : C.Coalition) (count : ℕ) (vals : Fin (Fintype.card
    (RowIx D count)) → Bit)
    (p : HiddenPair D) (g : Fin 256) :
    (rowDecode K D count vals).2.2.2 p g = vals (Fintype.equivFin _
        (⟨.pair p.1, p.2⟩, .inr g)) := rfl

/-- The rows of the table with the cells of the rows agree at the hidden names with the decoded
values of the cells. -/
theorem rowTables_rowDecode (D : C.Coalition) (term : C.Term → Seed) (pair : C.Pair → Seed)
    (L count : ℕ) (vals : Fin (Fintype.card (RowIx D count)) → Bit) :
    RealNetworkCheckJoin.HiddenAgree D
      (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals ∅) term pair L
          count)
      (hiddenTables D (rowDecode K D count vals).1 (rowDecode K D count vals).2.1
        (rowDecode K D count vals).2.2.1 (rowDecode K D count vals).2.2.2) := by
  refine ⟨fun k T hT => ?_, fun k p hp => ?_, fun T hT => ?_, fun p hp => ?_⟩
  · funext g
    dsimp only [RealNetworkRowTables.rowTables, hiddenTables]
    rw [dite_eq_left_of_eq_true (eq_true hT), rowDecode_term, elementSplit_apply]
    exact congrArg K.encode.symm (funext fun e =>
      tableBit_rowE D term pair L count vals ∅ ⟨.term T, hT⟩ k _ (elementPos_two g e))
  · funext g
    dsimp only [RealNetworkRowTables.rowTables, hiddenTables]
    rw [dite_eq_left_of_eq_true (eq_true hp), rowDecode_pair, elementSplit_apply]
    exact congrArg K.encode.symm (funext fun e =>
      tableBit_rowE D term pair L count vals ∅ ⟨.pair p, hp⟩ k _ (elementPos_two g e))
  · funext g
    dsimp only [RealNetworkRowTables.rowTables, hiddenTables]
    rw [dite_eq_left_of_eq_true (eq_true hT), rowDecode_termB]
    exact tableBit_rowB D term pair L count vals ∅ ⟨.term T, hT⟩ g
  · funext g
    dsimp only [RealNetworkRowTables.rowTables, hiddenTables]
    rw [dite_eq_left_of_eq_true (eq_true hp), rowDecode_pairB]
    exact tableBit_rowB D term pair L count vals ∅ ⟨.pair p, hp⟩ g

omit [Algebra Bit E] in
/-- A uniform sample of four parts is the four uniform samples in order. -/
theorem uniform_four_bind {A B Cc Dd β : Type} [SampleableType A] [SampleableType
    B] [SampleableType Cc]
    [SampleableType Dd] (F : A × B × Cc × Dd → ProbComp β) :
    (($ᵗ (A × B × Cc × Dd)) >>= F) =
      (($ᵗ A) >>= fun a => ($ᵗ B) >>= fun b => ($ᵗ Cc) >>= fun c => ($ᵗ Dd) >>= fun d => F
          (a, b, c, d)) := by
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]

/-- The uniform cells of the rows, for a use that reads the tables only at the hidden names, are
uniform values at the hidden names. -/
theorem rowVals_hidden [SampleableType E] (D : C.Coalition) (term : C.Term → Seed)
    (pair : C.Pair → Seed) (L count : ℕ) {β : Type}
    (G : RealNetworkSchedule.DrawTables C E (RealNetworkSchedule.checkLabels count) → ProbComp β)
    (hG : ∀ t t', RealNetworkCheckJoin.HiddenAgree D t t' → G t = G t') :
    (($ᵗ (Fin (Fintype.card (RowIx D count)) → Bit)) >>= fun vals =>
        G (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals ∅) term
            pair L count)) =ᵈ
      (($ᵗ (Fin (RealNetworkSchedule.checkLabels count) → HiddenTerm D → Fin 2 → E)) >>= fun hE =>
        ($ᵗ (Fin (RealNetworkSchedule.checkLabels count) → HiddenPair D → Fin 2 → E)) >>= fun hP =>
        ($ᵗ (HiddenTerm D → Fin 256 → Bit)) >>= fun hB => ($ᵗ
            (HiddenPair D → Fin 256 → Bit)) >>= fun hPB =>
          G (hiddenTables D hE hP hB hPB)) := by
  have e : (($ᵗ (Fin (Fintype.card (RowIx D count)) → Bit)) >>= fun vals =>
        G (RealNetworkRowTables.rowTables K (cacheFin (rowAddr D term pair L count) vals ∅) term
            pair L count)) =
      ((rowDecode K D count <$> ($ᵗ (Fin (Fintype.card (RowIx D count)) → Bit))) >>= fun h =>
        G (hiddenTables D h.1 h.2.1 h.2.2.1 h.2.2.2)) := by
    rw [bind_map_left]
    exact bind_congr fun vals => hG _ _ (rowTables_rowDecode K D term pair L count vals)
  rw [e]
  refine (EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (rowDecode K D count).bijective) _).trans ?_
  rw [uniform_four_bind]

/-- `RowTablesUniform` holds. -/
theorem rowTablesUniform [SampleableType E] : RowTablesUniform K := by
  intro D term pair L count β G hG
  exact (rowVals_hidden K D term pair L count G hG).trans (drawTables_hidden D _ G hG).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The check on drawn values is the right phase of the join, with each operator as its own
input. -/
theorem drawnPhase_eq (D : C.Coalition) (A : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E)) (knownB : Shares C Bit ×
        (C.Party → C.Party → ℕ → Bit))
    {m : ℕ} (tables : RealNetworkSchedule.DrawTables C E m) (fuel : ℕ) (x : C.Party → List
        (Tuple C)) (L tg : ℕ)
    (st : A.State) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (noFunctionality) fuel st
        (RealNetworkSchedule.drawnCheckAt prims K D L tg knownE knownB tables x) =
      batchCheckOut <$> hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (noFunctionality) fuel st
        (fun i => (some i : Option C.Party).elim failure fun v =>
          RealNetworkRowTables.drawnCheckFrom prims K D L knownE knownB tables i (x v)
              (batchCheckStart K x L tg v) >>=
            fun h => pure (v, h)) := by
  refine Eq.trans ?_ (executePhase_map D A (noFunctionality) fuel st _ _)
  refine executePhase_congr _ _ _ _ _ _ _ fun i _ => ?_
  simp only [Option.elim_some, RealNetworkRowTables.drawnCheckAt_eq, map_bind, map_pure,
      batchCheckStart]
  rw [map_eq_bind_pure_comp]
  rfl

/-- An equality of two computations is an equality of their laws. -/
theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my := h ▸
    EvalDistEq.rfl

omit [Field E] [Algebra Bit E] in
/-- `drawTables` under the local oracles is `drawTablesProb`. -/
theorem drawTables_run' [SampleableType E] (m : ℕ) {β : Type}
    (Y : RealNetworkSchedule.DrawTables C E m → OracleComp (LocalSpec hs C) β) (s : hs.QueryCache) :
    (simulateQ (prims.localAnswer) (RealNetworkSchedule.drawTables m >>= Y)).run' s =
      drawTablesProb m >>= fun t => (simulateQ (prims.localAnswer) (Y t)).run' s := by
  simp only [RealNetworkSchedule.drawTables, drawTablesProb, bind_assoc, pure_bind, simulateQ_bind,
      StateT.run'_eq,
    StateT.run_bind, run_liftComp_prob, map_bind, bind_map_left]

/-! ## The step -/

/-- The run in the form of the hybrid step of one check.
The known rows of the check under the keys `batchCheckTermKey` and `batchCheckPairKey` are read
first from the hash oracle at the cache `cache`.
Then `checkStepReal` draws the tables and runs the check on drawn values. -/
def batchCheckDrawn [SampleableType E] (D : C.Coalition) (net : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (prss : C.Party → PrssKeys C) (counts : List ℕ) (x : C.Party → List (Tuple C)) (L tg : ℕ)
        (st : net.State)
    (cache : hs.QueryCache) : ProbComp (net.State × (C.Party → Option Unit)) :=
  (simulateQ (prims.localAnswer)
    (RealNetworkRowTables.knownRowsE prims K D (RealNetworkGP.liveSet D fun i : C.Party => some i)
        (batchCheckTermKey D prss)
        (batchCheckPairKey D prss) L counts.sum >>= fun knownE =>
      RealNetworkRowTables.knownRowsB prims (E := E) D (RealNetworkGP.liveSet D fun i : C.Party => some i)
          (batchCheckTermKey D prss) (batchCheckPairKey D prss) L counts.sum >>= fun knownB =>
        RealNetworkCheckWrapper.checkStepReal prims K D (RealNetworkCheckAdversary.checkAdversary net)
            knownE knownB counts L tg x st)).run' cache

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
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E)

/-! ## The output form of the join -/

/-- The join for the batch check in its output form.
From the start cache `cache`, the outputs `batchCheckOut` of the real check on one table have
the law of the outputs of the check on drawn values with the known rows read first and the
tables `rowTables` of that table. -/
def BatchCheckJoinOut (D : C.Coalition) : Prop :=
  ∀ (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (keys : C.Party → Tsig.Keys C)
      (prss : C.Party → PrssKeys C)
    (table : HiddenCache C) (counts : List ℕ) (x : C.Party → List (Tuple C)) (L tg : ℕ)
        (st : net.State)
    (cache : hs.QueryCache),
    counts.sum ≠ 0 → (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) → PrssKeysAgree D prss →
    (simulateQ (prims.localAnswer) (batchCheckOut <$> RealNetworkCheckJoin.realCheckPhase prims K D net
        (noFunctionality) keys
        table (checkRounds counts.sum) (fun i => some i) x (batchCheckStart K x L tg) prss
            st)).run' cache =ᵈ
      (simulateQ (prims.localAnswer) (batchCheckOut <$> RealNetworkCheckJoin.drawnCheckPhase prims K D
          net L counts.sum
        (batchCheckTermKey D prss) (batchCheckPairKey D prss)
        (RealNetworkRowTables.rowTables K table (batchCheckTermKey D prss) (batchCheckPairKey D
            prss) L counts.sum)
        (checkRounds counts.sum) (fun i => some i) x (batchCheckStart K x L tg) st)).run' cache

/-- The outputs of the batch check on drawn tables, from the premise `BatchCheckJoinOut`. -/
theorem batchCheckOutputs_drawn_out [SampleableType E] (D : C.Coalition) (hjoin : BatchCheckJoinOut
    prims K D)
    (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (keys : C.Party → Tsig.Keys C)
    (prss : C.Party → PrssKeys C) (counts : List ℕ) (x : C.Party → List (Tuple C)) (L tg : ℕ)
        (st : net.State)
    (cache : hs.QueryCache) (hidden : HiddenCache C) (hpos : counts.sum ≠ 0)
    (hcounts : ∀ i, i ∉ D.1 → (x i).map (·.count) = counts) (hagree : PrssKeysAgree D prss)
    (hfresh : StreamsFresh D L prss hidden) :
    batchCheckOutputs prims K D net keys prss counts x L tg st cache hidden =ᵈ
      batchCheckDrawn prims K D net prss counts x L tg st cache := by
  obtain ⟨m, extra, h1⟩ := batchCheckOutputs_table prims K D net keys prss counts x L tg st cache
      hidden hfresh
  refine h1.trans ?_
  let Y : RealNetworkSchedule.DrawTables C E (RealNetworkSchedule.checkLabels counts.sum) →
      OracleComp (LocalSpec hs C) (net.State × (C.Party → Option Unit)) := fun t =>
    RealNetworkCheckJoin.drawnCheckPhase prims K D net L counts.sum (batchCheckTermKey D prss)
        (batchCheckPairKey D prss) t
      (checkRounds counts.sum) (fun i => some i) x (batchCheckStart K x L tg) st >>= fun r => pure
          (batchCheckOut r)
  have hY : ∀ t t', RealNetworkCheckJoin.HiddenAgree D t t' → Y t = Y t' := fun t t' h => by
    simp only [Y]
    rw [RealNetworkCheckJoin.drawnCheckPhase_hidden prims K D net L counts.sum _ _ t t' h]
  have h2 : ∀ junk vals,
      (simulateQ (prims.localAnswer) (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D net (noFunctionality)
          (checkRounds counts.sum) st
        fun i => RealNetworkTablePush.tableProgram D
          (cacheFin (rowAddr D (batchCheckTermKey D prss) (batchCheckPairKey D prss) L counts.sum)
              vals
            (cacheFin extra junk hidden)) (batchCheckProgram prims K keys prss x L tg i))).run' cache =ᵈ
      (simulateQ (prims.localAnswer) (Y (RealNetworkRowTables.rowTables K
        (cacheFin (rowAddr D (batchCheckTermKey D prss) (batchCheckPairKey D prss) L counts.sum)
            vals ∅)
        (batchCheckTermKey D prss) (batchCheckPairKey D prss) L counts.sum))).run' cache := by
    intro junk vals
    rw [batchCheckPhase_eq,
      ← hY _ _ (rowTables_hiddenAgree K D _ _ L counts.sum vals (cacheFin extra junk hidden))]
    simp only [Y, bind_pure_comp]
    exact hjoin net keys prss _ counts x L tg st cache hpos hcounts hagree
  refine (EvalDistEq.bind_right _ fun junk => EvalDistEq.bind_right _ fun vals => h2 junk
      vals).trans ?_
  refine (EvalDistEq.bind_const _ _).trans ?_
  refine (rowTablesUniform K D (batchCheckTermKey D prss) (batchCheckPairKey D prss) L counts.sum _
    (fun t => (simulateQ (prims.localAnswer) (Y t)).run' cache) fun t t' h => by rw [hY t t'
        h]).trans ?_
  rw [← drawTables_run']
  have h3 := RealNetworkCheckJoin.drawnBranch_checkStepReal prims K D net counts L tg
      (batchCheckTermKey D prss)
    (batchCheckPairKey D prss) (fun i => some i) x (batchCheckStart K x L tg) st x (fun r => pure
        (batchCheckOut r)) pure
    fun knownE knownB tables => by
      have e := drawnPhase_eq prims K D (RealNetworkCheckAdversary.checkAdversary
          net) knownE knownB tables
        (checkRounds counts.sum) x L tg st
      exact (congrArg (· >>= pure) e).trans ((bind_pure _).trans (map_eq_bind_pure_comp _ _ _)) ▸
        SameRun.refl prims _
  exact ((h3 cache).map Prod.fst).trans (evalDistEq_of_eq (congrArg
    (fun z => Prod.fst <$> (simulateQ (prims.localAnswer) z).run cache)
    (bind_congr fun knownE => bind_congr fun knownB => bind_pure _)))

/-- The accept event of the batch check on drawn tables, from the premise `BatchCheckJoinOut`. -/
theorem batchCheckAccept_drawn_out [SampleableType E] (D : C.Coalition) (hjoin : BatchCheckJoinOut
    prims K D)
    (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (keys : C.Party → Tsig.Keys C)
    (prss : C.Party → PrssKeys C) (counts : List ℕ) (x : C.Party → List (Tuple C)) (L tg : ℕ)
        (st : net.State)
    (cache : hs.QueryCache) (hidden : HiddenCache C) (hpos : counts.sum ≠ 0)
    (hcounts : ∀ i, i ∉ D.1 → (x i).map (·.count) = counts) (hagree : PrssKeysAgree D prss)
    (hfresh : StreamsFresh D L prss hidden) :
    Pr{let out ← batchCheckOutputs prims K D net keys prss counts x L tg st cache hidden}[∃ i,
        i ∉ D.1 ∧
        out.2 i = some ()] =
      Pr{let out ← batchCheckDrawn prims K D net prss counts x L tg st cache}[∃ i, i ∉ D.1 ∧ out.2
          i = some ()] :=
  (batchCheckOutputs_drawn_out prims K D hjoin net keys prss counts x L tg st cache hidden hpos
      hcounts hagree
    hfresh).prEvent_eq _

/-! ## The objects of the rows -/

/-- The known rows of the batch check under the keys `batchCheckTermKey` and `batchCheckPairKey`,
for each honest receiver. -/
def batchCheckPrefetch (D : C.Coalition) (prss : C.Party → PrssKeys C) (L count : ℕ) :
    OracleComp (LocalSpec hs C)
      ((ℕ → Shares C E × (C.Party → C.Party → ℕ → E)) × (Shares C Bit ×
          (C.Party → C.Party → ℕ → Bit))) :=
  RealNetworkRowTables.knownRowsE prims K D (RealNetworkGP.liveSet D fun i : C.Party => some i)
      (batchCheckTermKey D prss)
      (batchCheckPairKey D prss) L count >>= fun knownE =>
    RealNetworkRowTables.knownRowsB prims (E := E) D (RealNetworkGP.liveSet D fun i : C.Party => some i)
        (batchCheckTermKey D prss) (batchCheckPairKey D
            prss) L count >>= fun knownB => pure (knownE, knownB)

/-- The known rows `known` are the values of the prefetch at the cache `s`.
A new prefetch from `s` makes no new cell and returns `known`. -/
def PrefetchAt (D : C.Coalition) (prss : C.Party → PrssKeys C) (L count : ℕ) (s : hs.QueryCache)
    (known : (ℕ → Shares C E × (C.Party → C.Party → ℕ → E)) × (Shares C Bit ×
        (C.Party → C.Party → ℕ → Bit))) :
    Prop :=
  (simulateQ (prims.localAnswer) (batchCheckPrefetch prims K D prss L count)).run s = pure (known, s)

/-- The local oracles with each stream position whose key has a cell in the cache `s` answered from
that cell.
Each other query does not change. -/
def freezeLocal (s : hs.QueryCache) : QueryImpl (LocalSpec hs C) (OracleComp
    (LocalSpec hs C)) := fun t =>
  match t with
  | .inr (.inr x) =>
      match s (prims.streamCell x.1.2) with
      | some u => pure (prims.aes.eval (prims.decode x.1.2 u) x.2)
      | none => (query (spec := LocalSpec hs C) (.inr (.inr x)) : OracleComp (LocalSpec hs C) Bit)
  | t => (query (spec := LocalSpec hs C) t : OracleComp (LocalSpec hs C) _)

/-- The roles with the map `m` on the local queries of each honest operator. -/
def mapRolesLocal (m : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C))) : Roles
    (RoSpec hs C) (OracleComp (LocalSpec hs C)) :=
  ⟨fun oa => oa, fun oa => simulateQ m oa⟩

/-- The map `m` on the local queries of a program.
The other queries do not change. -/
def partyMap {κ : Type} {G : OracleSpec κ} (m : QueryImpl (LocalSpec hs C) (OracleComp
    (LocalSpec hs C))) :
    QueryImpl (PartySpec (RoSpec hs C) C E G) (OracleComp (PartySpec
        (RoSpec hs C) C E G)) := fun t =>
  match t with
  | .inl (.inl t) => RealNetworkTablePush.partyLift (m t)
  | t => (query (spec := PartySpec (RoSpec hs C) C E G) t : OracleComp (PartySpec (RoSpec hs C) C E G) _)

/-- The program `p` with the map `m` on its local queries. -/
def mapProgram {κ : Type} {G : OracleSpec κ} (m : QueryImpl (LocalSpec hs C) (OracleComp
    (LocalSpec hs C))) {α : Type}
    (p : PartyM (RoSpec hs C) C E G α) : PartyM (RoSpec hs C) C E G α :=
  OptionT.mk (simulateQ (partyMap m) p.run)

/-- The program `p` with its hidden streams read from the table `table` and its other streams read
from the cells of the cache `s`. -/
def freezeProgram (D : C.Coalition) (s : hs.QueryCache) (table : HiddenCache C) {α : Type}
    (p : PartyM (RoSpec hs C) C E RealSpec α) : PartyM (RoSpec hs C) C E RealSpec α :=
  mapProgram (freezeLocal prims s) (RealNetworkTablePush.tableProgram D table p)

/-- The building blocks `B` with `freezeProgram` on each call. -/
def freezeBlocks (D : C.Coalition) (s : hs.QueryCache) (table : HiddenCache C)
    (B : CheckBuildingBlocks (RoSpec hs C) C E RealSpec) : CheckBuildingBlocks
        (RoSpec hs C) C E RealSpec where
  coin n := StateT.mk fun st => freezeProgram prims D s table ((B.coin n).run st)
  extendMult products := StateT.mk fun st => freezeProgram prims D s table
      ((B.extendMult products).run st)
  randElements n := StateT.mk fun st => freezeProgram prims D s table ((B.randElements n).run st)
  randBits n := StateT.mk fun st => freezeProgram prims D s table ((B.randBits n).run st)

/-- The PRSS output `o` at its first `n` positions, with the state after it. -/
def clipRun {R : Type} [Zero R] (n : ℕ) (r : PrssOutput C R × RunState C) : PrssOutput C R ×
    RunState C :=
  (clipOutput n r.1, r.2)

/-- Two families of building blocks agree on the calls that a check of the count `count` from the
label `L` makes. Coins and calls of `extendMult` agree at each offset below `checkLabels count`.
Draws of two elements agree at their first two positions, and a draw of 256 bits agrees at the
offset `2 * halvings count + 3`. -/
structure BlocksAgree {κ : Type} {G : OracleSpec κ} (L count : ℕ) (B B' : CheckBuildingBlocks
    (RoSpec hs C) C E G) : Prop where
  coin : ∀ st : RunState C, L ≤ st.label → st.label - L < RealNetworkSchedule.checkLabels count →
    RealNetworkCheckStream.checkStream (halvings count) (st.label - L) = 1 → (B.coin 2).run st =
        (B'.coin 2).run st
  extendMult : ∀ (st : RunState C) (products : List (Product C E)), products.length = 2 → L ≤
      st.label →
    st.label - L < RealNetworkSchedule.checkLabels count → RealNetworkCheckStream.checkStream
        (halvings count) (st.label - L) = 0 →
    (B.extendMult products).run st = (B'.extendMult products).run st
  randElements : ∀ st : RunState C, L ≤ st.label → st.label - L < RealNetworkSchedule.checkLabels
      count →
    RealNetworkCheckStream.checkStream (halvings count) (st.label - L) = 1 →
    clipRun 2 <$> (B.randElements 2).run st = clipRun 2 <$> (B'.randElements 2).run st
  randBits : ∀ st : RunState C, st.label = L + (2 * halvings count + 3) →
    clipRun 256 <$> (B.randBits 256).run st = clipRun 256 <$> (B'.randBits 256).run st

/-! ## The rows -/

variable (C E) in
/-- The adversary `checkAdversary net` of a network with no leak runs each phase as `net`. -/
def CheckAdversaryPhase (D : C.Coalition) : Prop :=
  ∀ (net : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (fuel : ℕ) (st : net.State) {α : Type}
    (p : C.Party → PartyM (RoSpec hs C) C E RealSpec α),
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D (RealNetworkCheckAdversary.checkAdversary
        net) (noFunctionality) fuel st p =
      hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D net (noFunctionality) fuel st p

/-- At each outcome of the prefetch, with its next cache `r.2`, the known rows are the values of the
prefetch at `r.2`. -/
def PrefetchKnownRows (D : C.Coalition) : Prop :=
  ∀ (prss : C.Party → PrssKeys C) (L count : ℕ) (cache : hs.QueryCache),
    ∀ r ∈ support ((simulateQ (prims.localAnswer) (batchCheckPrefetch prims K D prss L count)).run cache),
      PrefetchAt prims K D prss L count r.2 r.1

/-- Two implementations that agree on each state of an invariant, which the first keeps, give the
same run from each state of the invariant.
It is `map_run_simulateQ_eq_of_query_map_eq_inv'` of VCV-io with the identity projection. -/
def SameRunOfInvariant : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} {σ α : Type} (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (inv : σ → Prop), (∀ t s, inv s → ∀ y ∈ support ((impl₁ t).run s), inv y.2) →
    (∀ t s, inv s → (impl₁ t).run s = (impl₂ t).run s) →
    ∀ (oa : OracleComp spec α) (s : σ), inv s → (simulateQ impl₁ oa).run s =
        (simulateQ impl₂ oa).run s

variable (C E) in
/-- A map of the local queries of the honest operators moves from the roles into each honest
program.
It is `tablePush` for each map. -/
def LocalMapPush (D : C.Coalition) : Prop :=
  ∀ (m : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C))) {O Lk Rk α : Type}
      (A : HybridAdversary (RoSpec hs C) C E Lk Rk)
    (F : Functionality (RoSpec hs C) C PEmpty O Lk Rk) (fuel : ℕ) (st : A.State)
        (p : C.Party → PartyM (RoSpec hs C) C E (CallSpec PEmpty O) α),
    hybridExecutePhase (mapRolesLocal m) D A F fuel st p = hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel
        st fun i => mapProgram m (p i)

/-- From each cache above `s'`, a phase has the law of the phase whose honest stream reads under a
key with a cell in `s'` are answered from that cell.
The calls of the adversary do not change.
The next cache is kept. -/
def CachedStreamReads (D : C.Coalition) : Prop :=
  ∀ {O Lk Rk α : Type} (A : HybridAdversary (RoSpec hs C) C E Lk Rk) (F : Functionality
      (RoSpec hs C) C PEmpty O Lk Rk) (fuel : ℕ)
    (st : A.State) (p : C.Party → PartyM (RoSpec hs C) C E (CallSpec PEmpty O) α)
        (s' s : hs.QueryCache), s' ≤ s →
    (simulateQ (prims.localAnswer) (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st p)).run s =ᵈ
      (simulateQ (prims.localAnswer) (hybridExecutePhase (mapRolesLocal
          (freezeLocal prims s')) D A F fuel st p)).run s

/-- From a state with the label `L`, the check calls its building blocks only where `BlocksAgree`
compares them. So blocks that agree with the blocks on drawn values there give the same run,
with the same end state. -/
def CheckLabelRange (D : C.Coalition) : Prop :=
  ∀ (ctx : Context C) (L : ℕ) (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) {m : ℕ}
        (tables : RealNetworkSchedule.DrawTables C E m)
    (i : C.Party) (B : CheckBuildingBlocks (RoSpec hs C) C E RealSpec) (tuples : List (Tuple C))
        (rs : RunState C),
    (tuples.map (·.count)).sum ≠ 0 → rs.label = L →
    BlocksAgree L (tuples.map (·.count)).sum B (RealNetworkSchedule.drawnCheckBuildingBlocks prims K D L
        knownE knownB tables i) →
    (check prims.hash K ctx B tuples).run rs =
      (check prims.hash K ctx (RealNetworkSchedule.drawnCheckBuildingBlocks prims K D L knownE knownB tables i)
          tuples).run rs

/-- `freezeProgram` of a check is the check on the building blocks with `freezeProgram`.
The body of the check reads no stream. -/
def FreezeCheck (D : C.Coalition) : Prop :=
  ∀ (s : hs.QueryCache) (table : HiddenCache C) (ctx : Context C) (B : CheckBuildingBlocks
      (RoSpec hs C) C E RealSpec)
    (tuples : List (Tuple C)) (rs : RunState C),
    freezeProgram prims D s table ((check prims.hash K ctx B tuples).run rs) =
      (check prims.hash K ctx (freezeBlocks prims D s table B) tuples).run rs

variable (C E) in
/-- The body of the check reads only the operator of its context. -/
def CheckBodyLocal : Prop :=
  ∀ {κ : Type} {G : OracleSpec κ} (K : Constants C E) (ctx : Context C) (B : CheckBuildingBlocks
      (RoSpec hs C) C E G)
    (tuples : List (Tuple C)), check prims.hash K ctx B tuples = check prims.hash K (localContext ctx.self) B tuples

/-- At the known rows of a cache, the real building blocks of an honest operator with
`freezeProgram` agree with the blocks on drawn values with the tables `rowTables`.
The outputs of the two draws agree at the positions that the check reads. -/
def KnownRowsAgree (D : C.Coalition) : Prop :=
  ∀ (keys : C.Party → Tsig.Keys C) (prss : C.Party → PrssKeys C) (table : HiddenCache C)
      (L count : ℕ)
    (s : hs.QueryCache) (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (i : C.Party),
    count ≠ 0 → i ∉ D.1 → PrssKeysAgree D prss → PrefetchAt prims K D prss L count s
        (knownE, knownB) →
    BlocksAgree L count (freezeBlocks prims D s table (realCheckBuildingBlocks prims.hash K
        (batchCheckContext keys prss i)))
      (RealNetworkSchedule.drawnCheckBuildingBlocks prims K D L knownE knownB
        (RealNetworkRowTables.rowTables K table (batchCheckTermKey D prss) (batchCheckPairKey D
            prss) L count) i)

/-- A prefetch in front of a run with its result unused does not change the law of the result of the
run. -/
def PrefetchUnused (D : C.Coalition) : Prop :=
  ∀ (prss : C.Party → PrssKeys C) (L count : ℕ) {β : Type} (R : OracleComp (LocalSpec hs C) β)
      (cache : hs.QueryCache),
    (simulateQ (prims.localAnswer) R).run' cache =ᵈ
      (simulateQ (prims.localAnswer) (batchCheckPrefetch prims K D prss L count >>= fun _ =>
          R)).run' cache

/-! ## The short rows -/

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `CheckAdversaryPhase` holds. -/
theorem checkAdversaryPhase (D : C.Coalition) : CheckAdversaryPhase (hs := hs) C E D := by
  intro net fuel st α p
  obtain ⟨⟨State, start, round⟩, answer⟩ := net
  obtain rfl : answer = fun s l => pure (s, PEmpty.elim l) := funext fun _ => funext fun l => l.elim
  rfl

/-- `SameRunOfInvariant` holds. -/
theorem sameRunOfInvariant : SameRunOfInvariant := by
  intro ι spec σ α impl₁ impl₂ inv hinv h oa s hs
  have e := map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ impl₂ inv id hinv
    (fun t s hs => by simpa using h t s hs) oa s hs
  simpa using e

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `CheckBodyLocal` holds. -/
theorem checkBodyLocal : CheckBodyLocal C E prims := by
  intro ι G K ctx B tuples
  obtain ⟨self, keys, prss⟩ := ctx
  rfl

/-- `PrefetchUnused` holds.
It is `unused_run_drop`. -/
theorem prefetchUnused (D : C.Coalition) : PrefetchUnused prims K D := fun prss L count _ R cache =>
  (RealNetworkCheckJoin.unused_run_drop prims (batchCheckPrefetch prims K D prss L count) R cache).symm

/-! ## The assembly -/

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The map form of a program commutes with a bind.
It is `tableProgram_bind` for each map. -/
theorem mapProgram_bind {κ : Type} {G : OracleSpec κ} (m : QueryImpl (LocalSpec hs C) (OracleComp
    (LocalSpec hs C)))
    {α β : Type} (p : PartyM (RoSpec hs C) C E G α) (f : α → PartyM (RoSpec hs C) C E G β) :
    mapProgram m (p >>= f) = mapProgram m p >>= fun a => mapProgram m (f a) := by
  unfold mapProgram
  apply OptionT.ext
  simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, simulateQ_bind]
  refine bind_congr fun o => ?_
  cases o <;> simp only [Option.elim_none, Option.elim_some, simulateQ_pure]

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The map form of a program commutes with a map of the result. -/
theorem mapProgram_map {κ : Type} {G : OracleSpec κ} (m : QueryImpl (LocalSpec hs C) (OracleComp
    (LocalSpec hs C)))
    {α β : Type} (p : PartyM (RoSpec hs C) C E G α) (f : α → β) : mapProgram m
        (f <$> p) = f <$> mapProgram m p := by
  rw [map_eq_bind_pure_comp, mapProgram_bind, map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  unfold mapProgram
  apply OptionT.ext
  simp

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `freezeProgram` commutes with a map of the result. -/
theorem freezeProgram_map (D : C.Coalition) (s : hs.QueryCache) (table : HiddenCache C) {α β : Type}
    (p : PartyM (RoSpec hs C) C E RealSpec α) (f : α → β) :
    freezeProgram prims D s table (f <$> p) = f <$> freezeProgram prims D s table p := by
  unfold freezeProgram
  rw [tableProgram_map, mapProgram_map]

/-- The rows give `BatchCheckJoinOut`. -/
theorem batchCheckJoinOut_of_rows (D : C.Coalition) (h2 : PrefetchKnownRows prims K D) (h4
    : LocalMapPush (hs := hs) C E D)
    (h5 : CachedStreamReads (E := E) prims D) (h6 : CheckLabelRange prims K D) (h7 : FreezeCheck prims K
        D) (h8 : KnownRowsAgree prims K D) :
    BatchCheckJoinOut prims K D := by
  intro net keys prss table counts x L tg st cache hpos hcounts hagree
  rw [← batchCheckPhase_eq]
  have hR : batchCheckOut <$> RealNetworkCheckJoin.drawnCheckPhase prims K D net L counts.sum
      (batchCheckTermKey D prss) (batchCheckPairKey D prss)
      (RealNetworkRowTables.rowTables K table (batchCheckTermKey D prss) (batchCheckPairKey D prss)
          L counts.sum)
      (checkRounds counts.sum) (fun i => some i) x (batchCheckStart K x L tg) st =
      batchCheckPrefetch prims K D prss L counts.sum >>= fun r =>
        hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D net (noFunctionality) (checkRounds counts.sum) st
          (RealNetworkSchedule.drawnCheckAt prims K D L tg r.1 r.2
            (RealNetworkRowTables.rowTables K table (batchCheckTermKey D prss)
                (batchCheckPairKey D prss) L counts.sum) x) := by
    unfold RealNetworkCheckJoin.drawnCheckPhase batchCheckPrefetch
    simp only [map_bind, bind_assoc, pure_bind]
    refine bind_congr fun knownE => ?_
    erw [map_bind]
    refine bind_congr fun knownB => ?_
    rw [← checkAdversaryPhase D net]
    exact (drawnPhase_eq prims K D (RealNetworkCheckAdversary.checkAdversary net) knownE knownB _ _ x L tg
        st).symm
  rw [hR]
  refine (prefetchUnused prims K D prss L counts.sum _ cache).trans ?_
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
  have hp := h2 prss L counts.sum cache r hr
  refine ((h5 net (noFunctionality) (checkRounds counts.sum) st _ r.2 r.2 le_rfl).map
      Prod.fst).trans ?_
  rw [h4]
  refine evalDistEq_of_eq (congrArg (fun z => Prod.fst <$> (simulateQ
      (prims.localAnswer) z).run r.2)
    (executePhase_congr _ _ _ _ _ _ _ fun i hi => ?_))
  change freezeProgram prims D r.2 table (batchCheckProgram prims K keys prss x L tg i) = _
  unfold batchCheckProgram RealNetworkSchedule.drawnCheckAt
  rw [StateT.run'_eq, StateT.run'_eq, freezeProgram_map, h7, checkBodyLocal]
  congr 1
  have h6' := h6 (localContext i) L r.1.1 r.1.2
    (RealNetworkRowTables.rowTables K table (batchCheckTermKey D prss) (batchCheckPairKey D prss) L
        counts.sum) i
    (freezeBlocks prims D r.2 table (realCheckBuildingBlocks prims.hash K (batchCheckContext keys prss i))) (x
        i)
    ⟨filledHistory K i (x i), L, tg⟩
  rw [hcounts i hi] at h6'
  exact h6' hpos rfl (h8 keys prss table L counts.sum r.2 r.1.1 r.1.2 i hpos hi hagree hp)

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
attribute [local irreducible] MonadAttach.support

section Push

/-! The steps below are the steps of `tablePush` with the map `m` in the place of the table. -/

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {κ : Type} {G : OracleSpec κ}
  (m : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C)))

/-- A stopped program with the map `m` in its rest. -/
def Step.mapLocal {α : Type} : Step (RoSpec hs C) C E G α → Step (RoSpec hs C) C E G α
  | .done out => .done out
  | .wait outbox resume => .wait outbox fun inbox => simulateQ (partyMap m) (resume inbox)
  | .call input resume => .call input fun r => simulateQ (partyMap m) (resume r)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem advance_mapLocal {α : Type} (p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α)) :
    advance (simulateQ (partyMap m) p) = Step.mapLocal m <$> simulateQ m (advance p) := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map]
    rcases t with (q | outbox) | input
    · change advance (RealNetworkTablePush.partyLift (C := C) (E := E) (G := G) (m q) >>= _) =
        Step.mapLocal m <$> simulateQ m
          (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) q) >>= fun r => advance (k r))
      rw [advance_liftComp_bind, simulateQ_bind, simulateQ_spec_query, map_bind]
      exact bind_congr ih
    · rfl
    · rfl

section Step

variable {α : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Step.outbox_mapLocal (s : Step (RoSpec hs C) C E G α) :
    (Step.mapLocal m s).outbox = s.outbox := by
  cases s <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Step.delivered_mapLocal (s : Step (RoSpec hs C) C E G α) :
    (Step.mapLocal m s).delivered = s.delivered := by
  rcases s with (_ | _) | _ | _ <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Step.callInput_mapLocal (s : Step (RoSpec hs C) C E G α) :
    (Step.mapLocal m s).callInput = s.callInput := by
  cases s <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Step.isDone_mapLocal (s : Step (RoSpec hs C) C E G α) :
    (Step.mapLocal m s).isDone = s.isDone := by
  cases s <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem Step.output_mapLocal (s : Step (RoSpec hs C) C E G α) :
    (Step.mapLocal m s).output = s.output := by
  cases s <;> rfl

end Step

section Rounds

variable (D : C.Coalition) {O L R α : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem startSteps_mapLocal (p : C.Party → PartyM (RoSpec hs C) C E (CallSpec PEmpty O) α) :
    startSteps ThresholdLeanXmss.Dkg.publicRoles D (fun i => mapProgram m (p i)) =
      (fun steps i => Step.mapLocal m (steps i)) <$> startSteps (mapRolesLocal m) D p := by
  unfold startSteps
  have h : ∀ i : C.Party, (if i ∈ D.1 then pure (Step.done none) else
        ThresholdLeanXmss.Dkg.publicRoles.honest (advance (mapProgram m (p i)).run)) =
      ((if i ∈ D.1 then pure (Step.done none) else (mapRolesLocal m).honest (advance (p i).run)) >>=
        fun s => pure (Step.mapLocal m s)) := by
    intro i
    split_ifs
    · simp [Step.mapLocal]
    · simp only [ThresholdLeanXmss.Dkg.publicRoles, mapRolesLocal, mapProgram, OptionT.run_mk, advance_mapLocal,
        map_eq_bind_pure_comp]
      rfl
  simp only [h]
  rw [sequenceFin_bind_pure, map_eq_bind_pure_comp]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem stepRound_mapLocal (A : HybridAdversary (RoSpec hs C) C E L R) (F : Functionality
    (RoSpec hs C) C PEmpty O L R) (state : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E (CallSpec PEmpty O) α) :
    hybridStepRound ThresholdLeanXmss.Dkg.publicRoles D A F state (fun i => Step.mapLocal m (steps i)) =
      (fun r => (r.1, (fun i => Step.mapLocal m (r.2.1 i)), r.2.2)) <$>
        hybridStepRound (mapRolesLocal m) D A F state steps := by
  have hno : ¬ ∃ i, i ∉ D.1 ∧ (steps i).callInput.isSome := by
    rintro ⟨i, -, h⟩
    obtain ⟨x, -⟩ := Option.isSome_iff_exists.1 h
    exact x.elim
  unfold hybridStepRound
  simp only [Step.callInput_mapLocal, Step.isDone_mapLocal, Step.outbox_mapLocal,
      Step.delivered_mapLocal]
  rw [ite_eq_right fun h => hno h.1, ite_eq_right fun h => hno h.1]
  simp only [map_bind, map_pure]
  refine bind_congr fun r => ?_
  rw [sequenceFin_map_bind (g := Step.mapLocal m) (k := fun steps' => pure (r.1, steps', r.2))]
  congr 2
  funext j
  cases hs : steps j with
  | done out => simp [Step.mapLocal]
  | wait outbox resume =>
    simp only [Step.mapLocal]
    split_ifs
    · simp [Step.mapLocal]
    · simp only [ThresholdLeanXmss.Dkg.publicRoles, mapRolesLocal, advance_mapLocal]
  | call input resume => simp [Step.mapLocal]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem executeRounds_mapLocal (A : HybridAdversary (RoSpec hs C) C E L R) (F : Functionality
    (RoSpec hs C) C PEmpty O L R) :
    ∀ (fuel : ℕ) (state : A.State) (steps : C.Party → Step (RoSpec hs C) C E (CallSpec PEmpty O) α),
    hybridExecuteRounds ThresholdLeanXmss.Dkg.publicRoles D A F fuel state (fun i => Step.mapLocal m (steps i)) =
      hybridExecuteRounds (mapRolesLocal m) D A F fuel state steps
  | 0, state, steps => by simp [hybridExecuteRounds, Step.output_mapLocal]
  | fuel + 1, state, steps => by
    simp only [hybridExecuteRounds, Step.isDone_mapLocal]
    split_ifs
    · simp [Step.output_mapLocal]
    · rw [stepRound_mapLocal, bind_map_left]
      refine bind_congr fun r => ?_
      exact executeRounds_mapLocal A F fuel r.1 r.2.1

end Rounds

end Push

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `LocalMapPush` holds. -/
theorem localMapPush (D : C.Coalition) : LocalMapPush (hs := hs) C E D := by
  intro m O L R α A F fuel st p
  unfold hybridExecutePhase
  rw [startSteps_mapLocal, bind_map_left]
  exact bind_congr fun steps => (executeRounds_mapLocal m D A F fuel st steps).symm

variable (prims : Primitives hs C)

/-- The world with `freezeLocal` on the free copy.
The counted copy answers as in `worldAnswer`. -/
def freezeWorld (s' : hs.QueryCache) : QueryImpl (WorldSpec (RoSpec hs C))
    (StateT hs.QueryCache ProbComp) :=
  (prims.localAnswer + prims.programAnswer : QueryImpl (SimulatorSpec (RoSpec hs C)) _) +
    fun t => simulateQ (prims.localAnswer) (freezeLocal prims s' t)

/-- On the world, `freezeWorld` gives the roles of `mapRolesLocal` with `freezeLocal`. -/
theorem mapRoles_freezeWorld (s' : hs.QueryCache) :
    mapRoles (freezeWorld prims s') worldRoles =
      mapRoles (prims.localAnswer) (mapRolesLocal (freezeLocal prims s')) := by
  unfold mapRoles
  congr 1
  · funext β oa
    change simulateQ (freezeWorld prims s') (counted (ofLocal oa)) =
      simulateQ (prims.localAnswer) oa
    rw [← simulateQ_world_adversary' prims oa]
    change _ = simulateQ (prims.worldAnswer) (counted (ofLocal oa))
    rw [freezeWorld, simulateQ_counted, Primitives.worldAnswer, simulateQ_counted]
  · funext β oa
    change simulateQ (freezeWorld prims s') (free oa) =
      simulateQ (prims.localAnswer) (simulateQ (freezeLocal prims s') oa)
    rw [freezeWorld, simulateQ_free, ← QueryImpl.simulateQ_compose]
    rfl

/-- On each cache above `s'`, each query of the world has the same run under `worldAnswer` and under
`freezeWorld`. -/
theorem worldAnswer_run_eq_freezeWorld (s' s : hs.QueryCache) (hle : s' ≤ s) (t : (WorldSpec
    (RoSpec hs C)).Domain) :
    (prims.worldAnswer t).run s = (freezeWorld prims s' t).run s := by
  rcases t with (t | t) | t
  · rfl
  · rfl
  · change (prims.localAnswer t).run s = (simulateQ (prims.localAnswer)
      (freezeLocal prims s' t)).run s
    rcases t with n | q | x
    · exact congrArg (fun z => StateT.run z s) ((simulateQ_query _ _).trans (id_map _)).symm
    · exact congrArg (fun z => StateT.run z s) ((simulateQ_query _ _).trans (id_map _)).symm
    · have hfix : ¬ IsFixed prims (prims.streamCell x.1.2) := by
        simp [IsFixed, prims.fixed_setupCell]
      rcases h : s' (prims.streamCell x.1.2) with _ | u
      · have e : freezeLocal prims s' (.inr (.inr x)) = query (spec := LocalSpec hs C) (.inr
          (.inr x)) := by
          simp only [freezeLocal, h]
        rw [e]
        exact congrArg (fun z => StateT.run z s) ((simulateQ_query _ _).trans (id_map _)).symm
      · have e : freezeLocal prims s' (.inr (.inr x)) = pure (prims.aes.eval
          (prims.decode x.1.2 u) x.2) := by
          simp only [freezeLocal, h]
        rw [e, simulateQ_pure, StateT.run_pure]
        change (prims.prgAnswer x).run s = _
        rw [Primitives.prgAnswer, StateT.run_bind, hashAnswer_run_cached prims hfix (hle h), pure_bind]
        rfl

omit [Field E] [Algebra Bit E] in
/-- `CachedStreamReads` holds.
The two runs are equal. -/
theorem cachedStreamReads (D : C.Coalition) : CachedStreamReads (E := E) prims D := by
  intro O Lk Rk α A F fuel st p s' s hle
  refine evalDistEq_of_eq ?_
  have h1 : simulateQ (prims.localAnswer) (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st p) =
      simulateQ (prims.worldAnswer) (hybridExecutePhase worldRoles D A F fuel st p) := by
    rw [simulateQ_executePhase_mapRoles, simulateQ_executePhase_mapRoles, mapRoles_world]
  have h2 : simulateQ (prims.localAnswer) (hybridExecutePhase (mapRolesLocal
      (freezeLocal prims s')) D A F fuel st p) =
      simulateQ (freezeWorld prims s') (hybridExecutePhase worldRoles D A F fuel st p) := by
    rw [simulateQ_executePhase_mapRoles, simulateQ_executePhase_mapRoles, mapRoles_freezeWorld]
  rw [h1, h2]
  exact sameRunOfInvariant (prims.worldAnswer) (freezeWorld prims s') (fun s => s' ≤ s)
    (fun t s hs y hy => hs.trans (grows_worldAnswer prims t s y hy))
    (fun t s hs => worldAnswer_run_eq_freezeWorld prims s' s hs t) _ s hle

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
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

/-- Each step of `impl` gives its result again from each cache that contains its next cache, and it
keeps that cache. -/
def Replays {κ : Type} {spec : OracleSpec κ} (impl : QueryImpl spec
    (StateT hs.QueryCache ProbComp)) : Prop :=
  ∀ t s, ∀ z ∈ support ((impl t).run s), ∀ s', z.2 ≤ s' → (impl t).run s' = pure (z.1, s')

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A run of an implementation that grows the cache and replays each step gives its result again
from each cache that contains its next cache, and it keeps that cache. -/
theorem replay_simulateQ {κ : Type} {spec : OracleSpec κ}
    {impl : QueryImpl spec (StateT hs.QueryCache ProbComp)}
    (hgrow : Grows impl) (hreplay : Replays impl) {α : Type} (oa : OracleComp spec α) :
    ∀ s, ∀ z ∈ support ((simulateQ impl oa).run s), ∀ s', z.2 ≤ s' →
      (simulateQ impl oa).run s' = pure (z.1, s') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz s' _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
    subst hz
    rfl
  | query_bind t k ih =>
    intro s z hz s' hs'
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map,
      StateT.run_bind, support_bind, Set.mem_iUnion] at hz ⊢
    obtain ⟨p, hp, hz⟩ := hz
    rw [hreplay t s p hp s' ((Grows.simulateQ hgrow (k p.1) p.2 z hz).trans hs'), pure_bind]
    exact ih p.1 p.2 z hz s' hs'

omit [Field E] [Algebra Bit E] in
/-- A query of `H` gives its answer again from each cache that contains its next cache. -/
theorem replays_hashAnswer (prims : Primitives hs C) : Replays (prims.hashAnswer) := by
  intro q s z hz s' hs'
  by_cases hq : IsFixed prims q
  · obtain ⟨u, hm⟩ := Option.isSome_iff_exists.mp hq
    rw [hashAnswer_of_isFixed prims hm, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hashAnswer_of_isFixed prims hm, StateT.run_pure, hz]
  · exact hashAnswer_run_cached prims hq (hs' (hashAnswer_cached prims hq s z hz))

omit [Field E] [Algebra Bit E] in
/-- The queries of `H` and `PRG` give their answers again from each cache that contains their next
cache. -/
theorem replays_roAnswer (prims : Primitives hs C) :
    Replays (prims.hashAnswer + prims.prgAnswer) := by
  rintro (q | x) s z hz s' hs'
  · exact replays_hashAnswer prims q s z hz s' hs'
  · change (prims.prgAnswer x).run s' = _
    change z ∈ support ((prims.prgAnswer x).run s) at hz
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz ⊢
    obtain ⟨p, hp, rfl⟩ := hz
    rw [replays_hashAnswer prims _ s p hp s' hs', pure_bind]

omit [Field E] [Algebra Bit E] in
/-- The queries of `H` and `PRG` only add cells to the cache. -/
theorem grows_roAnswer (prims : Primitives hs C) : Grows (prims.hashAnswer + prims.prgAnswer) := by
  rintro (q | x) s z hz
  · exact grows_hashAnswer prims q s z hz
  · change z ∈ support ((prims.prgAnswer x).run s) at hz
    simp only [Primitives.prgAnswer, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact grows_hashAnswer prims _ s p hp

/-- `knownStreams` with a draw on the oracles `RoSpec`. -/
def knownStreamsRo {R : Type} [Zero R] (D : C.Coalition) (receivers : Finset C.Party)
    (draw : KeyName C → Seed → ℕ → ℕ → ℕ → OracleComp (RoSpec hs C) (ℕ → R))
    (term : C.Term → Seed) (pair : C.Pair → Seed) (ρ idx count : ℕ) :
    OracleComp (RoSpec hs C) (Shares C R × (C.Party → C.Party → ℕ → R)) := do
  let r ← C.terms.mapM fun T =>
    if KnownTo D.1 T ∧ ∃ i ∈ receivers, i ∉ D.1 ∧ i ∈ C.holders T then
      draw (.term T) (term T) ρ idx count
    else pure fun _ => 0
  let Z ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 ∧ i ∈ receivers then
      let p := C.pairOf i j (fun e => h.2.1 (e ▸ h.1))
      draw (.pair p) (pair p) ρ idx count
    else pure fun _ => 0
  pure (fun T g => if g < count then (r.getD (C.terms.idxOf T) fun _ => 0) g else 0,
    fun j i g => if g < count then ((Z.getD j.val []).getD i.val fun _ => 0) g else 0)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A codec whose draws are lifted draws on `RoSpec` gives lifted known streams. -/
theorem knownStreams_eq_liftComp {R : Type} [Zero R] (D : C.Coalition)
    (receivers : Finset C.Party) (codec : Codec (RoSpec hs C) C E R)
    (draw : KeyName C → Seed → ℕ → ℕ → ℕ → OracleComp (RoSpec hs C) (ℕ → R))
    (hdraw : ∀ name key ρ idx count,
      codec.draw name key ρ idx count = liftComp (draw name key ρ idx count) (LocalSpec hs C))
    (term : C.Term → Seed) (pair : C.Pair → Seed) (ρ idx count : ℕ) :
    knownStreams D receivers codec term pair ρ idx count =
      liftComp (knownStreamsRo D receivers draw term pair ρ idx count) (LocalSpec hs C) := by
  simp only [knownStreams, knownStreamsRo, liftComp_bind, liftComp_pure, liftComp_mapM_local,
    apply_ite (fun x => liftComp x (LocalSpec hs C)), apply_dite (fun x => liftComp x (LocalSpec hs C)),
    hdraw]

variable (prims : Primitives hs C) (K : Constants C E)

/-- The prefetch from the next cache of a prefetch returns the same rows and keeps the cache. -/
theorem prefetchKnownRows (D : C.Coalition) : PrefetchKnownRows prims K D := by
  intro prss L count cache r hr
  have e : batchCheckPrefetch prims K D prss L count = liftComp
      ((fun rows n => rows.getD n (fun _ _ => 0, fun _ _ _ => 0)) <$>
        (List.range (RealNetworkSchedule.checkLabels count)).mapM (fun n =>
          knownStreamsRo D (RealNetworkGP.liveSet D fun i : C.Party => some i)
            (roElementDraw (hs := hs) K)
            (batchCheckTermKey D prss) (batchCheckPairKey D prss) (L + n)
            (RealNetworkCheckStream.checkStream (halvings count) n) 2) >>= fun knownE =>
        knownStreamsRo D (RealNetworkGP.liveSet D fun i : C.Party => some i)
            (roPrgBits (hs := hs))
            (batchCheckTermKey D prss) (batchCheckPairKey D prss) (L +
                (2 * halvings count + 3)) 2 256 >>= fun knownB =>
          pure (knownE, knownB)) (LocalSpec hs C) := by
    simp only [batchCheckPrefetch, RealNetworkRowTables.knownRowsE,
        RealNetworkRowTables.knownRowsB, liftComp_self,
        knownStreams_eq_liftComp D _ (elementCodec prims.hash K) _ (elementDraw_prgHash prims K),
        knownStreams_eq_liftComp D _ (bitCodec prims.hash) _ (bitDraw_prgHash prims),
        liftComp_bind, liftComp_map, liftComp_pure, liftComp_mapM_local]
  unfold PrefetchAt
  rw [e, simulateQ_localAnswer_liftComp] at hr ⊢
  exact replay_simulateQ (grows_roAnswer prims) (replays_roAnswer prims) _ cache r hr r.2 le_rfl

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
