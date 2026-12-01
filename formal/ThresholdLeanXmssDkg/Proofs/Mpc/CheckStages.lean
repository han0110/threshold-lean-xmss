module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check

/-!
# The final segment and the halving loop of the check

The programs of the final segment and of the halving loop of the check (GS20, Protocol 14) at
one operator, and the runs of these phases after a common challenge
(`executePhase_afterChallenge_common`, `executePhase_afterChallenge_common'`).
The lemmas give the form of each step, its outputs, and the case of an operator that misses an
input.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Stages

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E] (prims : Primitives hs C)
attribute [local instance] inhabitedField

/-! ## The final segment of the check -/

/-- The check after the masked multiplication of the randomization. -/
def finalRest (K : Constants C E) (i : C.Party) (a b d : E) (w q : Shares C E) :
    RunM (RoSpec hs C) C E (CheckSpec C E) Unit := do
  let salts ← (hybridCheckBuildingBlocks prims.hash K i).randBits 256
  compareDigests prims.hash (localContext i) salts.1
  finalAfterDigests prims K i (conv K (localContext i) w 0) (conv K (localContext i) w 1) a b d
    (conv K (localContext i) q 0) (conv K (localContext i) q 1)

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem finalStep_eq (K : Constants C E) (i : C.Party) (Av Bv : ℕ → E) (V : E) (A B : C.Party → E)
    (hA : A i = Av 0) (hB : B i = Bv 0) :
    finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) (Av, Bv, V) = (do
      let w ← (hybridCheckBuildingBlocks prims.hash K i).randElements 2
      let q ← (hybridCheckBuildingBlocks prims.hash K i).extendMult (maskedProducts K A B i w.1)
      finalRest prims K i (A i) (B i) V w.1 q) := by
  simp only [finalStep, finalRest, finalAfterDigests, finalOpenProgram, maskedProducts]
  rw [hA, hB]
  refine bind_congr fun w => bind_congr fun q => bind_congr fun s => bind_congr fun _ =>
    bind_congr fun r => ?_
  apply StateT.ext
  intro s
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rfl

variable {Ia : Type}

/-- The program of an honest operator after the masked multiplication of the randomization. -/
def finalMaskedProgram (K : Constants C E) (D : C.Coalition) (A B V : C.Party → E)
    (rs : C.Party → RunState C)
    (known : Shares C E) (attack : ℕ → E) (knownQ : Shares C E) (offset : C.Party → Shares C E)
    (receivers : Finset C.Party) (w q : MaskTable C E) (i : C.Party) : PartyM (RoSpec hs C) C E
        (CheckSpec C E) Unit :=
  afterExtend prims K i 2 ⟨(rs i).history, (rs i).label + 1, (rs i).tag⟩
    (finalRest prims K i (A i) (B i) (V i) (randShares D 2 known w i))
    (multFinish D 2 (filler K .peer) (fun g => extendTotal K D
        (maskedInputs K D known w A B) g + attack g)
      knownQ offset receivers q i)

omit [Fintype E] [DecidableEq E] in
/-- The randomization phase: both adaptive replies come before the two hidden tables. -/
theorem finalStep_masks (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition)
    (Ad : CheckAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (Av Bv : C.Party → ℕ → E) (V : C.Party → E)
        (rs : C.Party → RunState C) :
    SameRun prims
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (fuel + 2) st
        (fun i => (finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)
            (Av i, Bv i, V i)).run'
            (rs i)))
      (do
        let p ← (leftAdversary (rightAdversary Ad)).answer st ()
        let p' ← (rightAdversary (leftAdversary Ad)).answer p.1
          (maskedView K D p.2.1 0 (fun j => Av j 0) (fun j => Bv j 0))
        let w ← liftComp ($ᵗ (MaskTable C E)) (LocalSpec hs C)
        let q ← liftComp ($ᵗ (MaskTable C E)) (LocalSpec hs C)
        hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel p'.1
          (finalMaskedProgram prims K D (fun j => Av j 0) (fun j => Bv j 0) V rs p.2.1 p'.2.1 p'.2.2.1
              p'.2.2.2.1
            p'.2.2.2.2 w q)) := by
  have he : (fun i => (finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)
      (Av i, Bv i, V i)).run'
      (rs i)) =
      (fun i => (do
        let w ← (hybridCheckBuildingBlocks prims.hash K i).randElements 2
        let q ← (hybridCheckBuildingBlocks prims.hash K i).extendMult
          (maskedProducts K (fun j => Av j 0) (fun j => Bv j 0) i w.1)
        finalRest prims K i (Av i 0) (Bv i 0) (V i) w.1 q).run' (rs i)) := by
    funext i
    rw [finalStep_eq prims K i (Av i) (Bv i) (V i) (fun j => Av j 0) (fun j => Bv j 0) rfl rfl]
  rw [he]
  exact executePhase_finalMasks prims K D Ad fuel st (fun j => Av j 0) (fun j => Bv j 0) rs
    (fun i w q => finalRest prims K i (Av i 0) (Bv i 0) (V i) w q)

/-- The output share of the masked multiplication at an honest receiver. -/
def finalOut (K : Constants C E) (D : C.Coalition) (A B : C.Party → E) (known : Shares C E)
    (attack : ℕ → E)
    (knownQ : Shares C E) (offset : C.Party → Shares C E) (receivers : Finset C.Party)
        (w q : MaskTable C E)
    (i : C.Party) : Shares C E :=
  (multFinish D 2 (filler K .peer) (maskedResult K D known attack w A B)
    knownQ offset receivers q i).getD (fun _ _ => 0)

/-- The running state after the masked multiplication. -/
def finalState (K : Constants C E) (rs : C.Party → RunState C) (z : C.Party → Shares C E)
    (i : C.Party) :
    RunState C :=
  ⟨recordHistory prims K i (rs i).history (z i) 2, (rs i).label + 1, (rs i).tag⟩

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
lemma multFinish_honest (D : C.Coalition) (width : ℕ) (filled : C.Term → ℕ → Option C.Party)
    (result : ℕ → E) (known : Shares C E) (offset : C.Party → Shares C E)
        (receivers : Finset C.Party)
    (fresh : C.Term → Fin width → E) (i : C.Party) (hi : i ∉ D.1) :
    multFinish D width filled result known offset receivers fresh i =
      if i ∈ receivers then some ((multFinish D width filled result known offset receivers fresh
          i).getD 0)
      else none := by
  by_cases hr : i ∈ receivers <;> simp [multFinish, hi, hr]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A missing receiver of the masked multiplication stops the salts for everyone. -/
theorem finalMasked_missing (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary
    (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (A B V : C.Party → E) (rs : C.Party → RunState C)
    (known : Shares C E) (attack : ℕ → E) (knownQ : Shares C E) (offset : C.Party → Shares C E)
    (receivers : Finset C.Party) (w q : MaskTable C E) (hmiss : ∃ i, i ∉ D.1 ∧ i ∉ receivers) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (fuel + 1) st
      (finalMaskedProgram prims K D A B V rs known attack knownQ offset receivers w q) = pure
          (st, fun _ => none) := by
  rw [executePhase_congr_honest D Ad _ _ st _
    (fun i => if i ∈ receivers then
      ((hybridCheckBuildingBlocks prims.hash K i).randBits 256 >>= fun salts => (do
        compareDigests prims.hash (localContext i) salts.1
        finalAfterDigests prims K i (conv K (localContext i) (randShares D 2 known w i) 0)
          (conv K (localContext i) (randShares D 2 known w i) 1) (A i) (B i) (V i)
          (conv K (localContext i) (finalOut K D A B known attack knownQ offset receivers w q i) 0)
          (conv K (localContext i) (finalOut K D A B known attack knownQ offset receivers w q i)
              1))).run'
        (finalState prims K (fun j => ⟨(rs j).history, (rs j).label + 1, (rs j).tag⟩)
          (finalOut K D A B known attack knownQ offset receivers w q) i)
      else failure)]
  · convert executePhase_randBits_missing prims K D Ad fuel st 256 _
      (fun i => i ∈ receivers) _ hmiss using 4
  · intro i hi
    unfold finalMaskedProgram
    rw [multFinish_honest D 2 _ _ _ _ _ _ i hi]
    by_cases hr : i ∈ receivers
    · simp only [ite_eq_left hr, afterExtend, finalRest, finalOut, finalState]
      rfl
    · simp only [ite_eq_right hr, afterExtend]

/-! ### Generic reorderings -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A challenge phase with some live honest operators. -/
theorem executePhase_challenge_live {α : Type} (K : Constants C E) (D : C.Coalition)
    (Ad : CheckAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (live : C.Party → Prop) [DecidablePred live]
        (rs : C.Party → RunState C)
    (g : C.Party → E → RunM (RoSpec hs C) C E (CheckSpec C E) α) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (fuel + 1) st
      (fun i => if live i then (challenge prims.hash K (hybridCheckBuildingBlocks prims.hash K i) >>= g i).run'
          (rs i) else
          failure) =
    if ∀ i, i ∉ D.1 → live i then (do
      let p ← runFunctionality ThresholdLeanXmss.Dkg.publicRoles D (leftAdversary (leftAdversary Ad)) (Fcoin (E := E)) st
        (fun i => if i ∈ D.1 then none else some 2)
      hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel p.1
        (fun i => afterChallenge prims K (rs i) (g i) (p.2 i)))
    else pure (st, fun _ => none) := by
  split_ifs with hall
  · rw [executePhase_congr_honest D Ad _ _ st _ (fun i => (challenge prims.hash K
      (hybridCheckBuildingBlocks prims.hash K i) >>= g i).run' (rs i))
      (fun i hi => ite_eq_left (hall i hi))]
    exact executePhase_challenge prims K D Ad fuel st rs g
  · push Not at hall
    let next : C.Party → Option ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit)) →
        PartyM (RoSpec hs C) C E (CheckSpec C E) α := fun i o => match o with
      | some (.inl (.inl v)) =>
          oracleStep (challengeQuery prims K (rs i).tag (rs i).label v) >>= fun r => match r with
          | some r => (g i r).run' ⟨(rs i).history, (rs i).label + 1, (rs i).tag⟩
          | none => failure
      | _ => failure
    have hp : (fun i => if live i then (challenge prims.hash K (hybridCheckBuildingBlocks prims.hash K i) >>= g
        i).run' (rs i) else failure) =
        (fun i => optionalCall (if live i then some (.inl (.inl 2)) else none) (next i)) := by
      funext i
      by_cases hi : live i <;> simp only [hi, ite_true, ite_false, optionalCall, challenge_run',
          next]
      apply bind_congr
      intro o
      rcases o with _ | ((a | b) | (c | d)) <;> rfl
    rw [hp]
    apply executePhase_partialCall_abort
    · intro i hi; rfl
    · obtain ⟨i, hi, hl⟩ := hall
      exact ⟨i, hi, ite_eq_right hl⟩

omit [Fintype E] [DecidableEq E] [SampleableType E] in
omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma localStep_pure' {κ α : Type} {G : OracleSpec κ} (a : α) :
    (localStep (pure a : OracleComp (LocalSpec hs C) α) : PartyM
        (RoSpec hs C) C E G α) = pure a := by
  simp [localStep]

/-- The program of an honest operator after the digests. -/
def finalTail (K : Constants C E) (D : C.Coalition) (known knownQ : Shares C E) (attack : ℕ → E)
    (offset : C.Party → Shares C E) (receivers : Finset C.Party) (A B V : C.Party → E)
        (w q : MaskTable C E)
    (i : C.Party) : RunM (RoSpec hs C) C E (CheckSpec C E) Unit :=
  finalAfterDigests prims K i (maskShare K D known w 0 i) (maskShare K D known w 1 i) (A i) (B i) (V i)
    (conv K (localContext i) (finalOut K D A B known attack knownQ offset receivers w q i) 0)
    (conv K (localContext i) (finalOut K D A B known attack knownQ offset receivers w q i) 1)

/-- The running states after the masked multiplication, from the states before the randomization. -/
def finalHs (K : Constants C E) (rs : C.Party → RunState C) (z : C.Party → Shares C E) : C.Party →
    RunState C :=
  finalState prims K (fun j => ⟨(rs j).history, (rs j).label + 1, (rs j).tag⟩) z

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With every honest receiver, the masked multiplication leads into the salts. -/
theorem finalMasked_all (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary
    (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (A B V : C.Party → E) (rs : C.Party → RunState C)
    (known : Shares C E) (attack : ℕ → E) (knownQ : Shares C E) (offset : C.Party → Shares C E)
    (receivers : Finset C.Party) (w q : MaskTable C E) (hall : ∀ i, i ∉ D.1 → i ∈ receivers) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel st
      (finalMaskedProgram prims K D A B V rs known attack knownQ offset receivers w q) =
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel st
      (fun i => ((hybridCheckBuildingBlocks prims.hash K i).randBits 256 >>= fun salts =>
        compareDigests prims.hash (localContext i) salts.1 >>= fun _ =>
          finalTail prims K D known knownQ attack offset receivers A B V w q i).run'
        (finalHs prims K rs (finalOut K D A B known attack knownQ offset receivers w q) i)) := by
  apply executePhase_congr_honest
  intro i hi
  unfold finalMaskedProgram
  rw [multFinish_honest D 2 _ _ _ _ _ _ i hi, ite_eq_left (hall i hi)]
  simp only [afterExtend, finalRest, finalTail, finalOut, finalHs, finalState, maskShare]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- After a common coin, the honest operators read one common challenge, for any continuation. -/
theorem executePhase_afterChallenge_common' {α : Type} (prims : Primitives hs C)
    (K : Constants C E) (D : C.Coalition)
    (Ad : CheckAdversary (RoSpec hs C) C E) (fuel : ℕ) (st : Ad.State) (rs : C.Party → RunState C)
        (tg L : ℕ)
    (htag : ∀ i, i ∉ D.1 → (rs i).tag = tg ∧ (rs i).label = L) (v : List E) (rec : Finset C.Party)
    (hrec : ∃ i, i ∉ D.1 ∧ i ∈ rec) (g : C.Party → E → RunM (RoSpec hs C) C E (CheckSpec C E) α) :
    SameRun prims
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel st
        (fun i => afterChallenge prims K (rs i) (g i) (if i ∉ D.1 ∧ i ∈ rec then some v else none)))
      (do
        let r ← liftComp (challengeQuery prims K tg L v) (LocalSpec hs C)
        hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel st
          (fun i => match r with
            | some r =>
                if i ∈ rec then (g i r).run' ⟨(rs i).history, (rs i).label + 1,
                    (rs i).tag⟩ else failure
            | none => failure)) := by
  let f : C.Party → Option E → PartyM (RoSpec hs C) C E (CheckSpec C E) α := fun i r =>
    if i ∉ D.1 ∧ i ∈ rec then (match r with
      | some r => (g i r).run' ⟨(rs i).history, (rs i).label + 1, (rs i).tag⟩
      | none => failure) else failure
  let oa : C.Party → OracleComp (LocalSpec hs C) (Option E) := fun i =>
    if i ∉ D.1 ∧ i ∈ rec then liftComp (challengeQuery prims K tg L v) (LocalSpec hs C) else pure none
  have hp : (fun i => afterChallenge prims K (rs i) (g i)
      (if i ∉ D.1 ∧ i ∈ rec then some v else none)) = (fun i => localStep (oa i) >>= f i) := by
    funext i
    by_cases hi : i ∉ D.1 ∧ i ∈ rec
    · simp only [hi, afterChallenge, oa, f, oracleStep, (htag i hi.1).1, (htag i hi.1).2]
      refine bind_congr fun r => ?_
      rcases r with _ | r <;> rfl
    · simp only [hi, ite_false, afterChallenge, oa, f, localStep_pure', pure_bind]
  rw [hp]
  refine (executePhase_local_fallback prims D Ad _ fuel st oa (fun _ => none) f).trans ?_
  have hsel : SameRun prims (OverPermutation.sequenceFin (fun i => if i ∈ D.1 then pure none else
      oa i))
      (do let r ← liftComp (challengeQuery prims K tg L v) (LocalSpec hs C)
          pure (fun i => if i ∉ D.1 ∧ i ∈ rec then r else none)) := by
    convert sameRun_sequenceFin_selected prims (challengeQuery prims K tg L v) none
      (fun i => i ∉ D.1 ∧ i ∈ rec) hrec using 2
    · funext i
      by_cases hi : i ∈ D.1 <;> by_cases hr : i ∈ rec <;> simp [hi, hr, oa]
    · funext r
      congr 1
      funext i
      by_cases hi : i ∈ D.1 <;> by_cases hr : i ∈ rec <;> simp [hi, hr]
  refine (hsel.bind fun vs => SameRun.refl prims _).trans ?_
  simp only [bind_assoc, pure_bind]
  apply SameRun.bind_right
  intro r
  apply SameRun.of_eq
  apply executePhase_congr_honest
  intro i hi
  by_cases hr : i ∈ rec
  · rcases r with _ | r <;> simp [f, hi, hr]
  · rcases r with _ | r <;> simp [f, hi, hr]

/-! ### The loops -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A multiplication phase with some live honest operators. -/
theorem executePhase_extend_live {α : Type} (K : Constants C E) (D : C.Coalition)
    (Ad : CheckAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (live : C.Party → Prop) [DecidablePred live]
        (rs : C.Party → RunState C)
    (products : C.Party → List (Product C E)) (f : C.Party → Shares C E → RunM (RoSpec hs C) C E
        (CheckSpec C E) α) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (fuel + 1) st
      (fun i => if live i then ((hybridCheckBuildingBlocks prims.hash K i).extendMult
          (products i) >>= f i).run' (rs i)
        else failure) =
    if ∀ i, i ∉ D.1 → live i then (do
      let p ← runFunctionality ThresholdLeanXmss.Dkg.publicRoles D (rightAdversary (leftAdversary Ad)) (FextendMult K) st
        (fun i => if i ∈ D.1 then none else some (products i))
      hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) fuel p.1
        (fun i => afterExtend prims K i (products i).length (rs i) (f i) (p.2 i)))
    else pure (st, fun _ => none) := by
  split_ifs with hall
  · rw [executePhase_congr_honest D Ad _ _ st _
      (fun i => ((hybridCheckBuildingBlocks prims.hash K i).extendMult (products i) >>= f i).run' (rs i))
      (fun i hi => ite_eq_left (hall i hi))]
    exact executePhase_extend prims K D Ad fuel st products rs f
  · push Not at hall
    let next : C.Party → Option ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit)) →
        PartyM (RoSpec hs C) C E (CheckSpec C E) α := fun i o => match o with
      | some (.inl (.inr z)) =>
          (f i z).run' ⟨recordHistory prims K i (rs i).history z (products i).length, (rs i).label + 1,
              (rs i).tag⟩
      | _ => failure
    have hp :
        (fun i => if live i then ((hybridCheckBuildingBlocks prims.hash K i).extendMult
            (products i) >>= f i).run' (rs i)
        else failure) =
        (fun i => optionalCall (if live i then some (.inl (.inr (products i))) else none)
            (next i)) := by
      funext i
      by_cases hi : live i <;> simp only [hi, ite_true, ite_false, optionalCall, extendMult_run',
          next]
      apply bind_congr
      intro o
      rcases o with _ | ((a | b) | (c | d)) <;> rfl
    rw [hp]
    apply executePhase_partialCall_abort
    · intro i hi; rfl
    · obtain ⟨i, hi, hl⟩ := hall
      exact ⟨i, hi, ite_eq_right hl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A missing honest operator at the masks of the randomization stops everyone. -/
theorem finalStep_missing (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary
    (RoSpec hs C) C E)
    (fuel : ℕ) (st : Ad.State) (live : C.Party → Prop) [DecidablePred live]
        (rs : C.Party → RunState C)
    (Av Bv : C.Party → ℕ → E) (V : C.Party → E) (hmiss : ∃ i, i ∉ D.1 ∧ ¬ live i) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (fuel + 1) st
      (fun i => if live i then
        (finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) (Av i, Bv i, V i)).run'
            (rs i) else
            failure) =
      pure (st, fun _ => none) := by
  let g : C.Party → PrssOutput C E → RunM (RoSpec hs C) C E (CheckSpec C E) Unit := fun i w => do
    let q ← (hybridCheckBuildingBlocks prims.hash K i).extendMult
      (maskedProducts K (fun j => Av j 0) (fun j => Bv j 0) i w.1)
    finalRest prims K i (Av i 0) (Bv i 0) (V i) w.1 q
  let next : C.Party → Option ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit)) →
      PartyM (RoSpec hs C) C E (CheckSpec C E) Unit := fun i o => match o with
    | some (.inr (.inl w)) => (g i w).run' ⟨(rs i).history, (rs i).label + 1, (rs i).tag⟩
    | _ => failure
  have hp : (fun i => if live i then
      (finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) (Av i, Bv i, V i)).run'
          (rs i) else
          failure) =
      (fun i => optionalCall (if live i then some (.inr (.inl 2)) else none) (next i)) := by
    funext i
    by_cases hi : live i
    · simp only [hi, ite_true, optionalCall]
      rw [finalStep_eq prims K i (Av i) (Bv i) (V i) (fun j => Av j 0)
          (fun j => Bv j 0) rfl rfl, randElements_run']
      apply bind_congr
      intro o
      rcases o with _ | ((a | b) | (c | d)) <;> rfl
    · simp only [hi, ite_false, optionalCall]
  rw [hp]
  apply executePhase_partialCall_abort
  · intro i hi; rfl
  · obtain ⟨i, hi, hl⟩ := hmiss
    exact ⟨i, hi, ite_eq_right hl⟩

/-- The rest of the check from halving step `j`, with `n` steps left. -/
def halvProg (K : Constants C E) (width n j : ℕ) (A B : ℕ → E) (V : E) (i : C.Party) :
    RunM (RoSpec hs C) C E (CheckSpec C E) Unit :=
  (List.range' j n).foldlM (halvingStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)
      width)
      (A, B, V) >>=
    finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma halvProg_zero (K : Constants C E) (width j : ℕ) (A B : ℕ → E) (V : E) (i : C.Party) :
    halvProg prims K width 0 j A B V i = finalStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)
        (A, B, V) := by
  simp [halvProg]

/-- The halving vectors after a step with challenge `r`. -/
def halvFold (len : ℕ) (r : E) (v : ℕ → E) : ℕ → E := fun k =>
  v k + r * (v k + (if k + halvedLength len < len then v (k + halvedLength len) else 0))

/-- The two inner products of a halving step. -/
def halvProducts (len : ℕ) (A B : ℕ → E) : List (Product C E) :=
  [.shamir A B (halvedLength len),
   .shamir (fun k => A k + (if k + halvedLength len < len then A (k + halvedLength len) else 0))
    (fun k => B k + (if k + halvedLength len < len then B (k + halvedLength len) else 0))
        (halvedLength len)]

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma halvProg_succ (K : Constants C E) (width n j : ℕ) (A B : ℕ → E) (V : E) (i : C.Party) :
    halvProg prims K width (n + 1) j A B V i = (do
      let p ← (hybridCheckBuildingBlocks prims.hash K i).extendMult (halvProducts
          (halvedLength^[j] width) A B)
      let r ← challenge prims.hash K (hybridCheckBuildingBlocks prims.hash K i)
      halvProg prims K width n (j + 1) (halvFold (halvedLength^[j] width) r A) (halvFold
          (halvedLength^[j] width) r B)
        (conv K (localContext i) p 0 + (V + conv K (localContext i) p 1) * r + conv K
            (localContext i) p 1 * r ^ 2)
        i) := by
  simp only [halvProg, List.range'_succ, List.foldlM_cons, halvingStep, bind_assoc, pure_bind]
  rfl

/-- The inputs of the multiplication of a halving step. -/
def halvInputs (D : C.Coalition) (len : ℕ) (A B : C.Party → ℕ → E) : C.Party → Option (List
    (Product C E)) :=
  fun i => if i ∈ D.1 then none else some (halvProducts len (A i) (B i))

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
lemma halvInputs_width (D : C.Coalition) (len : ℕ) (A B : C.Party → ℕ → E) :
    (firstInput (halvInputs D len A B)).length = 2 := by
  obtain ⟨j, _, hj⟩ := firstInput_honest D (fun i => halvProducts (C := C) len (A i) (B i))
  change (firstInput (fun i => if i ∈ D.1 then none else some (halvProducts len (A i)
      (B i)))).length = 2
  rw [hj]
  rfl

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
lemma halvInputs_some (D : C.Coalition) (len : ℕ) (A B : C.Party → ℕ → E) :
    ∀ i, i ∉ D.1 → (halvInputs D len A B i).isSome := by
  intro i hi; simp [halvInputs, hi]

/-- The rest of a halving step after its multiplication. -/
def halvNext (K : Constants C E) (width n j : ℕ) (A B : ℕ → E) (V : E) (i : C.Party)
    (p : Shares C E) :
    RunM (RoSpec hs C) C E (CheckSpec C E) Unit := do
  let r ← challenge prims.hash K (hybridCheckBuildingBlocks prims.hash K i)
  halvProg prims K width n (j + 1) (halvFold (halvedLength^[j] width) r A) (halvFold
      (halvedLength^[j] width) r B)
    (conv K (localContext i) p 0 + (V + conv K (localContext i) p 1) * r + conv K
        (localContext i) p 1 * r ^ 2) i

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The multiplication of a halving step, with every honest operator live. -/
theorem halvExtend_local (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary
    (RoSpec hs C) C E) (F : ℕ)
    (st : Ad.State) (live : C.Party → Prop) [DecidablePred live] (hall : ∀ i, i ∉ D.1 → live i)
        (rs : C.Party → RunState C)
    (width n j : ℕ) (A B : C.Party → ℕ → E) (V : C.Party → E) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (F + 1) st
      (fun i => if live i then (halvProg prims K width (n + 1) j (A i) (B i) (V i) i).run'
          (rs i) else failure) =
    (do
      let pa ← (rightAdversary (leftAdversary Ad)).answer st
        (extendView K D.1 (halvInputs D (halvedLength^[j] width) A B))
      let fresh ← liftComp ($ᵗ (C.Term → Fin 2 → E)) (LocalSpec hs C)
      hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) F pa.1
        (fun i => afterExtend prims K i 2 (rs i) (halvNext prims K width n j (A i) (B i) (V i) i)
          (multFinish D 2 (filler K .peer)
            (fun g => extendTotal K D (halvInputs D (halvedLength^[j] width) A B) g + pa.2.1 g)
            pa.2.2.1 pa.2.2.2.1 pa.2.2.2.2 fresh i))) := by
  have hp : (fun i => if live i then (halvProg prims K width (n + 1) j (A i) (B i) (V i) i).run'
      (rs i) else failure) =
      (fun i => if live i then ((hybridCheckBuildingBlocks prims.hash K i).extendMult (halvProducts
          (halvedLength^[j] width) (A i) (B i))
        >>= halvNext prims K width n j (A i) (B i) (V i) i).run' (rs i) else failure) := by
    funext i; rw [halvProg_succ]; rfl
  rw [hp, executePhase_extend_live prims K D Ad F st live rs
    (fun i => halvProducts (halvedLength^[j] width) (A i) (B i)) (fun i => halvNext prims K width n j
        (A i) (B i) (V i) i),
    ite_eq_left hall]
  change (runFunctionality ThresholdLeanXmss.Dkg.publicRoles D (rightAdversary (leftAdversary Ad)) (FextendMult K) st
    (halvInputs D (halvedLength^[j] width) A B) >>= _) = _
  rw [runFunctionality_extend_local K D (rightAdversary (leftAdversary Ad)) st _
      (halvInputs_some D _ A B)]
  have hw := halvInputs_width D (halvedLength^[j] width) A B
  generalize (firstInput (halvInputs D (halvedLength^[j] width) A B)).length = w at hw ⊢
  subst hw
  simp only [bind_assoc, pure_bind]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- A missing honest operator at the multiplication of a halving step stops everyone. -/
theorem halvExtend_missing (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary
    (RoSpec hs C) C E) (F : ℕ)
    (st : Ad.State) (live : C.Party → Prop) [DecidablePred live] (hmiss : ¬ ∀ i, i ∉ D.1 → live i)
        (rs : C.Party → RunState C)
    (width n j : ℕ) (A B : C.Party → ℕ → E) (V : C.Party → E) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) (F + 1) st
      (fun i => if live i then (halvProg prims K width (n + 1) j (A i) (B i) (V i) i).run'
          (rs i) else failure) =
      pure (st, fun _ => none) := by
  have hp : (fun i => if live i then (halvProg prims K width (n + 1) j (A i) (B i) (V i) i).run'
      (rs i) else failure) =
      (fun i => if live i then ((hybridCheckBuildingBlocks prims.hash K i).extendMult (halvProducts
          (halvedLength^[j] width) (A i) (B i))
        >>= halvNext prims K width n j (A i) (B i) (V i) i).run' (rs i) else failure) := by
    funext i; rw [halvProg_succ]; rfl
  rw [hp, executePhase_extend_live prims K D Ad F st live rs _ _, ite_eq_right hmiss]

/-- The output share of the multiplication of a halving step at an honest receiver. -/
def halvOut {σ' : Type} (K : Constants C E) (D : C.Coalition) (len : ℕ) (A B : C.Party → ℕ → E)
    (pa : σ' × (ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party)
        (fresh : C.Term → Fin 2 → E)
    (i : C.Party) : Shares C E :=
  (multFinish D 2 (filler K .peer) (fun g => extendTotal K D (halvInputs D len A B) g + pa.2.1 g)
    pa.2.2.1 pa.2.2.2.1 pa.2.2.2.2 fresh i).getD 0

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The programs after the multiplication of a halving step. -/
lemma halvAfter_form (K : Constants C E) (D : C.Coalition) (Ad : CheckAdversary (RoSpec hs C) C E)
    (F' : ℕ) (st : Ad.State)
    (rs : C.Party → RunState C) (width n j : ℕ) (A B : C.Party → ℕ → E) (V : C.Party → E)
    (pa : Ad.State × (ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party)
    (fresh : C.Term → Fin 2 → E) :
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) F' st
      (fun i => afterExtend prims K i 2 (rs i) (halvNext prims K width n j (A i) (B i) (V i) i)
        (multFinish D 2 (filler K .peer)
          (fun g => extendTotal K D (halvInputs D (halvedLength^[j] width) A B) g + pa.2.1 g)
          pa.2.2.1 pa.2.2.2.1 pa.2.2.2.2 fresh i)) =
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D Ad (checkFunctionalities K) F' st
      (fun i => if i ∈ pa.2.2.2.2 then
        (challenge prims.hash K (hybridCheckBuildingBlocks prims.hash K i) >>= fun r =>
          halvProg prims K width n (j + 1) (halvFold (halvedLength^[j] width) r (A i))
            (halvFold (halvedLength^[j] width) r (B i))
            (conv K (localContext i) (halvOut K D (halvedLength^[j] width) A B pa fresh i) 0 +
              (V i + conv K (localContext i) (halvOut K D (halvedLength^[j] width) A B pa fresh i)
                  1) * r +
              conv K (localContext i) (halvOut K D (halvedLength^[j] width) A B pa fresh i) 1 * r ^
                  2) i).run'
          ⟨recordHistory prims K i (rs i).history (halvOut K D (halvedLength^[j] width) A B pa fresh i) 2,
            (rs i).label + 1, (rs i).tag⟩
        else failure) := by
  apply executePhase_congr_honest
  intro i hi
  rw [multFinish_honest D 2 _ _ _ _ _ _ i hi]
  by_cases hr : i ∈ pa.2.2.2.2
  · simp only [hr, ite_true, afterExtend, halvOut, halvNext]
  · simp only [hr, ite_false, afterExtend]

/-- The challenge continuation of a halving step. -/
def halvCont (K : Constants C E) (width n j : ℕ) (A B : C.Party → ℕ → E) (V : C.Party → E)
    (z : C.Party → Shares C E) (i : C.Party) (r : E) : RunM (RoSpec hs C) C E
        (CheckSpec C E) Unit :=
  halvProg prims K width n (j + 1) (halvFold (halvedLength^[j] width) r (A i)) (halvFold
      (halvedLength^[j] width) r (B i))
    (conv K (localContext i) (z i) 0 + (V i + conv K (localContext i) (z i) 1) * r +
      conv K (localContext i) (z i) 1 * r ^ 2) i

end Stages

end ThresholdLeanXmssSecurity

end
