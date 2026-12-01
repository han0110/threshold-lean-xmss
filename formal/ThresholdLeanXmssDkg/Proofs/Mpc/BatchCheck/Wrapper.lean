module

public import ThresholdLeanXmssDkg.Proofs.Mpc.BatchCheck.Schedule
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyHybrid.Phase
public import ThresholdLeanXmssDkg.Proofs.Mpc.CheckFinish

/-!
# The wrapper of the hybrid step of a check

`checkStepWrapper` is the hybrid adversary of the step of one check, `roundScheduled` with
concrete parts.
`checkHead` and `checkRest` cut the check after the masked multiplication of the randomization,
and `StepHeadStatement` and `StepRestStatement` state the two halves of the step.
The file also holds the route of the step as named statements.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-- The leaks of the functionalities of the check. -/
abbrev CheckLeak (C : Committee) (E : Type) := (List E ⊕ (C.Party → List (Product C E))) ⊕
    (Unit ⊕ Unit)

/-- The replies to the functionalities of the check. -/
abbrev CheckAnswer (C : Committee) (E : Type) :=
  (Finset C.Party ⊕ ((ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party)) ⊕
    ((Shares C E × (C.Party → C.Party → ℕ → E)) ⊕ (Shares C Bit × (C.Party → C.Party → ℕ → Bit)))

/-! ## The tails and the survivors of the wrapper -/

section Copies

variable [Field E] [Algebra Bit E]

/-- The tail of `Coin`. -/
def coinTail [SampleableType E] {L R : Type} (K : Constants C E) (D : C.Coalition)
    (A : HybridAdversary (RoSpec hs C) C E L R)
    (known : Shares C E) (knownPairs : C.Party → C.Party → ℕ → E) (count : ℕ)
        (live : Finset C.Party)
    (st : A.State) : OracleComp (LocalSpec hs C) A.State := do
  let fresh ← liftComp ($ᵗ (C.Term → Fin count → E)) (LocalSpec hs C)
  let freshPair ← liftComp ($ᵗ (C.Pair → Fin count → E)) (LocalSpec hs C)
  let b ← A.round st fun c i => if c ∈ D.1 ∧ i ∈ live then
    openOut i (conv K (localContext i) (frandShare D count known knownPairs fresh freshPair i).1)
        count c
    else none
  pure b.1

/-- The tail of a peer reshare. -/
def reshareTail {M : Type} [Field M] [SampleableType M] {L R : Type} (K : Constants C E)
    (D : C.Coalition)
    (codec : Codec (RoSpec hs C) C E M) (A : HybridAdversary (RoSpec hs C) C E L R)
        (known : Shares C M)
    (knownPairs : C.Party → C.Party → ℕ → M) (count : ℕ) (live : Finset C.Party) (st : A.State) :
    OracleComp (LocalSpec hs C) A.State := do
  let fresh ← liftComp ($ᵗ (C.Term → Fin count → M)) (LocalSpec hs C)
  let freshPair ← liftComp ($ᵗ (C.Pair → Fin count → M)) (LocalSpec hs C)
  let b ← A.round st fun c i =>
    if i ∈ live then realMsgs K D codec known knownPairs fresh freshPair
        (fun _ _ => 0) c i else none
  pure b.1

omit [Field E] [Algebra Bit E] in
/-- The inbox of operator `j` as the wrapper rebuilds it. -/
def digestInbox (D : C.Coalition) (view sent : C.Party → C.Party → Option (Msg E))
    (c₀ j : C.Party) : Mail C E :=
  fun k => if k ∈ D.1 then sent k j else if k = j then none else view c₀ k

omit [Field E] [Algebra Bit E] in
/-- The survivors of the digest round that the wrapper names. -/
def digestSurv (D : C.Coalition) (view sent : C.Party → C.Party → Option (Msg E))
    (j : C.Party) : Prop :=
  if h : ∃ c, c ∈ D.1 then
    (C.parties.any fun k => Msg.isAbort (digestInbox D view sent h.choose j k)) = false ∧
      DigestsAgree j (Msg.hashesOf (view h.choose j)) (digestInbox D view sent h.choose j)
  else True

end Copies

/-! ## The parts of the wrapper -/

section Parts

variable (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- The memory of the wrapper.
`hist i T` is the history of the known term `T` at the honest operator `i`.
`values` holds the leak of the last call of `F_coin`. -/
structure CheckStepMemory (C : Committee) (E : Type) where
  hist : C.Party → C.Term → List Bit
  values : List E

/-- The adversary `W` in the `F_rand`-hybrid model, with the fixed reply `known`.
The block simulators `coinSimAnswer` and `peerSimAnswer` read only its rounds and its replies,
so its start is the state `st`. -/
@[reducible] def frandAdv {L R M : Type} (W : HybridAdversary (RoSpec hs C) C E L R)
    (known : Shares C M × (C.Party → C.Party → ℕ → M)) (st : W.State) :
    HybridAdversary (RoSpec hs C) C E Unit (Shares C M × (C.Party → C.Party → ℕ → M)) where
  State := W.State
  start := pure st
  round := W.round
  answer s _ := pure (s, known)

/-- The receivers in a reply to `F_coin`.
Another reply counts as the default reply, as in `Functionality.sum`. -/
def coinReply : CheckAnswer C E → Finset C.Party
  | .inl (.inl receivers) => receivers
  | _ => ∅

/-- The reply to `F_extendMult`.
Another reply counts as the default reply. -/
def extendReply : CheckAnswer C E → (ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party
  | .inl (.inr r) => r
  | _ => default

/-- The honest receivers that a reply names.
`F_coin` and `F_extendMult` give an output to the receivers of the reply.
`F_rand` gives an output to each honest operator. -/
def checkStepNames : CheckLeak C E → CheckAnswer C E → C.Party → Prop
  | .inl (.inl _), r, i => i ∈ coinReply r
  | .inl (.inr _), r, i => i ∈ (extendReply r).2.2.2
  | .inr _, _, _ => True

/-- The premise on `names`.
It reports the receivers of each reply at each honest operator. -/
def NamesReceivers (D : C.Coalition) (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop) :
    Prop :=
  ∀ l r, ∀ i ∉ D.1, names l r i ↔ checkStepNames l r i

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
theorem checkStepNames_receivers (D : C.Coalition) : NamesReceivers D (checkStepNames (C := C) (E :=
    E)) :=
  fun _ _ _ _ => Iff.rfl

/-- The histories of the known terms after the reply `r` to `F_extendMult` with two products.
A holder of the known term `T` records the value `known T g` of the reply, plus its `offset` at
each position that a corrupt operator fills (`Fmult` and `record`). -/
def recordKnown (K : Constants C E) (D : C.Coalition) (hist : C.Party → C.Term → List Bit)
    (r : (ℕ → E) × Shares C E × (C.Party → Shares C E) × Finset C.Party) : C.Party → C.Term → List
        Bit :=
  fun i T => if i ∉ D.1 ∧ KnownTo D.1 T then
    recordHistory prims K i (hist i)
      (fun T' g => r.2.1 T' g + if ∃ j ∈ D.1, filler K .peer T' g = some j then r.2.2.1 i T' g else
          0) 2 T
  else []

/-- The block simulators. The reply to `F_coin` is `coinSimAnswer`, and the memory keeps the values.
The reply to `F_extendMult` is `peerSimAnswer` for two products, and the memory records the
known terms. The replies to `F_rand` are the known streams of the label. -/
def checkStepSims (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty
    PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) :
    ℕ → W.State × CheckStepMemory C E → CheckLeak C E →
      OracleComp (LocalSpec hs C) ((W.State × CheckStepMemory C E) × CheckAnswer C E) :=
  fun n s l => match l with
    | .inl (.inl values) => (fun r => ((r.1, ⟨s.2.hist, values⟩), Sum.inl (Sum.inl r.2))) <$>
        coinSimAnswer K D (frandAdv W (knownE n) s.1) values.length values s.1
    | .inl (.inr _) => (fun r =>
        ((r.1, ⟨recordKnown prims K D s.2.hist r.2, s.2.values⟩), Sum.inl (Sum.inr r.2))) <$>
        peerSimAnswer K D (frandAdv W (knownE n) s.1) (elementCodec prims.hash K) 2 s.1
    | .inr (.inl _) => pure (s, Sum.inr (Sum.inl (knownE n)))
    | .inr (.inr _) => pure (s, Sum.inr (Sum.inr knownB))

/-- The label position of the next `extendMult` after the coin at position `n`, with `R` halvings.
After the last halving step the randomization draws its mask first. -/
def nextMult (R n : ℕ) : ℕ := if n < 2 * R then n + 1 else n + 2

/-- The digest columns of the known terms, from the known salts and the histories of the memory. -/
def knownColumns (live : Finset C.Party) (known : Shares C Bit) (hist : C.Party → C.Term → List Bit)
    (T : C.Term) : OracleComp (LocalSpec hs C) (DigestColumn C) :=
  OverPermutation.sequenceFin fun i => RealNetworkRC.liveCol prims (· ∈ live) (fun _ => known) hist T i

/-- The tails of the replies, for a check of `count` tuple bits at the label `L` with the tag `tg`.
Position `n` is the count of the calls before. With `R = halvings count` the calls are `F_coin`
at 0, `F_extendMult` at `2 j + 1` and `F_coin` at `2 j + 2` for `j < R`, then `F_rand`,
`F_extendMult`, `F_rand` and `F_coin` at `2 R + 1` to `2 R + 4`. -/
def checkStepTails (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty
    PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg : ℕ) :
    ℕ → Finset C.Party → W.State × CheckStepMemory C E → OracleComp (LocalSpec hs C)
        (W.State × CheckStepMemory C E) :=
  fun n live s =>
    if n = 0 then do
      let τ ← liftComp (startQuery prims K tg L s.2.values (coins count)) (LocalSpec hs C)
      if ∀ b < sliceBits, τ.getD b 0 ≠ 0 then
        (fun st' => (st', s.2)) <$> reshareTail K D (elementCodec prims.hash K) W (knownE (nextMult
            (halvings count) 0)).1
          (knownE (nextMult (halvings count) 0)).2 2 live s.1
      else pure s
    else if n = 2 * halvings count + 2 then
      (fun st' => (st', s.2)) <$> RealNetworkRC.digestTail D W live
          (knownColumns prims live knownB.1 s.2.hist) s.1
    else if 2 * halvings count < n then pure s
    else if n % 2 = 1 then
      (fun st' => (st', s.2)) <$> coinTail K D W (knownE (n + 1)).1 (knownE (n + 1)).2 2 live s.1
    else do
      let r ← liftComp (challengeQuery prims K tg (L + n) s.2.values) (LocalSpec hs C)
      if r.isSome then
        (fun st' => (st', s.2)) <$> reshareTail K D (elementCodec prims.hash K) W (knownE (nextMult
            (halvings count) n)).1
          (knownE (nextMult (halvings count) n)).2 2 live s.1
      else pure s

/-- The tails with no digest round.
`StepHeadStatement` uses them before the digest round. -/
def checkStepHeadTails (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg : ℕ) :
    ℕ → Finset C.Party → W.State × CheckStepMemory C E → OracleComp (LocalSpec hs C)
        (W.State × CheckStepMemory C E) :=
  fun n live s => if n = 2 * halvings count + 2 then pure s else checkStepTails prims K D W knownE knownB
      count L tg n live s

/-- The tail of the digest round.
The survivors play the round of the last coin. -/
def checkStepRtails (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty
    PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E)) (count : ℕ) :
    ℕ → Finset C.Party → W.State × CheckStepMemory C E → OracleComp (LocalSpec hs C)
        (W.State × CheckStepMemory C E) :=
  fun n live s => if n = 2 * halvings count + 4 then
    (fun st' => (st', s.2)) <$> coinTail K D W (knownE n).1 (knownE n).2 2 live s.1
  else pure s

/-- The wrapper with free `names` and `tails`.
Its start holds the histories `hist` of the known terms. -/
@[reducible] def checkStepWrapperWith (K : Constants C E) (D : C.Coalition)
    (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
        (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count : ℕ)
        (hist : C.Party → C.Term → List Bit)
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop)
    (tails : ℕ → Finset C.Party → W.State × CheckStepMemory C E → OracleComp (LocalSpec hs C)
        (W.State × CheckStepMemory C E)) :
    HybridAdversary (RoSpec hs C) C E (CheckLeak C E) (CheckAnswer C E) :=
  roundScheduled D (relabel (withMemory W (CheckStepMemory C E) ⟨hist,
      []⟩) (checkReply (C := C) (E := E)))
    (checkStepSims prims K D W knownE knownB) names tails (fun _ => digestSurv D) (checkStepRtails K D W
        knownE count)

/-- The wrapper of the hybrid step of one check for the public schedule `(count, L, tg)`. -/
@[reducible] def checkStepWrapper (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg : ℕ)
    (hist : C.Party → C.Term → List Bit) : HybridAdversary (RoSpec hs C) C E (CheckLeak C E)
        (CheckAnswer C E) :=
  checkStepWrapperWith prims K D W knownE knownB count hist checkStepNames (checkStepTails prims K D W knownE
      knownB count L tg)

end Parts

/-! ## The counted calls of one activation -/

section Budget

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One reply of a wrapper is one reply of its block simulator and one tail. -/
theorem roundScheduled_answer_counted {L R : Type} (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E L R)
    (sims : ℕ → W.State → L → OracleComp (LocalSpec hs C) (W.State × R))
        (names : L → R → C.Party → Prop)
    (tails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State)
    (surv : ℕ → (C.Party → C.Party → Option (Msg E)) → (C.Party → C.Party → Option
        (Msg E)) → C.Party → Prop)
    (rtails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State) (a b : ℕ)
    (hsims : ∀ k st l, IsQueryBoundP (sims k st l) prims.Counted a)
    (ht : ∀ k live st, IsQueryBoundP (tails k live st) prims.Counted b) (s : W.State × ℕ) (l : L) :
    IsQueryBoundP ((roundScheduled D W sims names tails surv rtails).answer s l) prims.Counted
        (a + b) := by
  refine isQueryBoundP_bind (hsims s.2 s.1 l) fun x _ => ?_
  split_ifs
  · exact (isQueryBoundP_map_iff (p := prims.Counted) _ _ _).2 (ht _ _ _)
  · exact isQueryBoundP_pure prims.Counted _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One round of a wrapper is one round of `W` and one tail. -/
theorem roundScheduled_round_counted {L R : Type} (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E L R)
    (sims : ℕ → W.State → L → OracleComp (LocalSpec hs C) (W.State × R))
        (names : L → R → C.Party → Prop)
    (tails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State)
    (surv : ℕ → (C.Party → C.Party → Option (Msg E)) → (C.Party → C.Party → Option
        (Msg E)) → C.Party → Prop)
    (rtails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State) (a b : ℕ)
    (hr : ∀ st m, IsQueryBoundP (W.round st m) prims.Counted a)
    (ht : ∀ k live st, IsQueryBoundP (rtails k live st) prims.Counted b) (s : W.State × ℕ)
    (m : C.Party → C.Party → Option (Msg E)) :
    IsQueryBoundP ((roundScheduled D W sims names tails surv rtails).round s m) prims.Counted
        (a + b) := by
  refine isQueryBoundP_bind (hr s.1 m) fun x _ => ?_
  split_ifs
  · exact (isQueryBoundP_map_iff (p := prims.Counted) _ _ _).2 (ht _ _ _)
  · exact isQueryBoundP_pure prims.Counted _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Two local samples before a computation add no counted call.
The samplers are variables, because `IsQueryBoundP` unfolds a sample over `C.Term → Fin count →
E` and does not end. -/
theorem two_samples_counted {α β σ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → OracleComp (LocalSpec hs C) σ) (step : ℕ) (hf : ∀ a b, IsQueryBoundP
        (f a b) prims.Counted step) :
    IsQueryBoundP (liftComp p (LocalSpec hs C) >>= fun a => liftComp q
        (LocalSpec hs C) >>= fun b => f a b)
      prims.Counted step := by
  refine (isQueryBoundP_bind (n := 0) (m := step) (isQueryBoundP_liftComp_counted prims p) fun a _ =>
      ?_).mono (by omega)
  exact (isQueryBoundP_bind (n := 0) (m := step) (isQueryBoundP_liftComp_counted prims q) fun b _ => hf a
      b).mono (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One round of the adversary, with its new state as the result. -/
theorem round_fst_counted {L R : Type} (A : HybridAdversary (RoSpec hs C) C E L R) (step : ℕ)
    (hr : ∀ st m, IsQueryBoundP (A.round st m) prims.Counted step) (st : A.State)
    (m : C.Party → C.Party → Option (Msg E)) :
    IsQueryBoundP (A.round st m >>= fun b => pure b.1) prims.Counted step :=
  (isQueryBoundP_bind (m := 0) (hr st m) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- A block simulator makes the counted calls of one round of `W`. -/
def CheckStepSimsCountedStatement (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (step : ℕ),
    (∀ st m, IsQueryBoundP (W.round st m) prims.Counted step) →
    ∀ n s l, IsQueryBoundP (checkStepSims prims K D W knownE knownB n s l) prims.Counted step

/-- The tail of the digest round makes one round of `W`. -/
def CheckStepRtailsCountedStatement (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (count step : ℕ), (∀ st m, IsQueryBoundP (W.round st m) prims.Counted step) →
    ∀ n live s, IsQueryBoundP (checkStepRtails K D W knownE count n live s) prims.Counted step

end Budget

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-! ## The cut of the check before the digests -/

/-- The check in the hybrid model up to the masked multiplication of the randomization.
It returns the last elements `A 0` and `B 0`, the claim `D`, the mask `w` and the output `q` of
the multiplication. -/
def checkHead (K : Constants C E) (i : C.Party) (tuples : List (Tuple C)) :
    RunM (RoSpec hs C) C E (CheckSpec C E) (E × E × E × Shares C E × Shares C E) := do
  let count := (tuples.map (·.count)).sum
  let τ ← expand prims.hash K (← coinKey prims.hash K (hybridCheckBuildingBlocks prims.hash K i)) (coins count)
  StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
  let p ← (List.range sliceBits).foldlM (sliceStep prims.hash K (localContext i)
      (hybridCheckBuildingBlocks prims.hash K i) τ count)
    ((fun T k => wordWeightOf K τ count k * liftedPart tuples
        (·.x) T k : Shares C E), liftedPart tuples (·.y),
      conv K (localContext i) (claimOf K τ count (liftedPart tuples (·.z))) 0)
  let p' ← (List.range (halvings count - sliceBits)).foldlM
    (halvingStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) (sliceWidth count))
    (conv K (localContext i) p.1, conv K (localContext i) p.2.1, p.2.2)
  let w ← (hybridCheckBuildingBlocks prims.hash K i).randElements 2
  let q ← (hybridCheckBuildingBlocks prims.hash K i).extendMult
    (maskedProducts K (fun _ => p'.1 0) (fun _ => p'.2.1 0) i w.1)
  pure (p'.1 0, p'.2.1 0, p'.2.2, w.1, q)

/-- The check from the salts of the digests, `finalRest` of `Proofs/CheckStages.lean`. -/
def checkRest (K : Constants C E) (i : C.Party) (v : E × E × E × Shares C E × Shares C E) :
    RunM (RoSpec hs C) C E (CheckSpec C E) Unit :=
  finalRest prims K i v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A check with a tuple is its head and then its rest. -/
theorem check_head_rest (K : Constants C E) (i : C.Party) (tuples : List (Tuple C))
    (h : (tuples.map (·.count)).sum ≠ 0) :
    check prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) tuples = checkHead prims K i tuples >>=
        checkRest prims K i := by
  rw [check_eq prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) tuples h]
  simp only [checkHead, checkRest, bind_assoc, pure_bind]
  refine bind_congr fun key => bind_congr fun τ => bind_congr fun _ => bind_congr fun p =>
    bind_congr fun p' => ?_
  exact finalStep_eq prims K i p'.1 p'.2.1 p'.2.2 (fun _ => p'.1 0) (fun _ => p'.2.1 0) rfl rfl

/-- The head of the check at operator `i`, from the state of a batch at its check.
It returns the values of the head and the state of the run. -/
def headAt (K : Constants C E) (L tg : ℕ) (x : C.Party → List (Tuple C)) (i : C.Party) :
    PartyM (RoSpec hs C) C E (CheckSpec C E) ((E × E × E × Shares C E × Shares C E) × RunState C) :=
  (checkHead prims K i (x i)).run ⟨filledHistory K i (x i), L, tg⟩

/-- The rest of the check at operator `i`, from the output of its head. -/
def restAt (K : Constants C E) (i : C.Party) (p : (E × E × E × Shares C E × Shares C E) × RunState
    C) :
    PartyM (RoSpec hs C) C E (CheckSpec C E) Unit :=
  (checkRest prims K i p.1).run' p.2

/-! ## The three runs -/

section Runs

variable (prims : Primitives hs C)
variable (K : Constants C E) (D : C.Coalition) (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
  (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E)) (knownB : Shares C Bit ×
      (C.Party → C.Party → ℕ → Bit))

/-- The real check on drawn values. -/
def checkStepReal (counts : List ℕ) (L tg : ℕ) (x : C.Party → List (Tuple C)) (st : W.State) :
    OracleComp (LocalSpec hs C) (W.State × (C.Party → Option Unit)) :=
  drawTables (C := C) (E := E) (RealNetworkSchedule.checkLabels counts.sum) >>= fun tables =>
    hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D W (noFunctionality) (checkRounds counts.sum) st
      (drawnCheckAt prims K D L tg knownE knownB tables x)

/-- The salts of operator `i` from the drawn table, as `randBits` of `drawnCheckBuildingBlocks`
gives them. -/
def digestSalts (table : C.Term → Fin 256 → Bit) (i : C.Party) : Shares C Bit :=
  (frandShare D 256 knownB.1 knownB.2 table (fun _ _ => 0) i).1

/-- The check in the hybrid model under the wrapper, where the digest round after a partial start
stays real. After a partial output of the head, the live operators run the real digest round on
drawn salts against `W`. After each other output, the rest runs under the wrapper. -/
def checkStepMid (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop) (counts : List ℕ) (L tg
    : ℕ)
    (x : C.Party → List (Tuple C)) (st : W.State) :
    OracleComp (LocalSpec hs C) (W.State × (C.Party → Option Unit)) := do
  let r ← hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D
    (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
      (checkStepHeadTails prims K D W knownE knownB counts.sum L tg))
    (checkFunctionalities K) (2 * halvings counts.sum + 3) ((st, ⟨knownHist K D x, []⟩), 0)
        (headAt prims K L tg x)
  if PartialOut D r.2 then do
    let table ← liftComp ($ᵗ (C.Term → Fin 256 → Bit)) (LocalSpec hs C)
    RealNetworkRC.realDigestPhase prims D W (noFunctionality) 1 r.1.1.1 (digestSalts D knownB table)
      (fun i => (r.2 i).map Prod.snd) (fun _ _ => (pure () : RunM (RoSpec hs C) C E RealSpec Unit))
  else
    (fun r' => (r'.1.1.1, r'.2)) <$> hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D
      (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
        (checkStepTails prims K D W knownE knownB counts.sum L tg))
      (checkFunctionalities K) 5 r.1 (fun i => (r.2 i).elim failure (restAt prims K i))

/-- The check in the hybrid model under the wrapper. -/
def checkStepHybrid (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop) (counts : List ℕ) (L
    tg : ℕ)
    (x : C.Party → List (Tuple C)) (st : W.State) :
    OracleComp (LocalSpec hs C) (W.State × (C.Party → Option Unit)) :=
  (fun r => (r.1.1.1, r.2)) <$> hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D
    (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
      (checkStepTails prims K D W knownE knownB counts.sum L tg))
    (checkFunctionalities K) (checkRounds counts.sum) ((st, ⟨knownHist K D x, []⟩), 0)
        (checkAt prims K L tg x)

end Runs

/-! ## The statements -/

/-- For each adversary `W` of the real network, each choice of the known streams, each `names` that
reports the receivers of each reply, and each public schedule, the real check on drawn values is
`checkStepMid`.
The fact is `SameRun`, so it keeps the final cache. -/
def StepHeadStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit))
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop), NamesReceivers D names →
    ∀ (counts : List ℕ) (L tg : ℕ) (x : C.Party → List (Tuple C)) (st : W.State), counts.sum ≠ 0 →
      (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) →
      SameRun prims (checkStepReal prims K D W knownE knownB counts L tg x st)
          (checkStepMid prims K D W knownE knownB names counts L tg x st)

/-- `checkStepMid` and the check under the wrapper are close, with the error `checkStepError` of
the hiding of the salted digests. The hidden terms of the tuples are consistent, and the memory
of the wrapper starts with the histories of the known terms. -/
def StepRestStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit))
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop), NamesReceivers D names →
    ∀ (step : ℕ), (∀ st sent, IsQueryBoundP (W.round st sent) prims.Counted step) →
    ∀ (counts : List ℕ) (L tg : ℕ) (x : C.Party → List (Tuple C)) (st : W.State), counts.sum ≠ 0 →
      (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) →
      (∀ T, ¬ KnownTo D.1 T → ∀ i j, i ∉ D.1 → j ∉ D.1 → i ∈ C.holders T → j ∈ C.holders T →
        filledHistory K i (x i) T = filledHistory K j (x j) T) →
      ∀ (cache : hs.QueryCache) (seen : Finset (List Bit)), DigestSaltsCovered prims cache seen →
      ∀ (Z : W.State × (C.Party → Option Unit) → OracleComp (LocalSpec hs C) Bool) (q : ℕ),
        (∀ out, IsQueryBoundP (Z out) (DigestQuery prims) q) →
        measureTVDist
          ((simulateQ (prims.localAnswer) (checkStepMid prims K D W knownE knownB names counts L tg x st
              >>= Z)).run' cache)
          ((simulateQ (prims.localAnswer) (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D
            (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
              (checkStepTails prims K D W knownE knownB counts.sum L tg))
            (checkFunctionalities K) (checkRounds counts.sum) ((st, ⟨knownHist K D x, []⟩), 0)
            (checkAt prims K L tg x) >>= fun r => Z (r.1.1.1, r.2))).run' cache) ≤
          checkStepError C step q seen.card counts.sum

/-- The check with no tuple.
It has no round and no call in both models (`check_of_count_eq_zero`). -/
def CheckStepZeroStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit))
    (counts : List ℕ) (L tg : ℕ) (x : C.Party → List (Tuple C)) (st : W.State), counts.sum = 0 →
      (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) →
      SameRun prims (checkStepReal prims K D W knownE knownB counts L tg x st)
        (checkStepHybrid prims K D W knownE knownB checkStepNames counts L tg x st)

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-! ## One activation of a wrapper, for each kind of call -/

section Sum

variable (prims : Primitives hs C)
variable {p : (LocalSpec hs C).Domain → Prop}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One reply of a wrapper is one reply of its block simulator and one tail. -/
theorem roundScheduled_answer_bound {L R : Type} (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E L R)
    (sims : ℕ → W.State → L → OracleComp (LocalSpec hs C) (W.State × R))
        (names : L → R → C.Party → Prop)
    (tails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State)
    (surv : ℕ → (C.Party → C.Party → Option (Msg E)) → (C.Party → C.Party → Option
        (Msg E)) → C.Party → Prop)
    (rtails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State) (a b : ℕ)
    (hsims : ∀ k st l, IsQueryBoundP (sims k st l) p a)
    (ht : ∀ k live st, IsQueryBoundP (tails k live st) p b) (s : W.State × ℕ) (l : L) :
    IsQueryBoundP ((roundScheduled D W sims names tails surv rtails).answer s l) p (a + b) := by
  refine isQueryBoundP_bind (hsims s.2 s.1 l) fun x _ => ?_
  split_ifs
  · exact (isQueryBoundP_map_iff (p := p) _ _ _).2 (ht _ _ _)
  · exact isQueryBoundP_pure p _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One round of a wrapper is one round of `W` and one tail. -/
theorem roundScheduled_round_bound {L R : Type} (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E L R)
    (sims : ℕ → W.State → L → OracleComp (LocalSpec hs C) (W.State × R))
        (names : L → R → C.Party → Prop)
    (tails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State)
    (surv : ℕ → (C.Party → C.Party → Option (Msg E)) → (C.Party → C.Party → Option
        (Msg E)) → C.Party → Prop)
    (rtails : ℕ → Finset C.Party → W.State → OracleComp (LocalSpec hs C) W.State) (a b : ℕ)
    (hr : ∀ st m, IsQueryBoundP (W.round st m) p a)
    (ht : ∀ k live st, IsQueryBoundP (rtails k live st) p b) (s : W.State × ℕ)
    (m : C.Party → C.Party → Option (Msg E)) :
    IsQueryBoundP ((roundScheduled D W sims names tails surv rtails).round s m) p (a + b) := by
  refine isQueryBoundP_bind (hr s.1 m) fun x _ => ?_
  split_ifs
  · exact (isQueryBoundP_map_iff (p := p) _ _ _).2 (ht _ _ _)
  · exact isQueryBoundP_pure p _ _

end Sum

variable (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The digest calls of a functionality with one leak are the digest calls of the reply. -/
theorem runFunctionality_digestBound {I O L R : Type} (D : C.Coalition) (A : HybridAdversary
    (RoSpec hs C) C E L R)
    (F : Functionality (RoSpec hs C) C I O L R) (step : ℕ)
    (hF : ∀ inputs, WeightedBound (F.run D inputs) (hybridWeight (hs := hs) step) step)
    (hA : ∀ st l, IsQueryBoundP (A.answer st l) (DigestQuery prims) step)
    (st : A.State) (inputs : C.Party → Option I) :
    IsQueryBoundP (runFunctionality ThresholdLeanXmss.Dkg.publicRoles D A F st inputs) (DigestQuery prims) step := by
  let impl : QueryImpl (LocalSpec hs C + (L →ₒ R)) (StateT A.State (OracleComp (LocalSpec hs C))) :=
    (fun (t : (LocalSpec hs C).Domain) =>
      (StateT.lift (OracleComp.lift (OracleSpec.query t)) : StateT A.State (OracleComp
          (LocalSpec hs C)) _)) +
    (fun l => StateT.mk fun s => do
      let a ← A.answer s l
      pure (a.2, a.1))
  have hi : ∀ t s, IsQueryBoundP ((impl t).run s) (DigestQuery prims) (hybridWeight (hs := hs) step t) := by
    intro t s
    rcases t with t | l
    · change IsQueryBoundP ((fun a => (a, s)) <$> (liftM (OracleSpec.query
        (spec := LocalSpec hs C) t) : OracleComp _ _))
        (DigestQuery prims) (hybridWeight (L := L) step (.inl t))
      rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      rcases t with u | v
      · simp [hybridWeight, DigestQuery, digestSaltProjection]
      · simp [hybridWeight]
    · change IsQueryBoundP (A.answer s l >>= fun a => pure (a.2, a.1)) (DigestQuery prims) step
      exact (isQueryBoundP_bind (hA s l) (fun a _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  have hrun := WeightedBound.simulateQ_state impl hi (hF inputs) st
  have hswap := isQueryBoundP_bind hrun (fun out _ => isQueryBoundP_pure (DigestQuery prims)
      (out.2, out.1) 0)
  unfold runFunctionality
  split_ifs <;> (try dsimp only)
  all_goals first
    | exact isQueryBoundP_pure (DigestQuery prims) _ step
    | simpa only [Nat.add_zero, impl, ThresholdLeanXmss.Dkg.publicRoles] using hswap

/-! ## The honest head makes no digest call -/

section Honest

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma mapM_expand_no_digest (K : Constants C E) (key : Seed) : ∀ l : List ℕ,
    IsQueryBoundP (liftComp (l.mapM fun k => elementOfHash K <$> roSetup prims (C := C)
        (.expand key k)) (LocalSpec hs C))
      (DigestQuery prims) 0
  | [] => by simp only [List.mapM_nil, liftComp_pure, isQueryBoundP_pure]
  | k :: l => by
    simp only [List.mapM_cons, liftComp_bind, liftComp_map, liftComp_pure]
    refine isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_map_iff _ _ _).2
      (hashQuery_no_digest prims _ (not_digestQuery_of_ne prims _ fun _ _ h => by cases h))) fun h _ => ?_
    exact isQueryBoundP_bind (n := 0) (m := 0) (mapM_expand_no_digest K key l) fun _ _ =>
      isQueryBoundP_pure _ _ _

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma hybrid_coinKey_no_digest (K : Constants C E) (i : C.Party) :
    DigestRunBound prims (coinKey prims.hash K (hybridCheckBuildingBlocks prims.hash K i)) := by
  unfold coinKey
  apply (DigestRunBound.of_zero prims RunBound.get).bind
  intro hs
  apply (DigestRunBound.of_zero prims (hybrid_coin_queryBound prims K i 2)).bind
  intro values
  apply DigestRunBound.lift
  rw [localStep_coinKey]
  exact localStep_digestBound prims (hashQuery_no_digest prims _
    (not_digestQuery_of_ne prims _ fun _ _ h => by cases h))

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
lemma hybrid_expand_no_digest (K : Constants C E) (key : Seed) (count : ℕ) :
    DigestRunBound prims (expand prims.hash (G := CheckSpec C E) K key count) := by
  unfold expand
  apply DigestRunBound.lift
  rw [localStep_expand]
  exact localStep_digestBound prims (mapM_expand_no_digest prims K key (List.range count))

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
lemma digestRunBound_foldlM {α γ : Type} (f : α → γ → RunM (RoSpec hs C) C E (CheckSpec C E) α)
    (hf : ∀ a g, DigestRunBound prims (f a g)) : ∀ (xs : List γ) (a : α), DigestRunBound prims (xs.foldlM f a)
  | [], a => DigestRunBound.of_zero prims (RunBound.pure a)
  | g :: xs, a => by
    rw [List.foldlM_cons]
    exact (hf a g).bind prims fun a' => digestRunBound_foldlM f hf xs a'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] [SampleableType E] in
lemma sliceStep_no_digest (K : Constants C E) (i : C.Party) (τ : List E) (count : ℕ)
    (a : Shares C E × Shares C E × E) (j : ℕ) :
    DigestRunBound prims (sliceStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) τ count a
        j) := by
  obtain ⟨xs, ys, V⟩ := a
  unfold sliceStep
  exact (DigestRunBound.of_zero prims (hybrid_extendMult_queryBound prims K i _)).bind prims fun t =>
    (hybrid_challenge_no_digest prims K i).bind prims fun r => DigestRunBound.of_zero prims (RunBound.pure _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] [SampleableType E] in
lemma halvingStep_no_digest (K : Constants C E) (i : C.Party) (width : ℕ) (a : (ℕ → E) ×
    (ℕ → E) × E) (j : ℕ) :
    DigestRunBound prims (halvingStep prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i) width a
        j) := by
  obtain ⟨A, B, V⟩ := a
  unfold halvingStep
  exact (DigestRunBound.of_zero prims (hybrid_extendMult_queryBound prims K i _)).bind prims fun t =>
    (hybrid_challenge_no_digest prims K i).bind prims fun r => DigestRunBound.of_zero prims (RunBound.pure _)

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest head of the check makes no digest call.
Its hash calls are coin keys and expansions. -/
theorem checkHead_no_digest (K : Constants C E) (i : C.Party) (tuples : List (Tuple C)) :
    DigestRunBound prims (checkHead prims K i tuples) := by
  unfold checkHead
  refine (hybrid_coinKey_no_digest prims K i).bind prims fun key => (hybrid_expand_no_digest prims K key _).bind prims fun
      τ => ?_
  refine (DigestRunBound.of_zero prims (RunBound.lift (PartyBound.require _))).bind prims fun _ => ?_
  refine (digestRunBound_foldlM prims _ (fun a g => sliceStep_no_digest prims K i τ _ a g) _ _).bind prims fun p => ?_
  refine (digestRunBound_foldlM prims _ (fun a g => halvingStep_no_digest prims K i _ a g) _ _).bind prims fun p' =>
      ?_
  refine (DigestRunBound.of_zero prims (hybrid_randElements_queryBound prims K i 2)).bind prims fun w => ?_
  exact (DigestRunBound.of_zero prims (hybrid_extendMult_queryBound prims K i _)).bind prims fun q =>
    DigestRunBound.of_zero prims (RunBound.pure _)

end Honest

/-! ## The bound of the head -/

section Head

variable (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- A tail of the head makes the digest calls of one round of `W`.
The search of a challenge and the coins of the first coin make no digest call, and the head has
no digest tail. -/
def CheckStepHeadTailsDigestStatement (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg step : ℕ),
    (∀ st m, IsQueryBoundP (W.round st m) prims.Counted step) →
    ∀ n live s, IsQueryBoundP (checkStepHeadTails prims K D W knownE knownB count L tg n live
        s) (DigestQuery prims) step

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The digest calls of the head of the check under the wrapper with no digest tail.
With `R = halvings counts.sum` they are at most `2 * (2 * R + 3) * step`. -/
theorem head_digestBound (K : Constants C E) (D : C.Coalition) (hsims : CheckStepSimsCountedStatement prims K
    D)
    (ht : CheckStepHeadTailsDigestStatement prims K D) (hrt : CheckStepRtailsCountedStatement prims K
        D)
    (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
        (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit))
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop) (step : ℕ)
    (hW : ∀ st m, IsQueryBoundP (W.round st m) prims.Counted step) (counts : List ℕ) (L tg : ℕ)
    (x : C.Party → List (Tuple C)) (st : W.State) :
    IsQueryBoundP (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D
      (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
        (checkStepHeadTails prims K D W knownE knownB counts.sum L tg))
      (checkFunctionalities K) (2 * halvings counts.sum + 3) ((st, ⟨knownHist K D x, []⟩), 0)
          (headAt prims K L tg x))
      (DigestQuery prims) (2 * (2 * halvings counts.sum + 3) * step) := by
  have hround : ∀ s m, IsQueryBoundP ((relabel (withMemory W (CheckStepMemory C E) ⟨knownHist K D x,
      []⟩)
      (checkReply (C := C) (E := E))).round s m) (DigestQuery prims) step := fun s m =>
    (isQueryBoundP_map_iff (p := (DigestQuery prims)) _ _ _).2 (counted_digestBound prims (hW s.1 m))
  have hr := roundScheduled_round_bound (p := (DigestQuery prims)) D
    (relabel (withMemory W (CheckStepMemory C E) ⟨knownHist K D x,
        []⟩) (checkReply (C := C) (E := E)))
    (checkStepSims prims K D W knownE knownB) names (checkStepHeadTails prims K D W knownE knownB counts.sum L
        tg) (fun _ => digestSurv D)
    (checkStepRtails K D W knownE counts.sum) step step hround
    (fun n live s => counted_digestBound prims (hrt W knownE counts.sum step hW n live s))
  have ha := roundScheduled_answer_bound (p := (DigestQuery prims)) D
    (relabel (withMemory W (CheckStepMemory C E) ⟨knownHist K D x,
        []⟩) (checkReply (C := C) (E := E)))
    (checkStepSims prims K D W knownE knownB) names (checkStepHeadTails prims K D W knownE knownB counts.sum L
        tg) (fun _ => digestSurv D)
    (checkStepRtails K D W knownE counts.sum) step step
    (fun n s l => counted_digestBound prims (hsims W knownE knownB step hW n s l))
    (ht W knownE knownB counts.sum L tg step hW)
  have h := executePhase_digestBound prims D
    (checkStepWrapperWith prims K D W knownE knownB counts.sum (knownHist K D x) names
      (checkStepHeadTails prims K D W knownE knownB counts.sum L tg))
    (checkFunctionalities K) (step + step) hr
    (fun s inputs => runFunctionality_digestBound prims D _ (checkFunctionalities K) (step + step)
      (fun inputs => checkFunctionalities_queryBound K D inputs (step + step)) ha s inputs)
    (2 * halvings counts.sum + 3) ((st, ⟨knownHist K D x, []⟩), 0) (headAt prims K L tg x) (fun _ => 0)
    (fun i _ => checkHead_no_digest prims K i (x i) _)
  refine h.mono ?_
  rw [Finset.sum_const_zero, Nat.add_zero]
  exact le_of_eq (by ring)

/-- The charge of the hiding of the salted digests for the head and the round of the adversary is in
`checkStepError`. -/
theorem head_slack (x step n : ℕ) (hx : x ≤ 2 * (2 * halvings n + 3) * step) :
    x + step ≤ 4 * checkRounds n * step := by
  unfold checkRounds
  nlinarith [hx, Nat.zero_le (halvings n * step), Nat.zero_le step]

end Head

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-! ## Test 2, a wrong receiver set -/

/-- The two values of `F_coin`, with the count as `runFunctionality_coin_local` types it. -/
abbrev CoinValues (D : C.Coalition) (E : Type) :=
  Fin (firstInput fun i : C.Party => if i ∈ D.1 then (none : Option ℕ) else some 2) → E

/-- The values in an output of the functionalities of the check. -/
def coinOutput : (List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit) → Option (List E)
  | .inl (.inl values) => some values
  | _ => none

/-- The outputs of `F_coin` for the values `v` and the reply `r`. -/
def coinOutputs (D : C.Coalition) (v : CoinValues D E) (r : CheckAnswer C E) (i : C.Party) :
    Option ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit)) :=
  if i ∉ D.1 ∧ i ∈ coinReply r then some (Sum.inl (Sum.inl (List.ofFn v))) else none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The normal form of a call of `F_coin` for two values from a full start, as `callPhase_eq` takes
it. -/
theorem coinRun_form (K : Constants C E) (D : C.Coalition) (A : CheckAdversary (RoSpec hs C) C E)
    (st : A.State) :
    runFunctionality ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) st
        (fun i => if i ∈ D.1 then none else some (Sum.inl (Sum.inl 2))) =
      liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C) >>= fun v =>
        A.answer st (Sum.inl (Sum.inl (List.ofFn v))) >>= fun a =>
          (pure () : OracleComp (LocalSpec hs C) Unit) >>= fun _ => pure
              (a.1, coinOutputs D v a.2) := by
  unfold checkFunctionalities
  rw [runFunctionality_sum_inl D A _ _ st (fun _ => Sum.inl 2),
    runFunctionality_sum_inl D (leftAdversary A) _ _ st (fun _ => 2),
    runFunctionality_coin_local D (leftAdversary (leftAdversary A)) st _ (fun i hi => by simp [hi])]
  simp only [leftAdversary, map_bind, bind_assoc, pure_bind, map_pure]
  refine bind_congr fun v => bind_congr fun a => ?_
  congr 2
  funext i
  unfold coinOutputs
  rcases a with ⟨s, (r | r) | r⟩ <;> by_cases hi : i ∈ D.1 <;>
    simp [hi, coinReply] <;> exact Finset.notMem_empty i

omit [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
/-- The premise `hnames` of `callPhase_tail` at `F_coin`, for a `names` that reports the
receivers. -/
theorem coin_hnames (D : C.Coalition) (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop)
    (hn : NamesReceivers D names) (v : CoinValues D E) (r : CheckAnswer C E) (j : C.Party)
        (hj : j ∉ D.1) :
    ((coinOutputs D v r j).bind coinOutput).isSome ↔ names (Sum.inl (Sum.inl
        (List.ofFn v))) r j := by
  rw [hn _ _ j hj]
  unfold coinOutputs
  by_cases h : j ∈ coinReply r <;> simp [hj, h, checkStepNames, coinOutput]

omit [Fintype E] in
/-- Test 1, the wrapper side.
For each adversary `W`, the tail in the reply to `F_coin` at position `k` is the tail after the
phase of this call.
It runs exactly when the output of `F_coin` is a partial abort. -/
theorem coinPhase_tail (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition)
    (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
        (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg : ℕ)
    (hist : C.Party → C.Term → List Bit) (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop)
    (hn : NamesReceivers D names) (fuel : ℕ) (st : W.State × CheckStepMemory C E) (k : ℕ) :
    SameRun prims
      (RealNetworkGP.callPhase D (checkStepWrapperWith prims K D W knownE knownB count hist names
          (checkStepTails prims K D W knownE knownB count L
              tg)) (checkFunctionalities K) (fuel + 1) (st, k)
        (fun _ => Sum.inl (Sum.inl 2)) (fun _ => coinOutput))
      (RealNetworkGP.callPhase D (checkStepWrapperWith prims K D W knownE knownB count hist names
          RealNetworkGP.noTails)
          (checkFunctionalities K) (fuel + 1) (st, k) (fun _ => Sum.inl (Sum.inl 2))
              (fun _ => coinOutput) >>=
        fun r => if PartialOut D r.2 then
          (fun s' => ((s', r.1.2), r.2)) <$> checkStepTails prims K D W knownE knownB count L tg k
              (liveSet D r.2) r.1.1
        else pure r) := by
  have h := RealNetworkGP.callPhase_tail D (checkFunctionalities K) (fun _ => Sum.inl (Sum.inl 2))
    (fun _ => coinOutput) (liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C))
    (fun v => Sum.inl (Sum.inl (List.ofFn v))) (fun _ _ => (pure () : OracleComp
        (LocalSpec hs C) Unit))
    (fun v r _ => coinOutputs D v r) prims
    (relabel (withMemory W (CheckStepMemory C E) ⟨hist, []⟩) (checkReply (C := C) (E := E)))
    (checkStepSims prims K D W knownE knownB) names (checkStepTails prims K D W knownE knownB count L tg)
    (fun A st => coinRun_form K D A st) (fun v r _ j hj => coin_hnames D names hn v r j hj) fuel st
        k
  rw [RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun _ => Sum.inl (Sum.inl 2))
      (fun _ => coinOutput)
      (liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C)) (fun v => Sum.inl (Sum.inl (List.ofFn v)))
      (fun _ _ => (pure () : OracleComp (LocalSpec hs C) Unit)) (fun v r _ => coinOutputs D v r) _
      (fun st => coinRun_form K D _ st),
    RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun _ => Sum.inl (Sum.inl 2))
        (fun _ => coinOutput)
      (liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C)) (fun v => Sum.inl (Sum.inl (List.ofFn v)))
      (fun _ _ => (pure () : OracleComp (LocalSpec hs C) Unit)) (fun v r _ => coinOutputs D v r) _
      (fun st => coinRun_form K D _ st)] at h
  rw [RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun _ => Sum.inl (Sum.inl 2))
      (fun _ => coinOutput)
      (liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C)) (fun v => Sum.inl (Sum.inl (List.ofFn v)))
      (fun _ _ => (pure () : OracleComp (LocalSpec hs C) Unit)) (fun v r _ => coinOutputs D v r) _
      (fun st => coinRun_form K D _ st),
    RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun _ => Sum.inl (Sum.inl 2))
        (fun _ => coinOutput)
      (liftComp ($ᵗ (CoinValues D E)) (LocalSpec hs C)) (fun v => Sum.inl (Sum.inl (List.ofFn v)))
      (fun _ _ => (pure () : OracleComp (LocalSpec hs C) Unit)) (fun v r _ => coinOutputs D v r) _
      (fun st => coinRun_form K D _ st)]
  exact h

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- The head of a check with a tuple takes exactly `2 * halvings count + 3` calls on each path with
no abort.
They are the first coin, two calls for each step, `F_rand` and `F_extendMult`. -/
def HeadTimedStatement (K : Constants C E) : Prop :=
  ∀ (L tg : ℕ) (i : C.Party) (tuples : List (Tuple C)), (tuples.map (·.count)).sum ≠ 0 →
    Timed (2 * halvings (tuples.map (·.count)).sum + 3)
      ((checkHead prims K i tuples).run ⟨filledHistory K i tuples, L, tg⟩).run

/-- The check in the hybrid model is its head and then its rest, for each adversary.
An operator with no output of the head does not start the rest. -/
def HybridCutStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (A : CheckAdversary (RoSpec hs C) C E) (counts : List ℕ) (L tg : ℕ) (x : C.Party → List
      (Tuple C))
    (st : A.State), counts.sum ≠ 0 → (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) →
    SameRun prims
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) (checkRounds counts.sum) st
          (checkAt prims K L tg x))
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) (2 * halvings counts.sum + 3) st
          (headAt prims K L tg x) >>=
        fun r => hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) 5 r.1
          (fun i => (r.2 i).elim failure (restAt prims K i)))

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
/-- The live operators of a phase start with one computation `oa` of `H`.
When an honest operator is live, the phase is `oa` one time and then the phase on its result. -/
def HoistStatement (prims : Primitives hs C) (D : C.Coalition) : Prop :=
  ∀ {I O L R α γ σ : Type} (A : HybridAdversary (RoSpec hs C) C E L R) (F : Functionality
      (RoSpec hs C) C I O L R) (fuel : ℕ)
    (st : A.State) (oa : OracleComp (RoSpec hs C) γ) (inputs : C.Party → Option σ)
    (next : C.Party → γ → σ → PartyM (RoSpec hs C) C E (CallSpec I O) α), (∃ i ∉ D.1,
        (inputs i).isSome) →
    SameRun prims
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st fun i =>
        (inputs i).elim failure fun hs => oracleStep oa >>= fun c => next i c hs)
      (liftComp oa (LocalSpec hs C) >>= fun c =>
        hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st fun i =>
            (inputs i).elim failure fun hs => next i c hs)

/-- The real `Coin` of `count` values on the drawn PRSS outputs `rnd`. -/
def realCoinPhase {I O L R : Type} (K : Constants C E) (D : C.Coalition) (A : HybridAdversary
    (RoSpec hs C) C E L R)
    (F : Functionality (RoSpec hs C) C I O L R) (rnd : C.Party → PrssOutput C E) (count fuel : ℕ)
        (st : A.State)
    (inputs : C.Party → Option Unit) : OracleComp (LocalSpec hs C) (A.State × (C.Party → Option
        (ℕ → E))) :=
  hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D A F fuel st fun i =>
    (inputs i).elim failure fun _ => openSh K (localContext i) (conv K (localContext i)
        (rnd i).1) count

/-- The block hop of `Coin` from a full start, at position `k` of the schedule.
The real coin opens the drawn PRSS output of the label.
The hybrid coin is a call of `F_coin` with the wrapper and no tail. -/
def CoinHopStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count : ℕ)
        (hist : C.Party → C.Term → List Bit)
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop), NamesReceivers D names →
    ∀ (k fuel fuel' : ℕ) (s : W.State × CheckStepMemory C E),
      SameRun prims
        (do
          let fresh ← liftComp ($ᵗ (C.Term → Fin 2 → E)) (LocalSpec hs C)
          let freshPair ← liftComp ($ᵗ (C.Pair → Fin 2 → E)) (LocalSpec hs C)
          (fun r => (r.1, fun i => (r.2 i).map (vector 2))) <$>
            realCoinPhase K D W (noFunctionality) (frandShare D 2 (knownE k).1
                (knownE k).2 fresh freshPair) 2
              (fuel + 1) s.1 (fun _ => some ()))
        ((fun r => (r.1.1.1, r.2)) <$> RealNetworkGP.callPhase D
          (checkStepWrapperWith prims K D W knownE knownB count hist names RealNetworkGP.noTails)
          (checkFunctionalities K) (fuel' + 1) (s, k) (fun _ => Sum.inl (Sum.inl 2))
              (fun _ => coinOutput))

/-- The shares in an output of the functionalities of the check. -/
def extendOutput : (List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit) → Option (Shares C E)
  | .inl (.inr z) => some z
  | _ => none

/-- The real `extendMult` at operator `i`, as `drawnCheckBuildingBlocks` runs it on the drawn PRSS
output `rnd i`.
It returns the output and the state of the run. -/
def realExtendProg (K : Constants C E) (rnd : C.Party → PrssOutput C E) (i : C.Party)
    (p : List (Product C E) × RunState C) : PartyM (RoSpec hs C) C E RealSpec
        (Shares C E × RunState C) :=
  (do
    let _ ← freshLabel
    reshare K (localContext i) (elementCodec prims.hash K) (rnd i)
      (fun g => match p.1[g]?
          with | some q => productShare K (localContext i) q | none => 0) p.1.length).run p.2

/-- The state of the run of operator `i` after a call of `F_extendMult` for two products with the
output `z`. -/
def extendState (K : Constants C E) (i : C.Party) (rs : RunState C) (z : Shares C E) : RunState C :=
  ⟨recordHistory prims K i rs.history z 2, rs.label + 1, rs.tag⟩

/-- The block hop of `extendMult` for two products from a full start, at position `k` of the
schedule.
Both sides return the output and the state of the run. -/
def ExtendHopStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count : ℕ)
        (hist : C.Party → C.Term → List Bit)
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop), NamesReceivers D names →
    ∀ (k fuel fuel' : ℕ) (s : W.State × CheckStepMemory C E) (products : C.Party → List (Product C
        E))
      (rs : C.Party → RunState C), (∀ i, i ∉ D.1 → (products i).length = 2) →
      SameRun prims
        (do
          let fresh ← liftComp ($ᵗ (C.Term → Fin 2 → E)) (LocalSpec hs C)
          let freshPair ← liftComp ($ᵗ (C.Pair → Fin 2 → E)) (LocalSpec hs C)
          hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D W (noFunctionality) (fuel + 1) s.1 fun i =>
            realExtendProg prims K (frandShare D 2 (knownE k).1 (knownE k).2 fresh freshPair) i
                (products i, rs i))
        ((fun r => (r.1.1.1, r.2)) <$> RealNetworkGP.callPhase D
          (checkStepWrapperWith prims K D W knownE knownB count hist names RealNetworkGP.noTails)
          (checkFunctionalities K) (fuel' + 1) (s, k) (fun i => Sum.inl (Sum.inr (products i)))
          (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z)))

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

open RealNetworkSchedule

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-! ## The cut of a check with any building blocks -/

section Cut

variable [Field E] [Algebra Bit E] {κ : Type} {G : OracleSpec κ}
  (hash : Hash C (OracleComp (unifSpec + RoSpec hs C)))

/-- The check with the building blocks `bb` up to the masked multiplication of the randomization.
It returns the last elements `A 0` and `B 0`, the claim `D`, the mask `w` and the output `q`. -/
def checkHeadOf (K : Constants C E) (ctx : Context C) (bb : CheckBuildingBlocks
    (RoSpec hs C) C E G) (tuples : List (Tuple C)) :
    RunM (RoSpec hs C) C E G (E × E × E × Shares C E × Shares C E) := do
  let count := (tuples.map (·.count)).sum
  let τ ← expand hash K (← coinKey hash K bb) (coins count)
  StateT.lift (require (∀ b < sliceBits, τ.getD b 0 ≠ 0))
  let p ← (List.range sliceBits).foldlM (sliceStep hash K ctx bb τ count)
    ((fun T k => wordWeightOf K τ count k * liftedPart tuples
        (·.x) T k : Shares C E), liftedPart tuples (·.y),
      conv K ctx (claimOf K τ count (liftedPart tuples (·.z))) 0)
  let p' ← (List.range (halvings count - sliceBits)).foldlM (halvingStep hash K ctx bb
      (sliceWidth count))
    (conv K ctx p.1, conv K ctx p.2.1, p.2.2)
  let w ← bb.randElements 2
  let wa := conv K ctx w.1 0
  let wb := conv K ctx w.1 1
  let q ← bb.extendMult [.shamir (fun _ => wa) (fun _ => wb) 1,
    .shamir (fun _ => wa + p'.1 0) (fun _ => wb + p'.2.1 0) 1]
  pure (p'.1 0, p'.2.1 0, p'.2.2, w.1, q)

/-- The check with the building blocks `bb` from the salts of the digests. -/
def checkRestOf (K : Constants C E) (ctx : Context C) (bb : CheckBuildingBlocks (RoSpec hs C) C E G)
    (v : E × E × E × Shares C E × Shares C E) : RunM (RoSpec hs C) C E G Unit := do
  let wa := conv K ctx v.2.2.2.1 0
  let wb := conv K ctx v.2.2.2.1 1
  let q₀ := conv K ctx v.2.2.2.2 0
  let q₂ := conv K ctx v.2.2.2.2 1
  let salts ← bb.randBits 256
  compareDigests hash ctx salts.1
  let r ← challenge hash K bb
  let opened ← StateT.lift (openSh K ctx (fun k => match k with
    | 0 => wa + r * (wa + v.1)
    | 1 => wb + r * (wb + v.2.1)
    | _ => q₀ + (v.2.2.1 + q₀ + q₂) * r + q₂ * r ^ 2) 3)
  StateT.lift (require (opened 0 * opened 1 = opened 2))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A check with a tuple is its head and then its rest, for each choice of the building blocks. -/
theorem check_headOf_restOf (K : Constants C E) (ctx : Context C) (bb : CheckBuildingBlocks
    (RoSpec hs C) C E G)
    (tuples : List (Tuple C)) (h : (tuples.map (·.count)).sum ≠ 0) :
    check hash K ctx bb tuples = checkHeadOf hash K ctx bb tuples >>= checkRestOf hash K ctx bb := by
  rw [check_eq hash K ctx bb tuples h]
  simp only [checkHeadOf, checkRestOf, bind_assoc, pure_bind]
  refine bind_congr fun key => bind_congr fun τ => bind_congr fun _ => bind_congr fun p =>
    bind_congr fun p' => ?_
  obtain ⟨A, B, V⟩ := p'
  rfl

end Cut

section RealCut

variable (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- The head of the real check on drawn values at operator `i`. -/
def drawnHeadAt {m : ℕ} (K : Constants C E) (D : C.Coalition) (L tg : ℕ)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (tables : DrawTables C E m)
    (x : C.Party → List (Tuple C)) (i : C.Party) :
    PartyM (RoSpec hs C) C E RealSpec ((E × E × E × Shares C E × Shares C E) × RunState C) :=
  (checkHeadOf prims.hash K (localContext i) (drawnCheckBuildingBlocks prims K D L knownE knownB tables i) (x i)).run
    ⟨filledHistory K i (x i), L, tg⟩

/-- The rest of the real check on drawn values at operator `i`, from the output of its head. -/
def drawnRestAt {m : ℕ} (K : Constants C E) (D : C.Coalition) (L : ℕ)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (tables : DrawTables C E m)
        (i : C.Party)
    (p : (E × E × E × Shares C E × Shares C E) × RunState C) : PartyM
        (RoSpec hs C) C E RealSpec Unit :=
  (checkRestOf prims.hash K (localContext i) (drawnCheckBuildingBlocks prims K D L knownE knownB tables i) p.1).run'
      p.2

/-- The head of the real check on drawn values takes exactly `2 * halvings count + 2` rounds on each
path with no abort.
They are the first coin, two rounds for each step, and the masked multiplication.
The draw of the mask is local. -/
def RealHeadTimedStatement (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ {m : ℕ} (L tg : ℕ) (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (tables : DrawTables C E m)
    (x : C.Party → List (Tuple C)) (i : C.Party), ((x i).map (·.count)).sum ≠ 0 →
    Timed (2 * halvings ((x i).map (·.count)).sum + 2) (drawnHeadAt prims K D L tg knownE knownB tables x
        i).run

/-- The real check on drawn values is its head and then its rest.
The head has `2 * R + 2` steps and the rest has 6, which are the 3 rounds of the rest and 3
spare steps of `checkRounds`. -/
def RealCutStatement (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition) : Prop :=
  ∀ (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
      (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (counts : List ℕ) (L tg : ℕ)
    (tables : DrawTables C E (RealNetworkSchedule.checkLabels counts.sum)) (x : C.Party → List
        (Tuple C))
    (st : W.State), counts.sum ≠ 0 → (∀ i, i ∉ D.1 → (x i).map (·.count) = counts) →
    SameRun prims
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D W (noFunctionality) (checkRounds counts.sum) st
        (drawnCheckAt prims K D L tg knownE knownB tables x))
      (hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D W (noFunctionality) (2 * halvings counts.sum + 2) st
          (drawnHeadAt prims K D L tg knownE knownB tables x) >>= fun r =>
        hybridExecutePhase ThresholdLeanXmss.Dkg.publicRoles D W (noFunctionality) 6 r.1
          (fun i => (r.2 i).elim failure (drawnRestAt prims K D L knownE knownB tables i)))

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The head in the hybrid model is `checkHeadOf` with the building blocks of the hybrid model. -/
theorem checkHead_eq (K : Constants C E) (i : C.Party) (tuples : List (Tuple C)) :
    checkHead prims K i tuples = checkHeadOf prims.hash K (localContext i) (hybridCheckBuildingBlocks prims.hash K i)
        tuples := rfl

end RealCut

/-! ## The tail in the reply to `F_extendMult` -/

section Extend

variable (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-- The inputs of a call from a full start. -/
abbrev fullInputs {I : Type} (D : C.Coalition) (inp : C.Party → I) : C.Party → Option I :=
  fun i => if i ∈ D.1 then none else some (inp i)

/-- The outputs of `F_extendMult` for the products `products`, the reply `r` and the fresh table. -/
def extendOutputs (K : Constants C E) (D : C.Coalition) (products : C.Party → List (Product C E))
    (r : CheckAnswer C E) (fresh : C.Term → Fin (firstInput (fullInputs D products)).length → E)
        (i : C.Party) :
    Option ((List E ⊕ Shares C E) ⊕ (PrssOutput C E ⊕ PrssOutput C Bit)) :=
  (multFinish D (firstInput (fullInputs D products)).length (filler K .peer)
    (fun g => extendTotal K D (fullInputs D products) g + (extendReply r).1 g) (extendReply r).2.1
    (extendReply r).2.2.1 (extendReply r).2.2.2 fresh i).map fun z => Sum.inl (Sum.inr z)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The normal form of a call of `F_extendMult` from a full start, as `callPhase_eq` takes it. -/
theorem extendRun_form (K : Constants C E) (D : C.Coalition) (A : CheckAdversary (RoSpec hs C) C E)
    (st : A.State) (products : C.Party → List (Product C E)) :
    runFunctionality ThresholdLeanXmss.Dkg.publicRoles D A (checkFunctionalities K) st
        (fun i => if i ∈ D.1 then none else some (Sum.inl (Sum.inr (products i)))) =
      (pure () : OracleComp (LocalSpec hs C) Unit) >>= fun _ =>
        A.answer st (Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products)))) >>= fun a =>
          liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
              (LocalSpec hs C) >>=
            fun fresh => pure (a.1, extendOutputs K D products a.2 fresh) := by
  unfold checkFunctionalities
  rw [runFunctionality_sum_inl D A _ _ st (fun i => Sum.inr (products i)),
    runFunctionality_sum_inr D (leftAdversary A) _ _ st products,
    runFunctionality_extend_local K D (rightAdversary (leftAdversary A)) st _
        (fun i hi => by simp [hi])]
  simp only [leftAdversary, rightAdversary, map_bind, bind_assoc, pure_bind, map_pure]
  refine bind_congr fun a => bind_congr fun fresh => ?_
  congr 2
  funext i
  unfold extendOutputs
  rcases a with ⟨s, (r | r) | r⟩ <;> rw [Option.map_map] <;> rfl

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The premise `hnames` of `callPhase_tail` at `F_extendMult`, for a `names` that reports the
receivers. -/
theorem extend_hnames (K : Constants C E) (D : C.Coalition)
    (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop) (hn : NamesReceivers D names)
    (products : C.Party → List (Product C E)) (rs : C.Party → RunState C) (r : CheckAnswer C E)
    (fresh : C.Term → Fin (firstInput (fullInputs D products)).length → E) (j : C.Party)
        (hj : j ∉ D.1) :
    ((extendOutputs K D products r fresh j).bind
      fun o => (extendOutput o).map fun z => (z, extendState prims K j (rs j) z)).isSome ↔
      names (Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products)))) r j := by
  rw [hn _ _ j hj]
  unfold extendOutputs multFinish
  by_cases h : j ∈ (extendReply r).2.2.2 <;> simp [hj, h, checkStepNames, extendOutput]

omit [Fintype E] [DecidableEq E] in
/-- For each adversary `W` and each `tails`, the tail in the reply to `F_extendMult` at position `k`
is the tail after the phase of this call.
It runs exactly when the output is a partial abort. -/
theorem extendPhase_tail (prims : Primitives hs C) (K : Constants C E) (D : C.Coalition)
    (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty) (knownE : ℕ → Shares C E ×
        (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count : ℕ)
    (hist : C.Party → C.Term → List Bit) (names : CheckLeak C E → CheckAnswer C E → C.Party → Prop)
    (hn : NamesReceivers D names)
    (tails : ℕ → Finset C.Party → W.State × CheckStepMemory C E → OracleComp (LocalSpec hs C)
        (W.State × CheckStepMemory C E))
    (products : C.Party → List (Product C E)) (rs : C.Party → RunState C) (fuel : ℕ)
    (st : W.State × CheckStepMemory C E) (k : ℕ) :
    SameRun prims
      (RealNetworkGP.callPhase D (checkStepWrapperWith prims K D W knownE knownB count hist names tails)
        (checkFunctionalities K) (fuel + 1) (st, k) (fun i => Sum.inl (Sum.inr (products i)))
        (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z)))
      (RealNetworkGP.callPhase D (checkStepWrapperWith prims K D W knownE knownB count hist names
          RealNetworkGP.noTails)
          (checkFunctionalities K) (fuel + 1) (st, k) (fun i => Sum.inl (Sum.inr (products i)))
          (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z)) >>=
        fun r => if PartialOut D r.2 then
          (fun s' => ((s', r.1.2), r.2)) <$> tails k (liveSet D r.2) r.1.1
        else pure r) := by
  have h := RealNetworkGP.callPhase_tail D (checkFunctionalities K) (fun i => Sum.inl (Sum.inr
      (products i)))
    (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z))
    (pure () : OracleComp (LocalSpec hs C) Unit)
    (fun _ => Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products))))
    (fun _ _ => liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
        (LocalSpec hs C))
    (fun _ r fresh => extendOutputs K D products r fresh) prims
    (relabel (withMemory W (CheckStepMemory C E) ⟨hist, []⟩) (checkReply (C := C) (E := E)))
    (checkStepSims prims K D W knownE knownB) names tails
    (fun A st => extendRun_form K D A st products)
    (fun _ r fresh j hj => extend_hnames prims K D names hn products rs r fresh j hj) fuel st k
  rw [RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun i => Sum.inl (Sum.inr
      (products i)))
      (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z))
      (pure () : OracleComp (LocalSpec hs C) Unit)
      (fun _ => Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products))))
      (fun _ _ => liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
          (LocalSpec hs C))
      (fun _ r fresh => extendOutputs K D products r fresh) _
          (fun st => extendRun_form K D _ st products),
    RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun i => Sum.inl (Sum.inr (products i)))
      (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z))
      (pure () : OracleComp (LocalSpec hs C) Unit)
      (fun _ => Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products))))
      (fun _ _ => liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
          (LocalSpec hs C))
      (fun _ r fresh => extendOutputs K D products r fresh) _
          (fun st => extendRun_form K D _ st products)] at h
  rw [RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun i => Sum.inl (Sum.inr
      (products i)))
      (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z))
      (pure () : OracleComp (LocalSpec hs C) Unit)
      (fun _ => Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products))))
      (fun _ _ => liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
          (LocalSpec hs C))
      (fun _ r fresh => extendOutputs K D products r fresh) _
          (fun st => extendRun_form K D _ st products),
    RealNetworkGP.callPhase_eq D (checkFunctionalities K) (fun i => Sum.inl (Sum.inr (products i)))
      (fun i o => (extendOutput o).map fun z => (z, extendState prims K i (rs i) z))
      (pure () : OracleComp (LocalSpec hs C) Unit)
      (fun _ => Sum.inl (Sum.inr (extendView K D.1 (fullInputs D products))))
      (fun _ _ => liftComp ($ᵗ (C.Term → Fin (firstInput (fullInputs D products)).length → E))
          (LocalSpec hs C))
      (fun _ r fresh => extendOutputs K D products r fresh) _
          (fun st => extendRun_form K D _ st products)]
  exact h

end Extend

end ThresholdLeanXmssSecurity.RealNetworkCheckWrapper

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkBlockHops

open RealNetworkSchedule RealNetworkCheckWrapper

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] in
/-- A result of a simulated run is a result of the run. -/
theorem fst_mem_support_run (prims : Primitives hs C) {α : Type} (oa : OracleComp
    (LocalSpec hs C) α)
    (cache : hs.QueryCache) (z : α × hs.QueryCache)
    (hz : z ∈ support ((simulateQ (prims.localAnswer) oa).run cache)) : z.1 ∈ support oa :=
  support_simulateQ_run'_subset (prims.localAnswer) oa cache (by
    simp only [StateT.run'_eq, support_map, Set.mem_image]; exact ⟨z, hz, rfl⟩)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem exists_of_mem_support_map {α β : Type} (f : α → β) (oa : OracleComp (LocalSpec hs C) α)
    (y : β)
    (h : y ∈ support (f <$> oa)) : ∃ x ∈ support oa, f x = y :=
  (Set.mem_image _ _ _).1 ((support_map _ _).subst (motive := fun S => y ∈ S) h)

omit [Fintype E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Each tail of the wrapper keeps the memory. -/
theorem checkStepTails_memory (K : Constants C E) (D : C.Coalition) (W : HybridAdversary
    (RoSpec hs C) C E PEmpty PEmpty)
    (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg n : ℕ)
        (live : Finset C.Party)
    (s : W.State × CheckStepMemory C E) :
    ∀ y ∈ support (checkStepTails prims K D W knownE knownB count L tg n live s), y.2 = s.2 := by
  intro y hy
  unfold checkStepTails at hy
  split_ifs at hy <;> simp only [support_map, Set.mem_image, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hy
  all_goals first
    | (subst hy; rfl)
    | (obtain ⟨x, -, rfl⟩ := hy; rfl)
    | (obtain ⟨x, -, hy⟩ := hy
       split_ifs at hy <;> simp only [support_map, Set.mem_image, support_pure,
           Set.mem_singleton_iff] at hy
       all_goals first | (subst hy; rfl) | (obtain ⟨x, -, rfl⟩ := hy; rfl))

end ThresholdLeanXmssSecurity.RealNetworkBlockHops

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkALP

open RealNetworkSchedule RealNetworkCheckWrapper

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support OracleComp.IsQueryBoundP

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

end ThresholdLeanXmssSecurity.RealNetworkALP

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkALP

open RealNetworkSchedule RealNetworkCheckWrapper

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support OracleComp.IsQueryBoundP

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-! ## The bound of a phase at the domain of the digest calls -/

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

/-! ## Test 3, the replay of the challenge search -/

section Replay

variable (prims : Primitives hs C)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The tail of `Coin` makes the counted calls of one round of the adversary. -/
theorem coinTail_counted {L R : Type} (K : Constants C E) (D : C.Coalition) (A : HybridAdversary
    (RoSpec hs C) C E L R) (step : ℕ)
    (hr : ∀ st sent, IsQueryBoundP (A.round st sent) prims.Counted step) (known : Shares C E)
    (knownPairs : C.Party → C.Party → ℕ → E) (count : ℕ) (live : Finset C.Party) (st : A.State) :
    IsQueryBoundP (RealNetworkCheckWrapper.coinTail K D A known knownPairs count live
        st) prims.Counted step := by
  unfold RealNetworkCheckWrapper.coinTail
  exact two_samples_counted prims _ _ _ step fun _ _ => round_fst_counted prims A step hr st _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The tail of a peer reshare makes the counted calls of one round of the adversary. -/
theorem reshareTail_counted {L R : Type} (K : Constants C E) (D : C.Coalition) (A : HybridAdversary
    (RoSpec hs C) C E L R)
    (step : ℕ) (hr : ∀ st sent, IsQueryBoundP (A.round st sent) prims.Counted step)
        (known : Shares C E)
    (knownPairs : C.Party → C.Party → ℕ → E) (count : ℕ) (live : Finset C.Party) (st : A.State) :
    IsQueryBoundP (RealNetworkCheckWrapper.reshareTail K D (elementCodec prims.hash K) A known knownPairs
        count live st) prims.Counted
      step := by
  unfold RealNetworkCheckWrapper.reshareTail
  exact two_samples_counted prims _ _ _ step fun _ _ => round_fst_counted prims A step hr st _

end Replay

end ThresholdLeanXmssSecurity.RealNetworkALP

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkHeadCounts

open RealNetworkSchedule RealNetworkCheckWrapper RealNetworkRC RealNetworkALP

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MonadAttach.support OracleComp.IsQueryBoundP

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

section Generic

variable {κ β : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]

/-- A sequence of `N` computations with at most `n` calls of `p` each makes at most `N * n`
calls. -/
theorem isQueryBoundP_sequenceFin_le {n : ℕ} :
    ∀ {N : ℕ} (f : Fin N → OracleComp spec β), (∀ i, IsQueryBoundP (f i) p n) →
      IsQueryBoundP (OverPermutation.sequenceFin f) p (N * n)
  | 0, f, _ => by simp [OverPermutation.sequenceFin]
  | N + 1, f, h => by
    simp only [OverPermutation.sequenceFin]
    refine (isQueryBoundP_bind (h 0) fun _ _ => isQueryBoundP_bind (m := 0)
      (isQueryBoundP_sequenceFin_le (fun i : Fin N => f i.succ) fun i => h i.succ) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono ?_
    rw [Nat.succ_mul]
    omega

end Generic

section Digest

variable (prims : Primitives hs C)
variable {P : (LocalSpec hs C).Domain → Prop} [DecidablePred P]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A digest of a live holder makes one digest call. -/
theorem liveCol_digest (live : C.Party → Prop) (salts : C.Party → Shares C Bit)
    (hist : C.Party → C.Term → List Bit)
    (T : C.Term) (i : C.Party) : IsQueryBoundP (liveCol prims live salts hist T i) (DigestQuery prims) 1 := by
  unfold liveCol
  split_ifs
  · exact oneDigestQuery_digestBound prims _ _
  · exact isQueryBoundP_pure _ _ _

end Digest

section Parts

variable (prims : Primitives hs C)
variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType E]
attribute [local instance] inhabitedField

omit [Fintype E] [DecidableEq E] [SampleableType E] in
omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The coin simulator makes the counted calls of one reply and one round of its adversary. -/
theorem coinSimAnswer_counted [SampleableType E] (K : Constants C E) (D : C.Coalition)
    (A : HybridAdversary (RoSpec hs C) C E Unit (Shares C E × (C.Party → C.Party → ℕ → E)))
        (step : ℕ)
    (ha : ∀ st, IsQueryBoundP (A.answer st ()) prims.Counted 0) (hr : ∀ st m, IsQueryBoundP
        (A.round st m) prims.Counted step)
    (n : ℕ) (vals : List E) (st : A.State) : IsQueryBoundP (coinSimAnswer K D A n vals st)
        prims.Counted step := by
  unfold coinSimAnswer
  refine (isQueryBoundP_bind (n := 0) (m := step) (ha st) fun a _ => ?_).mono (by omega)
  exact two_samples_counted prims _ _ _ step fun _ _ =>
    (isQueryBoundP_bind (m := 0) (hr _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [Fintype E] [DecidableEq E] [SampleableType E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The peer-reshare simulator makes the counted calls of one reply and one round of its
adversary. -/
theorem peerSimAnswer_counted {M : Type} [Field M] [SampleableType M] (K : Constants C E)
    (D : C.Coalition)
    (A : HybridAdversary (RoSpec hs C) C E Unit (Shares C M × (C.Party → C.Party → ℕ → M)))
        (codec : Codec (RoSpec hs C) C E M) (step : ℕ)
    (ha : ∀ st, IsQueryBoundP (A.answer st ()) prims.Counted 0) (hr : ∀ st m, IsQueryBoundP
        (A.round st m) prims.Counted step)
    (n : ℕ) (st : A.State) : IsQueryBoundP (peerSimAnswer K D A codec n st) prims.Counted step := by
  unfold peerSimAnswer
  refine (isQueryBoundP_bind (n := 0) (m := step) (ha st) fun a _ => ?_).mono (by omega)
  exact two_samples_counted prims _ _ _ step fun _ _ =>
    (isQueryBoundP_bind (m := 0) (hr _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A part bound of the counted calls.
A block simulator makes the counted calls of one round of `W`. -/
theorem checkStepSimsCounted (K : Constants C E) (D
    : C.Coalition) : CheckStepSimsCountedStatement prims K D := by
  intro W knownE knownB step hr n s l
  unfold checkStepSims
  rcases l with (values | products) | (u | u)
  · exact (isQueryBoundP_map_iff _ _ _).2 (coinSimAnswer_counted prims K D (frandAdv W
      (knownE n) s.1) step
      (fun _ => isQueryBoundP_pure _ _ 0) hr values.length values s.1)
  · exact (isQueryBoundP_map_iff _ _ _).2 (peerSimAnswer_counted prims K D (frandAdv W
      (knownE n) s.1)
      (elementCodec prims.hash K) step (fun _ => isQueryBoundP_pure _ _ 0) hr 2 s.1)
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A part bound of the counted calls.
The tail of the digest round makes one round of `W`. -/
theorem checkStepRtailsCounted (K : Constants C E) (D
    : C.Coalition) : CheckStepRtailsCountedStatement prims K D := by
  intro W knownE count step hr n live s
  unfold checkStepRtails
  split_ifs
  · exact (isQueryBoundP_map_iff _ _ _).2 (coinTail_counted prims K D W step hr _ _ _ _ _)
  · exact isQueryBoundP_pure _ _ _

omit [Fintype E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A tail at a position other than the digest round.
It is the first coin or the search of a challenge, then at most one round of `W`. -/
theorem checkStepTails_bound_of_ne {P : (LocalSpec hs C).Domain → Prop} [DecidablePred P]
    (K : Constants C E)
    (D : C.Coalition) (W : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty)
        (knownE : ℕ → Shares C E × (C.Party → C.Party → ℕ → E))
    (knownB : Shares C Bit × (C.Party → C.Party → ℕ → Bit)) (count L tg step x y B : ℕ)
    (hco : ∀ known knownPairs live st, IsQueryBoundP (RealNetworkCheckWrapper.coinTail K D W known
        knownPairs 2 live st) P step)
    (hre : ∀ known knownPairs live st,
      IsQueryBoundP (RealNetworkCheckWrapper.reshareTail K D
          (elementCodec prims.hash K) W known knownPairs 2 live st) P step)
    (hstart : ∀ values, IsQueryBoundP (liftComp (startQuery prims K tg L values (coins count))
        (LocalSpec hs C)) P x)
    (hchallenge : ∀ label values, IsQueryBoundP (liftComp (challengeQuery prims K tg label values)
        (LocalSpec hs C)) P y)
    (hx : x + step ≤ B) (hy : y + step ≤ B) (n : ℕ) (live : Finset C.Party)
        (s : W.State × CheckStepMemory C E)
    (hn : n ≠ 2 * halvings count + 2) :
    IsQueryBoundP (checkStepTails prims K D W knownE knownB count L tg n live s) P B := by
  unfold checkStepTails
  split_ifs
  · refine (isQueryBoundP_bind (hstart _) fun τ _ => ?_).mono hx
    split_ifs
    · exact (isQueryBoundP_map_iff _ _ _).2 (hre _ _ _ _)
    · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _
  · exact ((isQueryBoundP_map_iff _ _ _).2 (hco _ _ _ _)).mono (by omega)
  · refine (isQueryBoundP_bind (hchallenge _ _) fun r _ => ?_).mono hy
    split_ifs
    · exact (isQueryBoundP_map_iff _ _ _).2 (hre _ _ _ _)
    · exact isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The digest budget of a tail of the head.
It is one round of `W`. -/
theorem checkStepHeadTailsDigest (K : Constants C E) (D : C.Coalition) :
    CheckStepHeadTailsDigestStatement prims K D := by
  intro W knownE knownB count L tg step hr n live s
  unfold checkStepHeadTails
  split_ifs with hn
  · exact isQueryBoundP_pure _ _ _
  · exact checkStepTails_bound_of_ne prims K D W knownE knownB count L tg step 0 0 _
      (fun _ _ _ _ => counted_digestBound prims (coinTail_counted prims K D W step hr _ _ _ _ _))
      (fun _ _ _ _ => counted_digestBound prims (reshareTail_counted prims K D W step hr _ _ _ _ _))
      (fun _ => startQuery_no_digest prims K tg L _ _) (fun _ _ => wrapperChallenge_no_digest prims K tg _ _)
      (by omega) (by omega) n live s hn

end Parts

end ThresholdLeanXmssSecurity.RealNetworkHeadCounts

end

end

section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss

noncomputable section

namespace ThresholdLeanXmssSecurity.RealNetworkHeadCounts

open RealNetworkSchedule RealNetworkCheckWrapper RealNetworkRC RealNetworkALP

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] [SampleableType
        E] (prims : Primitives hs C)
attribute [local instance] inhabitedField

/-- The bound of the digest calls of the head, from the counted bound of each part. -/
abbrev head_digestBound_counted (K : Constants C E) (D : C.Coalition) :=
  head_digestBound prims K D (checkStepSimsCounted prims K D) (checkStepHeadTailsDigest prims K D)
      (checkStepRtailsCounted prims K D)

end ThresholdLeanXmssSecurity.RealNetworkHeadCounts

end

end
