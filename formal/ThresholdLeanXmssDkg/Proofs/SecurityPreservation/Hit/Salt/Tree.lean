module

public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.SetupBudgets

/-!
# The free digest calls and the salt draws of one run of a tree

`TailCall` is a call of `H` on a digest cell or a call of `PRG` at stream index 2. Only
`randBits 256` and `compareDigests` at the end of a check make such calls, at most one for each
held term. So one run of a tree makes at most `treeBatches tree * (C.n * termCount C)` honest
digest calls (`DigestCall`) and as many salt draws (`SaltDraw`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (PBound PState PartyP HonestP)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.DigestBudgets (ClassBound StateBound signHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## The predicates -/

section Predicates

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} (prims : Primitives hs C)

/-- A call of `H` on a digest cell or a call of `PRG` at the stream index 2. -/
def TailCall : (RoSpec hs C).Domain → Prop
  | .inl t => ∃ (salt : List Bit) (history : Seed), t = prims.setupCell (.digest salt history)
  | .inr x => x.2.2.1 = 2

/-- A local call of `TailCall`. A private sample is no such call. -/
def TailLocal : (LocalSpec hs C).Domain → Prop
  | .inl _ => False
  | .inr t => TailCall prims t

/-- A call of a digest cell. -/
def DigestCall : (LocalSpec hs C).Domain → Prop
  | .inr (.inl t) => ∃ (salt : List Bit) (history : Seed), t = prims.setupCell (.digest salt history)
  | _ => False

/-- A call of `PRG` at the stream index 2 and the position 0 under the name of a term. -/
def SaltDraw : (LocalSpec hs C).Domain → Prop
  | .inr (.inr x) => (∃ T : C.Term, x.1.1 = .term T) ∧ x.2.2.1 = 2 ∧ x.2.2.2 = 0
  | _ => False

theorem digestCall_tail (t : (LocalSpec hs C).Domain) (h : DigestCall prims t) :
    TailLocal prims t := by
  rcases t with _ | q | x
  · exact h.elim
  · exact h
  · exact h.elim

theorem saltDraw_tail (t : (LocalSpec hs C).Domain) (h : SaltDraw t) : TailLocal prims t := by
  rcases t with _ | q | x
  · exact h.elim
  · exact h.elim
  · exact h.2.1

theorem tail_classes (t : (LocalSpec hs C).Domain) (h : TailLocal prims t) :
    InClass prims .digest t ∨ InClass prims .stream t := by
  rcases t with _ | q | x
  · exact h.elim
  · obtain ⟨salt, history, rfl⟩ := h
    exact Or.inl ((cellInClass_setupCell prims .digest _).2 rfl)
  · exact Or.inr rfl

/-- Two zero bounds give the zero bound of a predicate inside their union. -/
theorem isQueryBoundP_zero_of_or {ι α : Type} {spec : OracleSpec ι} {P Q R : ι → Prop}
    (hR : ∀ t, R t → P t ∨ Q t) {oa : OracleComp spec α} (hP : IsQueryBoundP oa P 0)
    (hQ : IsQueryBoundP oa Q 0) :
    IsQueryBoundP oa R 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hP hQ ⊢
    have hp : ¬P t := hP.1.resolve_right (by omega)
    have hq : ¬Q t := hQ.1.resolve_right (by omega)
    have hr : ¬R t := fun h => (hR t h).elim hp hq
    refine ⟨Or.inl hr, fun u => ?_⟩
    simpa [hr] using ih u (by simpa [hp] using hP.2 u) (by simpa [hq] using hQ.2 u)

/-- A computation with no call of the classes `digest` and `stream` makes no call of
`TailLocal`. -/
theorem noCall_tail_of_classes {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h₁ : NoCall (InClass prims .digest) oa) (h₂ : NoCall (InClass prims .stream) oa) :
    NoCall (TailLocal prims) oa :=
  (noCall_iff _ _).2 (isQueryBoundP_zero_of_or (tail_classes prims) ((noCall_iff _ _).1 h₁)
    ((noCall_iff _ _).1 h₂))

end Predicates

/-! ## The calculus of one operator -/

section Calculus

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)
  {p : (LocalSpec hs C).Domain → Prop}

theorem PState.zero_bind {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n : ℕ} (h : PState p prog 0)
    (hf : ∀ a, PState p (f a) n) :
    PState p (prog >>= f) n :=
  (SetupBudgets.PState.bind h hf).mono (Nat.zero_add _).le

theorem PState.bind_zero' {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} {n : ℕ} (h : PState p prog n)
    (hf : ∀ a, PState p (f a) 0) :
    PState p (prog >>= f) n :=
  (SetupBudgets.PState.bind h hf).mono (Nat.add_zero _).le

theorem PState.get {σ : Type} : PState p (get : StateT σ (PartyM (RoSpec hs C) C E RealSpec) σ) 0 :=
  fun _ => SetupBudgets.PBound.pure _

theorem PState.set {σ : Type} (s : σ) :
    PState p (set s : StateT σ (PartyM (RoSpec hs C) C E RealSpec) PUnit) 0 :=
  fun _ => SetupBudgets.PBound.pure _

theorem PState.modifyGet {σ α : Type} (f : σ → α × σ) :
    PState p (modifyGet f : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) 0 :=
  fun _ => SetupBudgets.PBound.pure _

theorem PState.mapM {σ α β : Type} (f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β) (n : ℕ)
    (hf : ∀ a, PState p (f a) n) : ∀ xs : List α, PState p (xs.mapM f) (xs.length * n)
  | [] => by simpa using SetupBudgets.PState.pure (p := p) (σ := σ) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      SetupBudgets.PState.bind (hf a) fun b => SetupBudgets.PState.bind (PState.mapM f n hf xs)
        fun bs => SetupBudgets.PState.pure (p := p) (b :: bs)

theorem PBound.mapM_zero {α β : Type} (f : α → PartyM (RoSpec hs C) C E RealSpec β)
    (hf : ∀ a, PBound p (f a) 0) : ∀ xs : List α, PBound p (xs.mapM f) 0
  | [] => by simpa using SetupBudgets.PBound.pure (p := p) (C := C) (E := E) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa using SetupBudgets.PBound.bind (hf a) fun b => SetupBudgets.PBound.bind
      (PBound.mapM_zero f hf xs) fun bs => SetupBudgets.PBound.pure (p := p) (C := C) (E := E)
        (b :: bs)

/-- A zero bound of `TailLocal` is a zero bound of each predicate inside it. -/
theorem PBound.of_tail (hp : ∀ t, p t → TailLocal prims t) {α : Type}
    {prog : PartyM (RoSpec hs C) C E RealSpec α} (h : PBound (TailLocal prims) prog 0) :
    PBound p prog 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with (t | _) | _
    · exact hp t ht
    · exact ht.elim
    · exact ht.elim) h

theorem PState.of_tail (hp : ∀ t, p t → TailLocal prims t) {σ α : Type}
    {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α} (h : PState (TailLocal prims) prog 0) :
    PState p prog 0 :=
  fun s => PBound.of_tail prims hp (h s)

/-- The zero bounds of the classes `digest` and `stream` give the zero bound of `TailLocal`. -/
theorem PBound.of_classes {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h₁ : ClassBound prims .digest prog 0) (h₂ : ClassBound prims .stream prog 0) :
    PBound (TailLocal prims) prog 0 :=
  isQueryBoundP_zero_of_or (P := DigestBudgets.PartyIn prims .digest)
    (Q := DigestBudgets.PartyIn prims .stream)
    (fun t ht => by
      rcases t with (t | _) | _
      · exact tail_classes prims t ht
      · exact ht.elim
      · exact ht.elim) h₁ h₂

theorem PState.of_classes {σ α : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h₁ : StateBound prims .digest prog 0) (h₂ : StateBound prims .stream prog 0) :
    PState (TailLocal prims) prog 0 :=
  fun s => PBound.of_classes prims (h₁ s) (h₂ s)

theorem PBound.localStep_tail {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : NoCall (TailLocal prims) oa) :
    PBound (TailLocal prims) (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) 0 :=
  SetupBudgets.PBound.localStep ((noCall_iff _ _).1 h)

end Calculus

/-! ## The blocks with no call of `TailCall` -/

section Blocks

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

theorem noCall_prgBits (name : KeyName C) (key : Seed) (ρ idx count : ℕ) (hidx : idx ≠ 2) :
    NoCall (TailLocal prims) (prgBits (signHash prims) name key ρ idx count) := by
  unfold prgBits
  exact noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_query _ _ fun h => hidx h) fun _ =>
    noCall_pure _ _

/-- A setup hash of `real` off the digest cells makes no call of `TailLocal`. -/
theorem noCall_setup_tail (q : SetupQuery C) (oa : OracleComp (unifSpec + hs) Seed)
    (h : setupCall prims.real q = some oa) (hq : ∀ salt history, q ≠ .digest salt history) :
    NoCall (TailLocal prims) (liftStreams (C := C) oa) :=
  (noCall_iff _ _).2 (ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets.setup_queryBound prims (TailLocal prims) q oa h 0
    fun ⟨salt, history, e⟩ => absurd (prims.setupCell_injective e) (hq salt history))

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

omit [Field E] [Algebra Bit E] in
theorem prssRandomness_tail {R : Type} [Zero R] (codec : Codec (RoSpec hs C) C E R) (idx count : ℕ)
    (hdraw : ∀ name key ρ, NoCall (TailLocal prims) (codec.draw name key ρ idx count)) :
    PState (TailLocal prims) (prssRandomness ctx codec idx count :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold prssRandomness freshLabel
  refine PState.zero_bind (PState.modifyGet _) fun ρ => ?_
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.localStep_tail prims
    (noCall_mapM _ _ _ fun T => ?_))) fun _ => ?_
  · split_ifs
    · exact hdraw _ _ _
    · exact noCall_pure _ _
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.localStep_tail prims
    (noCall_mapM _ _ _ fun j => ?_))) fun _ => SetupBudgets.PState.pure _
  split
  · exact noCall_pure _ _
  · exact hdraw _ _ _

theorem elementCodec_tail (idx count : ℕ) (hidx : idx ≠ 2) (name : KeyName C) (key : Seed)
    (ρ : ℕ) :
    NoCall (TailLocal prims) ((elementCodec (signHash prims) K).draw name key ρ idx count) :=
  noCall_bind _ (noCall_prgBits prims _ _ _ _ _ hidx) fun _ => noCall_pure _ _

omit [Field E] [Algebra Bit E] in
theorem bitCodec_tail (idx count : ℕ) (hidx : idx ≠ 2) (name : KeyName C) (key : Seed) (ρ : ℕ) :
    NoCall (TailLocal prims) ((bitCodec (C := C) (E := E) (signHash prims)).draw name key ρ idx
      count) :=
  noCall_prgBits prims _ _ _ _ _ hidx

theorem coin_tail (count : ℕ) :
    PState (TailLocal prims) ((realCheckBuildingBlocks (signHash prims) K ctx).coin count :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks coinWith
  exact PState.zero_bind (prssRandomness_tail prims ctx _ _ _
    (elementCodec_tail prims K _ _ (by decide))) fun _ =>
    PState.zero_bind (SetupBudgets.PState.lift (PBound.of_classes prims
      (DigestBudgets.openSh_bound prims K ctx _ _) (DigestBudgets.openSh_bound prims K ctx _ _)))
      fun _ => SetupBudgets.PState.pure _

theorem extendMult_tail (products : List (Product C E)) :
    PState (TailLocal prims) ((realCheckBuildingBlocks (signHash prims) K ctx).extendMult products :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks
  exact PState.zero_bind (prssRandomness_tail prims ctx _ _ _
    (elementCodec_tail prims K _ _ (by decide))) fun _ =>
    PState.of_classes prims (DigestBudgets.reshare_bound prims K ctx _ _ _ _)
      (DigestBudgets.reshare_bound prims K ctx _ _ _ _)

theorem coinKey_tail : PState (TailLocal prims) (coinKey (signHash prims) K
    (realCheckBuildingBlocks (signHash prims) K ctx) : RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold coinKey
  exact PState.zero_bind PState.get fun _ => PState.zero_bind (coin_tail prims K ctx 2) fun _ =>
    SetupBudgets.PState.lift (PBound.localStep_tail prims
      (noCall_setup_tail prims (.coinKey _ _ _) _ rfl fun _ _ h => by cases h))

theorem noCall_findChallenge_tail (key : Seed) :
    ∀ tries index, NoCall (TailLocal prims) (findChallenge (signHash prims) K key tries index) := by
  intro tries
  induction tries with
  | zero => intro index; exact noCall_pure _ _
  | succ tries ih =>
    intro index
    unfold findChallenge
    refine noCall_bind _ (noCall_setup_tail prims (.expand key index) _ rfl
      fun _ _ h => by cases h) fun r => ?_
    dsimp only
    generalize Classical.propDecidable (elementOfHash K r ≠ 0 ∧ elementOfHash K r ≠ 1) = d
    rcases d with ⟨_ | _, _⟩
    · exact ih _
    · exact noCall_pure _ _

theorem challenge_tail : PState (TailLocal prims) (challenge (signHash prims) K
    (realCheckBuildingBlocks (signHash prims) K ctx) : RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold challenge
  refine PState.zero_bind (coinKey_tail prims K ctx) fun key => ?_
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.localStep_tail prims
    (noCall_findChallenge_tail prims K key _ _))) fun r => ?_
  split
  · exact SetupBudgets.PState.pure _
  · exact SetupBudgets.PState.lift (PBound.of_classes prims DigestBudgets.ClassBound.failure
      DigestBudgets.ClassBound.failure)

theorem expand_tail (key : Seed) (count : ℕ) :
    PState (TailLocal prims) (expand (signHash prims) K key count :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold expand
  exact SetupBudgets.PState.lift (PBound.localStep_tail prims (noCall_mapM _ _ _ fun _ =>
    noCall_map _ _ (noCall_setup_tail prims (.expand _ _) _ rfl fun _ _ h => by cases h)))

theorem mult_tail (mode : ReshareMode) (x y : Shares C Bit) (count : ℕ) :
    PState (TailLocal prims) ((realRunBuildingBlocks (signHash prims) K ctx mode).mult x y count :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks reshareWith
  refine PState.zero_bind (prssRandomness_tail prims ctx _ _ _ (bitCodec_tail prims _ _ (by decide)))
    fun r => ?_
  cases mode
  · exact PState.of_classes prims (DigestBudgets.reshare_bound prims K ctx _ _ _ _)
      (DigestBudgets.reshare_bound prims K ctx _ _ _ _)
  · exact PState.of_classes prims (DigestBudgets.reshareCollector_bound prims K ctx _ _ _)
      (DigestBudgets.reshareCollector_bound prims K ctx _ _ _)

theorem rerand_tail (mode : ReshareMode) (v : Shares C Bit) (count : ℕ) :
    PState (TailLocal prims) ((realRunBuildingBlocks (signHash prims) K ctx mode).rerand v count :
      RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks
  exact PState.zero_bind (prssRandomness_tail prims ctx _ _ _ (bitCodec_tail prims _ _ (by decide)))
    fun _ => PState.of_classes prims (DigestBudgets.reshare_bound prims K ctx _ _ _ _)
      (DigestBudgets.reshare_bound prims K ctx _ _ _ _)

end Blocks

/-! ## The bound of one check and of one run -/

section Run

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E)
  {p : (LocalSpec hs C).Domain → Prop} (hp : ∀ t, p t → TailLocal prims t) (a b : ℕ)
  (hsalt : ∀ ctx : Context C, PState p (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2
    256 : RunM (RoSpec hs C) C E RealSpec _) a)
  (hcmp : ∀ (ctx : Context C) (salts : Shares C Bit), PState p (compareDigests (signHash prims) ctx
    salts : RunM (RoSpec hs C) C E RealSpec Unit) b)

include hp hsalt hcmp

/-- The real check makes the calls of `randBits 256` and of one comparison. -/
theorem check_tail (ctx : Context C) (tuples : List (Tuple C)) :
    PState p (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx) tuples :
      RunM (RoSpec hs C) C E RealSpec Unit) (a + b) := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact (SetupBudgets.PState.pure _).mono (Nat.zero_le _)
  refine PState.zero_bind (PState.of_tail prims hp (coinKey_tail prims K ctx)) fun key => ?_
  refine PState.zero_bind (PState.of_tail prims hp (expand_tail prims K key _)) fun τ => ?_
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.of_tail prims hp
    (PBound.of_classes prims (DigestBudgets.ClassBound.require _)
      (DigestBudgets.ClassBound.require _)))) fun _ => ?_
  refine PState.zero_bind (SetupBudgets.PState.foldlM _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    exact SetupBudgets.PState.bind_zero (PState.of_tail prims hp (extendMult_tail prims K ctx _))
      fun _ => SetupBudgets.PState.bind_zero (PState.of_tail prims hp (challenge_tail prims K ctx))
        fun _ => SetupBudgets.PState.pure _
  rcases v with ⟨xs, ys, D⟩
  refine PState.zero_bind (SetupBudgets.PState.foldlM _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨A, B, D⟩
    exact SetupBudgets.PState.bind_zero (PState.of_tail prims hp (extendMult_tail prims K ctx _))
      fun _ => SetupBudgets.PState.bind_zero (PState.of_tail prims hp (challenge_tail prims K ctx))
        fun _ => SetupBudgets.PState.pure _
  rcases v with ⟨A, B, D⟩
  refine PState.zero_bind (PState.of_tail prims hp (prssRandomness_tail prims ctx _ _ _
    (elementCodec_tail prims K _ _ (by decide)))) fun w => ?_
  refine PState.zero_bind (PState.of_tail prims hp (extendMult_tail prims K ctx _)) fun q => ?_
  refine SetupBudgets.PState.bind (hsalt ctx) fun salts => ?_
  refine PState.bind_zero' (hcmp ctx _) fun _ => ?_
  exact SetupBudgets.PState.bind_zero (PState.of_tail prims hp (challenge_tail prims K ctx))
    fun _ => SetupBudgets.PState.bind_zero (SetupBudgets.PState.lift (PBound.of_tail prims hp
      (PBound.of_classes prims (DigestBudgets.openSh_bound prims K ctx _ _)
        (DigestBudgets.openSh_bound prims K ctx _ _)))) fun _ =>
      SetupBudgets.PState.lift (PBound.of_tail prims hp (PBound.of_classes prims
        (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))

/-- A run of a batch makes the calls of one check. -/
theorem runJobs_tail (ctx : Context C) (mode : ReshareMode) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    PState p (runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs :
      RunM (RoSpec hs C) C E RealSpec _) (a + b) := by
  unfold runJobs
  refine PState.zero_bind (SetupBudgets.PState.foldlM _ (fun v layer => ?_) _ _) fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact SetupBudgets.PState.bind_zero (PState.of_tail prims hp (mult_tail prims K ctx mode _ _ _))
      fun _ => SetupBudgets.PState.pure _
  rcases v with ⟨wires, tuples⟩
  refine PState.zero_bind (PState.of_tail prims hp (rerand_tail prims K ctx mode _ _)) fun v' => ?_
  refine PState.bind_zero' (check_tail prims K hp a b hsalt hcmp ctx _) fun _ => ?_
  exact SetupBudgets.PState.bind_zero (SetupBudgets.PState.lift (PBound.of_tail prims hp
    (PBound.of_classes prims ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by
      simp [DigestBudgets.copyCost])) ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by
      simp [DigestBudgets.copyCost]))))) fun _ => SetupBudgets.PState.pure _

end Run

/-! ## The runs of a tree -/

section Quiet

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (p : (LocalSpec hs C).Domain → Prop)

/-- A computation of a ceremony with no call of `p`. -/
def QuietP (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α // PState p x 0}

/-- The computation of an element of `QuietP`. -/
def quietPVal {α : Type} (x : QuietP (E := E) p α) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α :=
  x.1

instance : Monad (QuietP (E := E) p) where
  pure a := ⟨pure a, SetupBudgets.PState.pure a⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, SetupBudgets.PState.bind_zero x.2 fun a => (f a).2⟩

instance : LawfulMonad (QuietP (E := E) p) := LawfulMonad.mk'
  (id_map := fun x => Subtype.ext (by
    change (x.1 >>= fun b => pure (id b)) = x.1
    simp))
  (pure_bind := fun x f => Subtype.ext (by
    change (pure x >>= fun b => (f b).1) = (f x).1
    simp))
  (bind_assoc := fun x f g => Subtype.ext (by
    change ((x.1 >>= fun b => (f b).1) >>= fun c => (g c).1) =
      x.1 >>= fun b => ((f b).1 >>= fun c => (g c).1)
    simp))

end Quiet

section Tree

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits)
  (settings : Settings) {p : (LocalSpec hs C).Domain → Prop} (hp : ∀ t, p t → TailLocal prims t)
  (a b : ℕ)
  (hsalt : ∀ ctx : Context C, PState p (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2
    256 : RunM (RoSpec hs C) C E RealSpec _) a)
  (hcmp : ∀ (ctx : Context C) (salts : Shares C Bit), PState p (compareDigests (signHash prims) ctx
    salts : RunM (RoSpec hs C) C E RealSpec Unit) b)

include hp hsalt hcmp

/-- One ceremony makes the calls of its batches. -/
theorem ceremonyRun_tail (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    PState p (ceremonyRun (signHash prims) K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _)
      ((chunks settings.batchSize jobs).length * (a + b)) := by
  unfold ceremonyRun batched
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.of_tail prims hp (PBound.of_classes prims
    (DigestBudgets.prssSetup_bound prims (by decide) i)
    (DigestBudgets.prssSetup_bound prims (by decide) i)))) fun prss => ?_
  refine PState.bind_zero' (PState.mapM _ _ (fun batch => ?_) _) fun _ => SetupBudgets.PState.pure _
  refine PState.zero_bind PState.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine PState.zero_bind (SetupBudgets.PState.lift (PBound.mapM_zero _ (fun job => PBound.of_tail
    prims hp (PBound.of_classes prims (DigestBudgets.inputShares_bound prims _ (by decide) job)
      (DigestBudgets.inputShares_bound prims _ (by decide) job))) _)) fun inputs => ?_
  refine PState.bind_zero' (SetupBudgets.PState.lift (runJobs_tail prims K hp a b hsalt hcmp _ _ _ _ _))
    fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact SetupBudgets.PState.bind_zero (PState.set _) fun _ => SetupBudgets.PState.pure _

omit [Field E] [Algebra Bit E] hp hsalt hcmp in
/-- The ceremonies of a tree make the calls of the batches of the tree, when each hash call is a
ceremony step with no call of `p`. -/
theorem ceremonyOutput_tail (H : Tsig.Hash C (QuietP (E := E) p)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit)))) (P : ℕ)
    (hrun : ∀ jobs, PState p (run jobs) ((chunks settings.batchSize jobs).length * P))
    (held : HeldTop) (tree : Tree) :
    PState p (ceremonyOutput (mapHash (quietPVal p) H) publicParam run held tree)
      (treeBatches settings tree * P) := by
  have hv : ∀ {α : Type} (x : QuietP (E := E) p α), PState p (quietPVal p x) 0 := fun x => x.2
  have hmap : ∀ {β : Type} (b : β), quietPVal p (pure b : QuietP (E := E) p β) = pure b :=
    fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : QuietP (E := E) p β) (g : β → QuietP (E := E) p γ),
      quietPVal p (x >>= g) = quietPVal p x >>= fun b => quietPVal p (g b) :=
    fun _ _ => rfl
  cases tree with
  | top =>
    rw [treeBatches.eq_1]
    unfold ceremonyOutput
    refine PState.bind_zero' (hrun topJobs) fun out => ?_
    rcases out with _ | outputs
    · exact SetupBudgets.PState.pure _
    dsimp only
    rw [← topOutputOf_map_monad (m := QuietP (E := E) p) (quietPVal p) hmap hbind,
      map_eq_bind_pure_comp]
    refine SetupBudgets.PState.bind_zero ?_ ?_
    · exact hv _
    · intro _
      exact SetupBudgets.PState.pure _
  | bottom b =>
    rw [treeBatches.eq_2, Nat.add_mul]
    unfold ceremonyOutput
    refine SetupBudgets.PState.bind (hrun (bottomJobs b)) fun out => ?_
    rcases out with _ | outputs
    · exact (SetupBudgets.PState.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := QuietP (E := E) p) (quietPVal p) hmap hbind]
    refine PState.zero_bind ?_ ?_
    · exact hv _
    intro root
    refine PState.zero_bind ?_ ?_
    · exact hv (H.lanes _)
    intro base
    rw [show (mapHash (quietPVal p) H).lanes = fun x => quietPVal p (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := QuietP (E := E) p) (quietPVal p) hmap hbind]
    refine PState.zero_bind ?_ ?_
    · exact hv _
    intro found
    rcases found with _ | ⟨randomizer, x⟩
    · exact (SetupBudgets.PState.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← DigestBudgets.chunks_signJobs settings b x]
    refine PState.bind_zero' (hrun _) fun out => ?_
    rcases out with _ | values
    · exact SetupBudgets.PState.pure _
    dsimp only
    rw [← heldPath_map_monad (m := QuietP (E := E) p) (quietPVal p) hmap hbind]
    refine SetupBudgets.PState.bind_zero ?_ ?_
    · exact hv _
    intro path
    rw [← layerRoot_map_monad (m := QuietP (E := E) p) (quietPVal p) hmap hbind]
    refine SetupBudgets.PState.bind_zero ?_ ?_
    · exact hv _
    intro topRoot
    split_ifs
    · exact SetupBudgets.PState.pure _
    · exact SetupBudgets.PState.pure _

omit [Field E] [Algebra Bit E] hsalt hcmp in
/-- The lanes, PRF and mask calls of a ceremony with a lanes hash `L` with only signing calls make
no call of `p`. -/
theorem laneCeremonyHash_tail
    (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) :
    (∀ x, PState p ((DigestBudgets.laneCeremonyHash (E := E) prims L).lanes x) 0) ∧
    (∀ seed x, PState p ((DigestBudgets.laneCeremonyHash (E := E) prims L).prf seed x) 0) ∧
    (∀ key x message J, PState p
      ((DigestBudgets.laneCeremonyHash (E := E) prims L).mask key x message J) 0) := by
  have hds : HashClass.digest ≠ .signing := fun h => HashClass.noConfusion h
  have hss : HashClass.stream ≠ .signing := fun h => HashClass.noConfusion h
  have hd := DigestBudgets.ceremonyHash_quiet (E := E) (c := .digest) prims L hds fun x =>
    DigestBudgets.noCall_of_onlySign prims hds (hL x)
  have hst := DigestBudgets.ceremonyHash_quiet (E := E) (c := .stream) prims L hss fun x =>
    DigestBudgets.noCall_of_onlySign prims hss (hL x)
  exact ⟨fun x => PState.of_tail prims hp (PState.of_classes prims (hd.1 x) (hst.1 x)),
    fun seed x => PState.of_tail prims hp (PState.of_classes prims (hd.2.1 seed x)
      (hst.2.1 seed x)),
    fun key x message J => PState.of_tail prims hp (PState.of_classes prims
      (hd.2.2 key x message J) (hst.2.2 key x message J))⟩

omit [Field E] [Algebra Bit E] hsalt hcmp in
/-- The ceremony hash with a lanes hash `L` with only signing calls, as computations with no call
of `p`. -/
def tailHash (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) : Tsig.Hash C (QuietP (E := E) p) where
  lanes x := ⟨_, (laneCeremonyHash_tail prims hp L hL).1 x⟩
  prf seed x := ⟨_, (laneCeremonyHash_tail prims hp L hL).2.1 seed x⟩
  mask key x message J := ⟨_, (laneCeremonyHash_tail prims hp L hL).2.2 key x message J⟩

omit [Field E] [Algebra Bit E] hsalt hcmp in
theorem mapHash_tailHash
    (L : Array UInt64 → OracleComp (LocalSpec hs C) EthLib.Cryptography.Hash.Keccak.Lanes4)
    (hL : ∀ x, GameCount.OnlySign prims (L x)) :
    mapHash (quietPVal p) (tailHash (E := E) prims hp L hL) =
      DigestBudgets.laneCeremonyHash (E := E) prims L :=
  rfl

/-- The ceremonies of a tree at one operator make the calls of the batches of the tree. -/
theorem newTree_tail (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PBound p (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _) (treeBatches settings tree * (a + b)) := by
  have hrun := ceremonyOutput_tail settings
    (tailHash prims hp (GameCount.signLanes prims) (GameCount.onlySign_signLanes prims))
    keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys) _
    (fun jobs => ceremonyRun_tail prims K circuits settings hp a b hsalt hcmp i keys jobs) held tree
    (0, 0)
  rw [mapHash_tailHash] at hrun
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine (SetupBudgets.PBound.bind (m := 0) ?_ fun out => ?_).mono (Nat.add_zero _).le
  · unfold StateT.run'
    unfold PBound at hrun ⊢
    simp only [OptionT.run_map]
    exact (isQueryBoundP_map_iff _ _ _).2 hrun
  · rcases out with _ | output
    · exact isQueryBoundP_pure _ _ _
    · exact SetupBudgets.PBound.pure _

/-- The program of an operator in a run of a tree makes the calls of the batches of the tree. -/
theorem treeProgram_tail (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    PBound p (treeProgram prims.hash K circuits settings i operator tree)
      (treeBatches settings tree * (a + b)) := by
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact newTree_tail prims K circuits settings hp a b hsalt hcmp _ _ _ _
  | bottom b' =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [treeProgram, hk, ht]
      exact newTree_tail prims K circuits settings hp a b hsalt hcmp _ _ _ _

/-- One run of a tree on the network makes at most `C.n` times the bound of the batches of the tree
of honest calls of `p`. -/
theorem treeTail (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (HonestP p) (C.n * (treeBatches settings tree * (a + b))) := by
  refine (SetupBudgets.executePhase_boundP p D net _ _ _ (fun _ => treeBatches settings tree *
    (a + b)) fun j _ => treeProgram_tail prims K circuits settings hp a b hsalt hcmp j _ tree).mono
      (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Tree

/-! ## The two cases -/

section Cases

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- `compareDigests` asks one digest cell for each held term. -/
theorem compareDigests_digest (ctx : Context C) (salts : Shares C Bit) :
    PState (DigestCall prims) (compareDigests (signHash prims) ctx salts :
      RunM (RoSpec hs C) C E RealSpec Unit) C.terms.length := by
  unfold compareDigests
  refine PState.zero_bind PState.get fun st => ?_
  refine (SetupBudgets.PState.bind (m := 0) (SetupBudgets.PState.lift (SetupBudgets.PBound.localStep
    (queryBound_mapM (DigestCall prims) _ 1 C.terms fun T _ => ?_))) fun _ => ?_).mono (by simp)
  · split_ifs
    · refine (isQueryBoundP_bind (n := 0) (m := 1)
        (ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets.setup_queryBound prims _ (.history _) _ rfl 0 fun ⟨_, _, h⟩ => ?_)
        fun _ _ => ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets.setup_queryBound prims _ (.digest _ _) _ rfl 1
          fun _ => Nat.one_pos).mono (Nat.zero_add 1).le
      exact absurd (prims.setupCell_injective h) (by simp)
    · exact isQueryBoundP_pure _ _ _
  · exact SetupBudgets.PState.bind_zero (SetupBudgets.PState.lift (PBound.of_tail prims
      (digestCall_tail prims) (PBound.of_classes prims (DigestBudgets.ClassBound.exchange _)
        (DigestBudgets.ClassBound.exchange _)))) fun _ =>
      SetupBudgets.PState.lift (PBound.of_tail prims (digestCall_tail prims) (PBound.of_classes prims
        (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))

/-- `compareDigests` makes no call of `PRG`. -/
theorem compareDigests_salt (ctx : Context C) (salts : Shares C Bit) :
    PState SaltDraw (compareDigests (signHash prims) ctx salts :
      RunM (RoSpec hs C) C E RealSpec Unit) 0 := by
  have h := SetupBudgets.PState.of_class prims (c := .stream)
    (fun (t : (LocalSpec hs C).Domain) (ht : SaltDraw t) => by
      rcases t with _ | _ | _
      · exact ht.elim
      · exact ht.elim
      · rfl) (DigestBudgets.compareDigests_bound (E := E) (c := .stream) prims ctx salts)
  simpa [DigestBudgets.digestCost] using h

/-- The draws of the salts call no digest cell. -/
theorem salts_digest (ctx : Context C) :
    PState (DigestCall prims) (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2 256 :
      RunM (RoSpec hs C) C E RealSpec _) 0 :=
  SetupBudgets.PState.of_class prims (c := .digest) (fun t ht => by
    rcases t with _ | q | _
    · exact ht.elim
    · obtain ⟨_, _, rfl⟩ := ht
      exact (cellInClass_setupCell prims .digest _).2 rfl
    · exact ht.elim) (DigestBudgets.prssRandomness_bound prims ctx _
      (DigestBudgets.noCall_bitCodec prims (by decide)) 2 256)

/-- A list of calls with at most one call of `SaltDraw` at each position 0 makes at most the count
of the positions 0 of such calls. -/
theorem mapM_salt (f : ℕ → OracleComp (LocalSpec hs C) Bit)
    (hf : ∀ x, IsQueryBoundP (f x) (SaltDraw (hs := hs) (C := C)) (if x = 0 then 1 else 0)) :
    ∀ xs : List ℕ, IsQueryBoundP (xs.mapM f) (SaltDraw (hs := hs) (C := C)) (xs.count 0)
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.mapM_cons, List.count_cons]
    refine (isQueryBoundP_bind (hf a) fun _ _ => (isQueryBoundP_bind (m := 0) (mapM_salt f hf xs)
      fun _ _ => isQueryBoundP_pure _ _ _)).mono ?_
    by_cases ha : a = 0 <;> simp [ha, Nat.add_comm]

/-- The bits of one salt have one cell at the position 0. -/
theorem prgBits_salt (T : C.Term) (key : Seed) (ρ : ℕ) :
    IsQueryBoundP (prgBits (signHash prims) (.term T) key ρ 2 256) (SaltDraw (hs := hs) (C := C)) 1 := by
  unfold prgBits
  refine (isQueryBoundP_bind (m := 0) ((mapM_salt _ (fun x => ?_) (List.range 256)).mono
    (le_of_eq ?_)) fun _ _ => isQueryBoundP_pure _ _ _).mono (Nat.add_zero _).le
  · refine (isQueryBoundP_query_iff (SaltDraw (hs := hs) (C := C)) _ _).2 fun h => ?_
    rw [ite_eq_left_iff.mpr fun hn => absurd h.2.2 hn]
    exact Nat.one_pos
  · exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 (by norm_num))

/-- The draws of the salts have one cell at the position 0 for each held term. -/
theorem salts_salt (ctx : Context C) :
    PState SaltDraw (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2 256 :
      RunM (RoSpec hs C) C E RealSpec _) C.terms.length := by
  unfold prssRandomness freshLabel
  refine PState.zero_bind (PState.modifyGet _) fun ρ => ?_
  refine (SetupBudgets.PState.bind (m := 0) (SetupBudgets.PState.lift (SetupBudgets.PBound.localStep
    (queryBound_mapM (SaltDraw (hs := hs) (C := C)) _ 1 C.terms fun T _ => ?_))) fun _ => ?_).mono (by simp)
  · split_ifs
    · exact prgBits_salt prims T _ _
    · exact isQueryBoundP_pure _ _ _
  refine PState.zero_bind (SetupBudgets.PState.lift (SetupBudgets.PBound.localStep
    ((noCall_iff _ _).1 (noCall_mapM _ _ _ fun j => ?_)))) fun _ => SetupBudgets.PState.pure _
  split
  · exact noCall_pure _ _
  · refine noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_query _ _ fun h => ?_) fun _ =>
      noCall_pure _ _
    obtain ⟨⟨T, hT⟩, -⟩ := h
    cases hT

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- One run of a tree on the network makes at most `treeBatches tree * (C.n * termCount C)` free
calls of a digest cell. -/
theorem treeDigest (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (HonestP (DigestCall prims)) (treeBatches settings tree * (C.n * termCount C)) := by
  refine (treeTail prims K circuits settings (digestCall_tail prims) 0 C.terms.length
    (salts_digest prims) (compareDigests_digest prims) D net tree s).mono (le_of_eq ?_)
  rw [check_terms_length, termCount, Committee.n]
  ring

/-- One run of a tree on the network makes at most `treeBatches tree * (C.n * termCount C)` calls of
`PRG` at the stream index 2 and the position 0 under the name of a term. -/
theorem treeSalt (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) :
    IsQueryBoundP (executePhase worldRoles D net (treeFuel circuits settings)
      s.adversary fun i => treeProgram prims.hash K circuits settings i (s.operators i) tree)
      (HonestP SaltDraw) (treeBatches settings tree * (C.n * termCount C)) := by
  refine (treeTail prims K circuits settings (saltDraw_tail prims) C.terms.length 0
    (salts_salt prims) (compareDigests_salt prims) D net tree s).mono (le_of_eq ?_)
  rw [check_terms_length, termCount, Committee.n]
  ring

end Cases

end ThresholdLeanXmssSecurity.DkgSecurityProof
