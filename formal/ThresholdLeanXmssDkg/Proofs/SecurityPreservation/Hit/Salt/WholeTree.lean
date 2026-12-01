module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.WholeGame
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.HiddenPlaces

/-!
# The program of an operator in a run of a tree has whole salt draws

`PWhole` and `PWholeS` are `SaltWhole` on an operator program and on a program on a state. A
program with no local call of `TailLocal` has whole salt draws. The salt draws
`prssRandomness ctx bitCodec 2 256` are whole draws of the held terms. `treeWhole` is `TreeWhole`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupBudgets (PBound PState PartyP)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.DigestBudgets (signHash)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

/-! ## The calculus of one operator -/

section Calculus

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-- An operator program with whole salt draws. -/
def PWhole {α : Type} (prog : PartyM (RoSpec hs C) C E RealSpec α) : Prop :=
  SaltWhole prims prog.run

/-- A program on a state with whole salt draws from each state. -/
def PWholeS {σ α : Type} (prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) : Prop :=
  ∀ s, PWhole prims (prog.run s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWhole.pure {α : Type} (a : α) :
    PWhole prims (pure a : PartyM (RoSpec hs C) C E RealSpec α) := SaltWhole.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWhole.bind {α β : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} (h : PWhole prims prog)
    (hf : ∀ a, PWhole prims (f a)) : PWhole prims (prog >>= f) := by
  unfold PWhole at h hf ⊢
  simp only [OptionT.run_bind]
  refine SaltWhole.bind prims h fun o => ?_
  cases o with
  | none => exact SaltWhole.pure _
  | some a => exact hf a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWhole.of_salt {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h : PBound SaltDraw prog 0) : PWhole prims prog :=
  SaltWhole.of_noCall prims _ h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWhole.of_tail {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h : PBound (TailLocal prims) prog 0) : PWhole prims prog :=
  PWhole.of_salt prims (PBound.of_tail prims (saltDraw_tail prims) h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.of_salt {σ α : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : PState SaltDraw prog 0) : PWholeS prims prog := fun s => PWhole.of_salt prims (h s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.of_tail {σ α : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : PState (TailLocal prims) prog 0) : PWholeS prims prog :=
  fun s => PWhole.of_tail prims (h s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.pure {σ α : Type} (a : α) :
    PWholeS prims (pure a : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) :=
  fun _ => PWhole.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.bind {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} (h : PWholeS prims prog)
    (hf : ∀ a, PWholeS prims (f a)) : PWholeS prims (prog >>= f) := fun s =>
  PWhole.bind prims (h s) fun a => hf a.1 a.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.lift {σ α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h : PWhole prims prog) :
    PWholeS prims (StateT.lift prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) := fun s => by
  change PWhole prims (prog >>= fun a => Pure.pure (a, s))
  exact PWhole.bind prims h fun _ => PWhole.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.mapM {σ α β : Type} (f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β)
    (hf : ∀ a, PWholeS prims (f a)) : ∀ xs : List α, PWholeS prims (xs.mapM f)
  | [] => by simpa using PWholeS.pure prims (σ := σ) (C := C) (E := E) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    exact (hf a).bind prims fun b => (PWholeS.mapM f hf xs).bind prims fun bs =>
      PWholeS.pure prims (b :: bs)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PWholeS.foldlM {σ α γ : Type} (f : α → γ → StateT σ (PartyM (RoSpec hs C) C E RealSpec) α)
    (hf : ∀ a g, PWholeS prims (f a g)) : ∀ (xs : List γ) (a : α), PWholeS prims (xs.foldlM f a)
  | [], a => by simpa using PWholeS.pure prims (σ := σ) (C := C) (E := E) a
  | g :: xs, a => by
    rw [List.foldlM_cons]
    exact (hf a g).bind prims fun a' => PWholeS.foldlM f hf xs a'

end Calculus

/-! ## The draws of the salts -/

section Draws

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C) {γ : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The draws of the held terms at the stream index 2 are whole draws of salts. -/
theorem saltWhole_termDraws_bind (self : C.Party) (keyOf : C.Term → Seed) (ρ : ℕ) :
    ∀ (l : List C.Term) (k : List (ℕ → Bit) → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) γ),
      (∀ rs, SaltWhole prims (k rs)) →
      SaltWhole prims (partyLift (C := C) (E := E) (G := RealSpec) (l.mapM fun T =>
        if self ∈ C.holders T then prgBits (signHash prims) (.term T) (keyOf T) ρ 2 256
        else pure fun _ => 0) >>= k)
  | [], k, hk => by simpa using hk []
  | T :: l, k, hk => by
    simp only [partyLift, List.mapM_cons, liftComp_bind, liftComp_pure, bind_assoc, pure_bind]
    by_cases hT : self ∈ C.holders T
    · simp only [hT, ↓reduceIte]
      exact SaltWhole.draw T (keyOf T) ρ _ fun bits =>
        saltWhole_termDraws_bind self keyOf ρ l (fun rs => k (bits :: rs)) fun rs => hk _
    · simp only [hT, ↓reduceIte, liftComp_pure, pure_bind]
      exact saltWhole_termDraws_bind self keyOf ρ l (fun rs => k ((fun _ => 0) :: rs))
        fun rs => hk _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The draws of the salts have whole salt draws. -/
theorem randBits_whole (ctx : Context C) :
    PWholeS prims (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2 256 :
      RunM (RoSpec hs C) C E RealSpec _) := by
  unfold prssRandomness freshLabel
  refine (PWholeS.of_tail prims (PState.modifyGet _)).bind prims fun ρ => ?_
  refine (PWholeS.lift prims ?_).bind prims fun r =>
    (PWholeS.lift prims (PWhole.of_salt prims ?_)).bind prims fun Z => PWholeS.pure prims _
  · unfold PWhole localStep
    change SaltWhole prims (partyLift (C := C) (E := E) (G := RealSpec) _ >>=
      fun a => Pure.pure (some a))
    exact saltWhole_termDraws_bind prims ctx.self ctx.prss.term ρ C.terms _
      fun _ => SaltWhole.pure _
  · refine SetupBudgets.PBound.localStep ((noCall_iff _ _).1 (noCall_mapM _ _ _ fun j => ?_))
    split
    · exact noCall_pure _ _
    · refine noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_query _ _ fun h => ?_)
        fun _ => noCall_pure _ _
      obtain ⟨⟨T, hT⟩, -⟩ := h
      cases hT

end Draws

/-! ## The check and the runs -/

section Run

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The real check has whole salt draws. -/
theorem check_whole (ctx : Context C) (tuples : List (Tuple C)) :
    PWholeS prims (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx)
      tuples : RunM (RoSpec hs C) C E RealSpec Unit) := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact PWholeS.pure prims _
  refine (PWholeS.of_tail prims (coinKey_tail prims K ctx)).bind prims fun key => ?_
  refine (PWholeS.of_tail prims (expand_tail prims K key _)).bind prims fun τ => ?_
  refine (PWholeS.lift prims (PWhole.of_tail prims (PBound.of_classes prims
    (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))).bind prims
      fun _ => ?_
  refine (PWholeS.foldlM prims _ (fun v j => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    exact (PWholeS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun _ =>
      (PWholeS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ => PWholeS.pure prims _
  rcases v with ⟨xs, ys, D⟩
  refine (PWholeS.foldlM prims _ (fun v j => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨A, B, D⟩
    exact (PWholeS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun _ =>
      (PWholeS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ => PWholeS.pure prims _
  rcases v with ⟨A, B, D⟩
  refine (PWholeS.of_tail prims (prssRandomness_tail prims ctx _ _ _
    (elementCodec_tail prims K _ _ (by decide)))).bind prims fun w => ?_
  refine (PWholeS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun q => ?_
  refine (randBits_whole prims ctx).bind prims fun salts => ?_
  refine (PWholeS.of_salt prims (compareDigests_salt prims ctx _)).bind prims fun _ => ?_
  exact (PWholeS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ =>
    (PWholeS.lift prims (PWhole.of_tail prims (PBound.of_classes prims
      (DigestBudgets.openSh_bound prims K ctx _ _) (DigestBudgets.openSh_bound prims K ctx _
          _)))).bind
        prims fun _ =>
      PWholeS.lift prims (PWhole.of_tail prims (PBound.of_classes prims
        (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A run of a batch has whole salt draws. -/
theorem runJobs_whole (ctx : Context C) (mode : ReshareMode) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    PWholeS prims (runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs :
      RunM (RoSpec hs C) C E RealSpec _) := by
  unfold runJobs
  refine (PWholeS.foldlM prims _ (fun v layer => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact (PWholeS.of_tail prims (mult_tail prims K ctx mode _ _ _)).bind prims fun _ =>
      PWholeS.pure prims _
  rcases v with ⟨wires, tuples⟩
  refine (PWholeS.of_tail prims (rerand_tail prims K ctx mode _ _)).bind prims fun v' => ?_
  refine (check_whole prims K ctx _).bind prims fun _ => ?_
  exact (PWholeS.lift prims (PWhole.of_tail prims (PBound.of_classes prims
    ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by simp [DigestBudgets.copyCost]))
    ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by simp [DigestBudgets.copyCost]))))).bind
      prims fun _ => PWholeS.pure prims _

end Run

/-! ## The runs of a tree -/

section Tree

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony has whole salt draws. -/
theorem ceremonyRun_whole (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    PWholeS prims (ceremonyRun (signHash prims) K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _) := by
  unfold ceremonyRun batched
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine (PWholeS.lift prims (PWhole.of_tail prims (PBound.of_classes prims
    (DigestBudgets.prssSetup_bound prims (by decide) i)
    (DigestBudgets.prssSetup_bound prims (by decide) i)))).bind prims fun prss => ?_
  refine (PWholeS.mapM prims _ (fun batch => ?_) _).bind prims fun _ => PWholeS.pure prims _
  refine (PWholeS.of_tail prims PState.get).bind prims fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine (PWholeS.lift prims (PWhole.of_tail prims (PBound.mapM_zero _ (fun job => PBound.of_classes
    prims (DigestBudgets.inputShares_bound prims _ (by decide) job)
    (DigestBudgets.inputShares_bound prims _ (by decide) job)) _))).bind prims fun inputs => ?_
  refine (PWholeS.lift prims (runJobs_whole prims K _ _ _ _ _)).bind prims fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact (PWholeS.of_tail prims (PState.set _)).bind prims fun _ => PWholeS.pure prims _

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree have whole salt draws, when each hash call is a ceremony step with no
call of `SaltDraw`. -/
theorem ceremonyOutput_whole (H : Tsig.Hash C (QuietP (E := E) (SaltDraw (hs := hs) (C := C))))
    (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit))))
    (hrun : ∀ jobs, PWholeS prims (run jobs)) (held : HeldTop) (tree : Tree) :
    PWholeS prims (ceremonyOutput (mapHash (quietPVal SaltDraw) H) publicParam run held tree) := by
  have hv : ∀ {α : Type} (x : QuietP (E := E) (SaltDraw (hs := hs) (C := C)) α),
      PWholeS prims (quietPVal SaltDraw x) := fun x => PWholeS.of_salt prims x.2
  have hmap : ∀ {β : Type} (b : β),
      quietPVal SaltDraw (pure b : QuietP (E := E) (SaltDraw (hs := hs) (C := C)) β) = pure b :=
    fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : QuietP (E := E) (SaltDraw (hs := hs) (C := C)) β)
      (g : β → QuietP (E := E) (SaltDraw (hs := hs) (C := C)) γ),
      quietPVal SaltDraw (x >>= g) = quietPVal SaltDraw x >>= fun b => quietPVal SaltDraw (g b) :=
    fun _ _ => rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine (hrun topJobs).bind prims fun out => ?_
    rcases out with _ | outputs
    · exact PWholeS.pure prims _
    dsimp only
    rw [← topOutputOf_map_monad (m := QuietP (E := E) (SaltDraw (hs := hs) (C := C)))
      (quietPVal SaltDraw) hmap hbind, map_eq_bind_pure_comp]
    exact (hv _).bind prims fun _ => PWholeS.pure prims _
  | bottom b =>
    unfold ceremonyOutput
    refine (hrun (bottomJobs b)).bind prims fun out => ?_
    rcases out with _ | outputs
    · exact PWholeS.pure prims _
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := QuietP (E := E) (SaltDraw (hs := hs)
        (C := C)))
      (quietPVal SaltDraw) hmap hbind]
    refine (hv _).bind prims fun root => ?_
    refine (hv (H.lanes _)).bind prims fun base => ?_
    rw [show (mapHash (quietPVal SaltDraw) H).lanes = fun x => quietPVal SaltDraw
        (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := QuietP (E := E) (SaltDraw (hs := hs) (C := C)))
      (quietPVal SaltDraw) hmap hbind]
    refine (hv _).bind prims fun found => ?_
    rcases found with _ | ⟨randomizer, x⟩
    · exact PWholeS.pure prims _
    dsimp only
    refine (hrun _).bind prims fun out => ?_
    rcases out with _ | values
    · exact PWholeS.pure prims _
    dsimp only
    rw [← heldPath_map_monad (m := QuietP (E := E) (SaltDraw (hs := hs) (C := C)))
      (quietPVal SaltDraw) hmap hbind]
    refine (hv _).bind prims fun path => ?_
    rw [← layerRoot_map_monad (m := QuietP (E := E) (SaltDraw (hs := hs) (C := C)))
      (quietPVal SaltDraw) hmap hbind]
    refine (hv _).bind prims fun topRoot => ?_
    split_ifs
    · exact PWholeS.pure prims _
    · exact PWholeS.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree at one operator have whole salt draws. -/
theorem newTree_whole (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PWhole prims (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _) := by
  have hrun := ceremonyOutput_whole prims
    (tailHash prims (saltDraw_tail prims) (GameCount.signLanes prims)
      (GameCount.onlySign_signLanes prims))
    keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys)
    (fun jobs => ceremonyRun_whole prims K circuits settings i keys jobs) held tree (0, 0)
  rw [mapHash_tailHash] at hrun
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine PWhole.bind prims ?_ fun out => ?_
  · unfold StateT.run'
    rw [map_eq_bind_pure_comp]
    exact PWhole.bind prims hrun fun _ => PWhole.pure prims _
  · rcases out with _ | output
    · exact SaltWhole.pure _
    · exact PWhole.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of each operator in a run of a tree has whole salt draws. -/
theorem treeWhole : TreeWhole (C := C) (E := E) prims K circuits settings := by
  intro i operator tree
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact SaltWhole.pure _
    · simp only [treeProgram, hk]
      exact newTree_whole prims K circuits settings _ _ _ _
  | bottom b' =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact SaltWhole.pure _
    · simp only [treeProgram, hk]
      exact SaltWhole.pure _
    · simp only [treeProgram, hk, ht]
      exact SaltWhole.pure _
    · simp only [treeProgram, hk, ht]
      exact newTree_whole prims K circuits settings _ _ _ _

end Tree

end ThresholdLeanXmssSecurity.DkgSecurityProof
