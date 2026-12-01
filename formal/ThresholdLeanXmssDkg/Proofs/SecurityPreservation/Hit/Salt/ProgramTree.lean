module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.ProgramParty

/-!
# The program of an operator in a run of a tree has check blocks

`PProv` and `PProvS` are `ProvWhole` on an operator program and on a program on a state. A program
with no local call of `TailLocal` has check blocks, so the blocks of `Tree.lean` with a zero bound give
each piece but one. The salt draws of a check and its digest calls form one check block
(`saltsDigests_prov`). The walk from `check` to `treeProgram` follows `check_whole` of `WholeTree.lean`.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- An operator program with check blocks. -/
def PProv {α : Type} (prog : PartyM (RoSpec hs C) C E RealSpec α) : Prop := ProvWhole prims prog.run

/-- A program on a state with check blocks from each state. -/
def PProvS {σ α : Type} (prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) : Prop :=
  ∀ s, PProv prims (prog.run s)

theorem PProv.pure {α : Type} (a : α) : PProv prims (pure a : PartyM (RoSpec hs C) C E RealSpec α) :=
  ProvWhole.pure _

theorem PProv.bind {α β : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} (h : PProv prims prog)
    (hf : ∀ a, PProv prims (f a)) : PProv prims (prog >>= f) := by
  unfold PProv at h hf ⊢
  simp only [OptionT.run_bind]
  refine ProvWhole.bind h fun o => ?_
  cases o with
  | none => exact ProvWhole.pure _
  | some a => exact hf a

theorem localTouch_tail (t : (LocalSpec hs C).Domain) (h : LocalTouch prims t) :
    TailLocal prims t := by
  rcases t with _ | q | x
  · exact h.elim
  · exact h
  · exact h.2

theorem PProv.of_local {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h : PBound (LocalTouch prims) prog 0) : PProv prims prog :=
  ProvWhole.of_noCall prims _ h

theorem PProv.of_tail {α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α}
    (h : PBound (TailLocal prims) prog 0) : PProv prims prog :=
  PProv.of_local prims (PBound.of_tail prims (localTouch_tail prims) h)

theorem PProvS.of_tail {σ α : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : PState (TailLocal prims) prog 0) : PProvS prims prog := fun s => PProv.of_tail prims (h s)

theorem PProvS.pure {σ α : Type} (a : α) :
    PProvS prims (pure a : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) :=
  fun _ => PProv.pure prims _

theorem PProvS.bind {σ α β : Type} {prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} (h : PProvS prims prog)
    (hf : ∀ a, PProvS prims (f a)) : PProvS prims (prog >>= f) := fun s =>
  PProv.bind prims (h s) fun a => hf a.1 a.2

theorem PProvS.lift {σ α : Type} {prog : PartyM (RoSpec hs C) C E RealSpec α} (h : PProv prims prog) :
    PProvS prims (StateT.lift prog : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) := fun s => by
  change PProv prims (prog >>= fun a => Pure.pure (a, s))
  exact PProv.bind prims h fun _ => PProv.pure prims _

theorem PProvS.mapM {σ α β : Type} (f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β)
    (hf : ∀ a, PProvS prims (f a)) : ∀ xs : List α, PProvS prims (xs.mapM f)
  | [] => by simpa using PProvS.pure prims (σ := σ) (C := C) (E := E) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    exact (hf a).bind prims fun b => (PProvS.mapM f hf xs).bind prims fun bs =>
      PProvS.pure prims (b :: bs)

theorem PProvS.foldlM {σ α γ : Type} (f : α → γ → StateT σ (PartyM (RoSpec hs C) C E RealSpec) α)
    (hf : ∀ a g, PProvS prims (f a g)) : ∀ (xs : List γ) (a : α), PProvS prims (xs.foldlM f a)
  | [], a => by simpa using PProvS.pure prims (σ := σ) (C := C) (E := E) a
  | g :: xs, a => by
    rw [List.foldlM_cons]
    exact (hf a g).bind prims fun a' => PProvS.foldlM f hf xs a'

end Calculus

/-! ## The check block -/

section Block

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-- The salt draws of a check and its digest calls, with a rest that does not read the salts, form one
check block. -/
theorem saltsDigests_prov {β : Type} (ctx : Context C) (rest : RunM (RoSpec hs C) C E RealSpec β)
    (hrest : PProvS prims rest) :
    PProvS prims (prssRandomness ctx (bitCodec (E := E) (signHash prims)) 2 256 >>= fun salts =>
      compareDigests (signHash prims) ctx salts.1 >>= fun _ => rest) := by
  intro s
  have hstream : (signHash prims).stream = prims.hash.stream := rfl
  have hterms : ∀ ρ, localStep (C := C) (E := E) (G := RealSpec) (C.terms.mapM fun T =>
      if ctx.self ∈ C.holders T then (bitCodec (E := E) (signHash prims)).draw (.term T)
        (ctx.prss.term T) ρ 2 256 else pure fun _ => 0) =
      oracleStep (termDrawsOn (hs := hs) ctx.self ctx.prss.term ρ C.terms) := by
    intro ρ
    rw [oracleStep_eq_localStep, termDrawsOn, liftComp_mapM]
    refine congrArg localStep (congrArg (List.mapM · C.terms) (funext fun T => ?_))
    split_ifs
    · simp only [bitCodec, prgBits, hstream]; exact prgBits_prgHash prims _ _ _ _ _
    · simp
  let pairsOf : ℕ → OracleComp (RoSpec hs C) (List (ℕ → Bit)) := fun ρ =>
    C.parties.mapM fun j => if h : j = ctx.self then pure fun _ => 0
      else roPrgBits (hs := hs) (.pair (C.pairOf ctx.self j (Ne.symm h))) (ctx.prss.pair j) ρ 2 256
  have hpairsEq : ∀ ρ, localStep (C := C) (E := E) (G := RealSpec) (C.parties.mapM fun j =>
      if h : j = ctx.self then pure fun _ => 0
      else (bitCodec (E := E) (signHash prims)).draw (.pair (C.pairOf ctx.self j (Ne.symm h)))
        (ctx.prss.pair j) ρ 2 256) = oracleStep (pairsOf ρ) := by
    intro ρ
    rw [oracleStep_eq_localStep, liftComp_mapM]
    refine congrArg localStep (congrArg (List.mapM · C.parties) (funext fun j => ?_))
    split_ifs
    · simp
    · simp only [bitCodec, prgBits, hstream]; exact prgBits_prgHash prims _ _ _ _ _
  have hdig : ∀ (r : List (ℕ → Bit)) (h : C.Term → List Bit),
      localStep (C := C) (E := E) (G := RealSpec) (C.terms.mapM fun T => if ctx.self ∈ C.holders T then do
        (signHash prims).digest (vector 256 (r.getD (C.terms.idxOf T) fun _ => 0))
          (← (signHash prims).history (h T))
      else pure zeroSeed) = oracleStep (digestsAt prims ctx.self C.terms
        (fun T => vector 256 (r.getD (C.terms.idxOf T) fun _ => 0)) h) :=
    fun r h => localStep_digests prims ctx.self (fun T => r.getD (C.terms.idxOf T) fun _ => 0) h
  have hpairs : ∀ ρ, NoCall (fun t => Touch prims (.inr (.inr t))) (pairsOf ρ) := by
    intro ρ
    refine noCall_mapM _ _ _ fun j => ?_
    split
    · exact noCall_pure _ _
    · refine noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_query _ _ fun h => ?_) fun _ =>
        noCall_pure _ _
      obtain ⟨⟨T, hT⟩, -⟩ := h
      cases hT
  unfold PProv
  simp only [prssRandomness, freshLabel, compareDigests, hterms, hpairsEq, hdig, StateT.run_bind,
    StateT.run_modifyGet, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
  simp only [oracleStep, localStep, OptionT.run_bind, OptionT.run_lift, Option.elimM,
    Option.elim_some, pure_bind, bind_assoc]
  refine ProvWhole.block ctx.self ctx.prss.term s.label _ (hpairs s.label) s.history _ fun z ds => ?_
  refine ProvWhole.bind (PProv.of_tail prims (PBound.of_classes prims
    (DigestBudgets.ClassBound.exchange _) (DigestBudgets.ClassBound.exchange _))) fun o => ?_
  cases o with
  | none => exact ProvWhole.pure _
  | some inbox =>
    refine ProvWhole.bind (PProv.of_tail prims (PBound.of_classes prims
      (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _))) fun o => ?_
    cases o with
    | none => exact ProvWhole.pure _
    | some u => exact hrest _

end Block

/-! ## The check and the runs -/

section Run

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E)

/-- The real check has check blocks. -/
theorem check_prov (ctx : Context C) (tuples : List (Tuple C)) :
    PProvS prims (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx)
      tuples : RunM (RoSpec hs C) C E RealSpec Unit) := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact PProvS.pure prims _
  refine (PProvS.of_tail prims (coinKey_tail prims K ctx)).bind prims fun key => ?_
  refine (PProvS.of_tail prims (expand_tail prims K key _)).bind prims fun τ => ?_
  refine (PProvS.lift prims (PProv.of_tail prims (PBound.of_classes prims
    (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))).bind prims
      fun _ => ?_
  refine (PProvS.foldlM prims _ (fun v j => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    exact (PProvS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun _ =>
      (PProvS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ => PProvS.pure prims _
  rcases v with ⟨xs, ys, D⟩
  refine (PProvS.foldlM prims _ (fun v j => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨A, B, D⟩
    exact (PProvS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun _ =>
      (PProvS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ => PProvS.pure prims _
  rcases v with ⟨A, B, D⟩
  refine (PProvS.of_tail prims (prssRandomness_tail prims ctx _ _ _
    (elementCodec_tail prims K _ _ (by decide)))).bind prims fun w => ?_
  refine (PProvS.of_tail prims (extendMult_tail prims K ctx _)).bind prims fun q => ?_
  refine saltsDigests_prov prims ctx _ ?_
  exact (PProvS.of_tail prims (challenge_tail prims K ctx)).bind prims fun _ =>
    (PProvS.lift prims (PProv.of_tail prims (PBound.of_classes prims
      (DigestBudgets.openSh_bound prims K ctx _ _) (DigestBudgets.openSh_bound prims K ctx _
        _)))).bind prims fun _ =>
      PProvS.lift prims (PProv.of_tail prims (PBound.of_classes prims
        (DigestBudgets.ClassBound.require _) (DigestBudgets.ClassBound.require _)))

/-- A run of a batch has check blocks. -/
theorem runJobs_prov (ctx : Context C) (mode : ReshareMode) (jobs : List Circuit)
    (inputs : List (C.Term → List Bit)) :
    PProvS prims (runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs :
      RunM (RoSpec hs C) C E RealSpec _) := by
  unfold runJobs
  refine (PProvS.foldlM prims _ (fun v layer => ?_) _ _).bind prims fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact (PProvS.of_tail prims (mult_tail prims K ctx mode _ _ _)).bind prims fun _ =>
      PProvS.pure prims _
  rcases v with ⟨wires, tuples⟩
  refine (PProvS.of_tail prims (rerand_tail prims K ctx mode _ _)).bind prims fun v' => ?_
  refine (check_prov prims K ctx _).bind prims fun _ => ?_
  exact (PProvS.lift prims (PProv.of_tail prims (PBound.of_classes prims
    ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by simp [DigestBudgets.copyCost]))
    ((DigestBudgets.openRep_bound prims K ctx _ _).mono (by simp [DigestBudgets.copyCost]))))).bind
      prims fun _ => PProvS.pure prims _

end Run

/-! ## The runs of a tree -/

section Tree

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- One ceremony has check blocks. -/
theorem ceremonyRun_prov (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    PProvS prims (ceremonyRun (signHash prims) K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _) := by
  unfold ceremonyRun batched
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine (PProvS.lift prims (PProv.of_tail prims (PBound.of_classes prims
    (DigestBudgets.prssSetup_bound prims (by decide) i)
    (DigestBudgets.prssSetup_bound prims (by decide) i)))).bind prims fun prss => ?_
  refine (PProvS.mapM prims _ (fun batch => ?_) _).bind prims fun _ => PProvS.pure prims _
  refine (PProvS.of_tail prims PState.get).bind prims fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine (PProvS.lift prims (PProv.of_tail prims (PBound.mapM_zero _ (fun job => PBound.of_classes
    prims (DigestBudgets.inputShares_bound prims _ (by decide) job)
    (DigestBudgets.inputShares_bound prims _ (by decide) job)) _))).bind prims fun inputs => ?_
  refine (PProvS.lift prims (runJobs_prov prims K _ _ _ _ _)).bind prims fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact (PProvS.of_tail prims (PState.set _)).bind prims fun _ => PProvS.pure prims _

omit [Field E] [Algebra Bit E] in
/-- The ceremonies of a tree have check blocks, when each hash call is a ceremony step with no
local call of `Touch`. -/
theorem ceremonyOutput_prov (H : Tsig.Hash C (QuietP (E := E) (LocalTouch prims)))
    (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit))))
    (hrun : ∀ jobs, PProvS prims (run jobs)) (held : HeldTop) (tree : Tree) :
    PProvS prims (ceremonyOutput (mapHash (quietPVal (LocalTouch prims)) H) publicParam run held
      tree) := by
  have hv : ∀ {α : Type} (x : QuietP (E := E) (LocalTouch prims) α),
      PProvS prims (quietPVal (LocalTouch prims) x) := fun x s => PProv.of_local prims (x.2 s)
  have hmap : ∀ {β : Type} (b : β),
      quietPVal (LocalTouch prims) (pure b : QuietP (E := E) (LocalTouch prims) β) = pure b :=
    fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : QuietP (E := E) (LocalTouch prims) β)
      (g : β → QuietP (E := E) (LocalTouch prims) γ),
      quietPVal (LocalTouch prims) (x >>= g) =
        quietPVal (LocalTouch prims) x >>= fun b => quietPVal (LocalTouch prims) (g b) :=
    fun _ _ => rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine (hrun topJobs).bind prims fun out => ?_
    rcases out with _ | outputs
    · exact PProvS.pure prims _
    dsimp only
    rw [← topOutputOf_map_monad (m := QuietP (E := E) (LocalTouch prims))
      (quietPVal (LocalTouch prims)) hmap hbind, map_eq_bind_pure_comp]
    exact (hv _).bind prims fun _ => PProvS.pure prims _
  | bottom b =>
    unfold ceremonyOutput
    refine (hrun (bottomJobs b)).bind prims fun out => ?_
    rcases out with _ | outputs
    · exact PProvS.pure prims _
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := QuietP (E := E) (LocalTouch prims))
      (quietPVal (LocalTouch prims)) hmap hbind]
    refine (hv _).bind prims fun root => ?_
    refine (hv (H.lanes _)).bind prims fun base => ?_
    rw [show (mapHash (quietPVal (LocalTouch prims)) H).lanes = fun x =>
        quietPVal (LocalTouch prims) (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := QuietP (E := E) (LocalTouch prims))
      (quietPVal (LocalTouch prims)) hmap hbind]
    refine (hv _).bind prims fun found => ?_
    rcases found with _ | ⟨randomizer, x⟩
    · exact PProvS.pure prims _
    dsimp only
    refine (hrun _).bind prims fun out => ?_
    rcases out with _ | values
    · exact PProvS.pure prims _
    dsimp only
    rw [← heldPath_map_monad (m := QuietP (E := E) (LocalTouch prims))
      (quietPVal (LocalTouch prims)) hmap hbind]
    refine (hv _).bind prims fun path => ?_
    rw [← layerRoot_map_monad (m := QuietP (E := E) (LocalTouch prims))
      (quietPVal (LocalTouch prims)) hmap hbind]
    refine (hv _).bind prims fun topRoot => ?_
    split_ifs
    · exact PProvS.pure prims _
    · exact PProvS.pure prims _

/-- The ceremonies of a tree at one operator have check blocks. -/
theorem newTree_prov (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PProv prims (newTree (signHash prims) K circuits settings i keys held tree :
      PartyM (RoSpec hs C) C E RealSpec _) := by
  have hrun := ceremonyOutput_prov prims
    (tailHash prims (localTouch_tail prims) (GameCount.signLanes prims)
      (GameCount.onlySign_signLanes prims))
    keys.publicParam
    (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys)
    (fun jobs => ceremonyRun_prov prims K circuits settings i keys jobs) held tree (0, 0)
  rw [mapHash_tailHash] at hrun
  unfold newTree newTreeWith
  rw [ceremonyHash_withLanes]
  refine PProv.bind prims ?_ fun out => ?_
  · unfold StateT.run'
    rw [map_eq_bind_pure_comp]
    exact PProv.bind prims hrun fun _ => PProv.pure prims _
  · rcases out with _ | output
    · exact ProvWhole.pure _
    · exact PProv.pure prims _

/-- The program of each operator in a run of a tree has check blocks. -/
def TreeProv : Prop :=
  ∀ (i : C.Party) (operator : OperatorState C) (tree : Tree),
    ProvWhole prims (treeProgram prims.hash K circuits settings i operator tree).run

/-- The program of each operator in a run of a tree has check blocks. -/
theorem treeProv : TreeProv (C := C) (E := E) prims K circuits settings := by
  intro i operator tree
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact ProvWhole.pure _
    · simp only [treeProgram, hk]
      exact newTree_prov prims K circuits settings _ _ _ _
  | bottom b' =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact ProvWhole.pure _
    · simp only [treeProgram, hk]
      exact ProvWhole.pure _
    · simp only [treeProgram, hk, ht]
      exact ProvWhole.pure _
    · simp only [treeProgram, hk, ht]
      exact newTree_prov prims K circuits settings _ _ _ _

end Tree

end ThresholdLeanXmssSecurity.DkgSecurityProof
