module

public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.EndTable
public import ThresholdLeanXmssDkg.Proofs.Correctness.Draws.OneKey
public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.SetupBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.TopCosts

/-!
# The hidden keys at the end of the game with a table

`TableAllows F` allows under a name the entries of the table `F` of that name. In the game with
the table `F`, each honest call of `PRG` under a hidden name has a key that `TableAllows F` allows.
The private table of `jointKeyWorld` gets an entry only from such a call, so `keyProvenance`
proves `KeyProvenance`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

open DigestBudgets (ClassBound StateBound)
open Draws (NoBad NoBadS)
open _root_.ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit (Entry Table entryName
  tableFresh)

attribute [local instance] Classical.propDecidable

attribute [local irreducible] wrongOutput

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The keys of an overlay -/

section Overlay

/-- The table `F` allows under the name `N` each entry of `F` of that name. -/
def TableAllows {n : ℕ} (F : Table C n) (N : KeyName C) (k : Seed) : Prop :=
  ∃ x : Entry C n, entryName x.2 = N ∧ F x = k

/-- A key of the overlay of the fresh keys `fresh` under a hidden name is a fresh key of that
name. -/
theorem nameKey_overlay_hidden (D : C.Coalition) (i : C.Party) (prss : PrssKeys C)
    (fresh : FreshKeys C) (N : KeyName C) (k : Seed)
    (h : NameKey i (prssOverlay D i prss fresh) N k) (hN : Hidden D N) :
    (∃ T, N = .term T ∧ k = fresh.1 T) ∨ (∃ p, N = .pair p ∧ k = fresh.2 p) := by
  rcases h with ⟨T, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · refine Or.inl ⟨T, rfl, ?_⟩
    have hT : ¬ KnownTo D.1 T := hN
    simp [prssOverlay, seedGenHiddenOverlay, dealtKeys, hT, hi]
  · refine Or.inr ⟨_, rfl, ?_⟩
    have hij : i ∉ D.1 ∧ j ∉ D.1 := by
      obtain ⟨h1, h2⟩ := hN
      rcases Draws.pairOf_ends i j (Ne.symm hj) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at h1
        rw [e2] at h2
        exact ⟨h1, h2⟩
      · rw [e1] at h1
        rw [e2] at h2
        exact ⟨h2, h1⟩
    simp [prssOverlay, seedGenHiddenOverlay, dealtKeys, hij.1, hij.2, hj]

end Overlay

/-! ## The draws of the programs of a run -/

section Programs

open SetupBudgets (PBound PState)

variable {E : Type} (D : C.Coalition) (S : KeyName C → Seed → Prop)

/-- A program with no bad draw for `A` has no bad draw for `A'`, when `A'` allows each key that
`A` allows under a hidden name. -/
theorem noBad_mono {A : KeyName C → Seed → Prop} {α : Type}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    (hA : ∀ N k, Hidden D N → A N k → S N k) (h : NoBad D A p) : NoBad D S p :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with ((_ | _ | x) | _) | _
    · exact ht.elim
    · exact ht.elim
    · exact ⟨ht.1, fun hA' => ht.2 (hA _ _ ht.1 hA')⟩
    · exact ht.elim
    · exact ht.elim) h

theorem noBad_map {α β : Type} {p : PartyM (RoSpec hs C) C E RealSpec α} (f : α → β)
    (h : NoBad D S p) : NoBad D S (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact Draws.NoBad.bind h fun _ => SetupBudgets.PBound.pure _

/-- A program on the counters of a run and of the ceremonies that moves the ceremony counter from
`n` to `m` and has no bad draw for `S`. -/
def Steps {α : Type} (x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α)
    (n m : ℕ) : Prop :=
  ∀ s, ∃ Y : PartyM (RoSpec hs C) C E RealSpec (α × (ℕ × ℕ)),
    (x.run s).run n = (fun p => (p, m)) <$> Y ∧ NoBad D S Y

/-- A program on the counters with no bad draw for `S` from the ceremony counter `n`. -/
def NoBadAt {α : Type} (x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α)
    (n : ℕ) : Prop :=
  ∀ s, NoBad D S ((x.run s).run n)

variable {D S}

theorem Steps.pure {α : Type} (a : α) (n : ℕ) :
    Steps D S (pure a : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) n n :=
  fun s => ⟨Pure.pure (a, s), by simp, SetupBudgets.PBound.pure _⟩

theorem Steps.lift {α : Type} {y : PartyM (RoSpec hs C) C E RealSpec α} (h : NoBad D S y)
    (n : ℕ) :
    Steps D S (StateT.lift (StateT.lift y) :
      StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) n n := fun s =>
  ⟨(fun a => (a, s)) <$> y, by simp, noBad_map D S _ h⟩

theorem Steps.counterLift {α : Type} {y : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : ∀ s, NoBad D S (y.run s)) (n : ℕ) : Steps D S (counterLift y) n n := fun s =>
  ⟨y.run s, by rw [map_eq_bind_pure_comp]; rfl, h s⟩

theorem Steps.get (n : ℕ) :
    Steps D S (get : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) (ℕ × ℕ))
      n n := fun s =>
  ⟨Pure.pure (s, s), by simp, SetupBudgets.PBound.pure _⟩

theorem Steps.set (s' : ℕ × ℕ) (n : ℕ) :
    Steps D S (set s' : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) PUnit)
      n n := fun s =>
  ⟨Pure.pure (PUnit.unit, s'), by simp, SetupBudgets.PBound.pure _⟩

theorem Steps.bind {α β : Type}
    {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n m k : ℕ}
    (hx : Steps D S x n m) (hf : ∀ a, Steps D S (f a) m k) : Steps D S (x >>= f) n k := fun s => by
  obtain ⟨Y, hY, hYb⟩ := hx s
  choose G hG hGb using fun (p : α × (ℕ × ℕ)) => hf p.1 p.2
  refine ⟨Y >>= G, ?_, Draws.NoBad.bind hYb hGb⟩
  rw [StateT.run_bind, StateT.run_bind, hY, bind_map_left, map_bind]
  exact bind_congr fun p => hG p

theorem NoBadAt.bind {α β : Type}
    {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n m : ℕ}
    (hx : Steps D S x n m) (hf : ∀ a, NoBadAt D S (f a) m) : NoBadAt D S (x >>= f) n :=
  fun s => by
  obtain ⟨Y, hY, hYb⟩ := hx s
  rw [StateT.run_bind, StateT.run_bind, hY, bind_map_left]
  exact Draws.NoBad.bind hYb fun p => hf p.1 p.2

theorem NoBadAt.of_steps {α : Type}
    {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α} {n m : ℕ}
    (hx : Steps D S x n m) : NoBadAt D S x n := fun s => by
  obtain ⟨Y, hY, hYb⟩ := hx s
  rw [hY]
  exact noBad_map D S _ hYb

theorem Steps.mapM {α β : Type}
    (f : α → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β) (n : ℕ)
    (hf : ∀ a, Steps D S (f a) n n) : ∀ xs : List α, Steps D S (xs.mapM f) n n
  | [] => by simpa using Steps.pure (D := D) (S := S) ([] : List β) n
  | a :: xs => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (Steps.mapM f n hf xs).bind fun bs => Steps.pure _ _

theorem steps_get_bind {β : Type}
    {f : ℕ → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n k : ℕ}
    (hf : Steps D S (f n) n k) :
    Steps D S (StateT.lift (get : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) ℕ) >>= f) n k :=
  fun s => by
  obtain ⟨Y, hY, hYb⟩ := hf s
  exact ⟨Y, by simpa using hY, hYb⟩

theorem steps_set_bind {β : Type}
    {f : PUnit → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n m k : ℕ}
    (hf : Steps D S (f PUnit.unit) m k) :
    Steps D S (StateT.lift (set m : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) PUnit) >>= f)
      n k := fun s => by
  obtain ⟨Y, hY, hYb⟩ := hf s
  refine ⟨Y, ?_, hYb⟩
  rw [← hY]
  rfl

variable (D S) in
/-- A step of a slot ceremony that keeps the ceremony counter and has no bad draw. -/
def StepsQuiet (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α // ∀ n, Steps D S x n n}

/-- The computation of an element of `StepsQuiet`.
It is irreducible, so that unification never unfolds a deep computation. -/
@[irreducible] def stepsVal {α : Type} (x : StepsQuiet (hs := hs) (E := E) D S α) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α :=
  x.1

instance : Monad (StepsQuiet (hs := hs) (E := E) D S) where
  pure a := ⟨pure a, fun n => Steps.pure a n⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, fun n => Steps.bind (x.2 n) fun a => (f a).2 n⟩

instance : LawfulMonad (StepsQuiet (hs := hs) (E := E) D S) := LawfulMonad.mk'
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

/-- The ceremonies of a tree have no bad draw, when each ceremony of index below `treeSetups tree`
moves the counter by one with no bad draw and each hash call keeps the counter with no bad
draw. -/
theorem noBadAt_ceremonyOutput (H : Tsig.Hash C (StepsQuiet (hs := hs) (E := E) D S))
    (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec))
      (Option (List (List Bit))))
    (held : HeldTop) (tree : Tree)
    (hrun : ∀ jobs c, c < treeSetups tree → Steps D S (run jobs) c (c + 1)) :
    NoBadAt D S (ceremonyOutput (Reduction.MapMonad.mapHash stepsVal H) publicParam run held tree)
      0 := by
  have hq : ∀ {α : Type} (x : StepsQuiet (hs := hs) (E := E) D S α) (n : ℕ),
      Steps D S (stepsVal x) n n := fun x n => by unfold stepsVal; exact x.2 n
  have hmap : ∀ {β : Type} (b : β),
      stepsVal (pure b : StepsQuiet (hs := hs) (E := E) D S β) = pure b := fun _ => by
    unfold stepsVal; rfl
  have hbind : ∀ {β γ : Type} (x : StepsQuiet (hs := hs) (E := E) D S β)
      (g : β → StepsQuiet (hs := hs) (E := E) D S γ),
      stepsVal (x >>= g) = stepsVal x >>= fun b => stepsVal (g b) := fun _ _ => by
    unfold stepsVal; rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine NoBadAt.bind (hrun _ 0 (by simp [treeSetups])) fun o => ?_
    rcases o with _ | outputs
    · exact NoBadAt.of_steps (Steps.pure _ _)
    dsimp only
    rw [← topOutputOf_map_monad (m := StepsQuiet (hs := hs) (E := E) D S) stepsVal hmap hbind,
      map_eq_bind_pure_comp]
    exact NoBadAt.of_steps (Steps.bind (hq _ _) fun _ => Steps.pure _ _)
  | bottom b =>
    unfold ceremonyOutput
    refine NoBadAt.bind (hrun _ 0 (by simp [treeSetups])) fun o => ?_
    rcases o with _ | outputs
    · exact NoBadAt.of_steps (Steps.pure _ _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := StepsQuiet (hs := hs) (E := E) D S) stepsVal
      hmap hbind]
    change NoBadAt D S _ 1
    refine NoBadAt.bind (m := 1) (hq _ 1) fun root => ?_
    refine NoBadAt.bind (m := 1) (hq (H.lanes _) 1) fun base => ?_
    rw [show (Reduction.MapMonad.mapHash stepsVal H).lanes = fun x => stepsVal (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := StepsQuiet (hs := hs) (E := E) D S) stepsVal hmap hbind]
    refine NoBadAt.bind (m := 1) (hq _ 1) fun found => ?_
    rcases found with _ | ⟨randomizer, x⟩
    · exact NoBadAt.of_steps (Steps.pure _ _)
    dsimp only
    refine NoBadAt.bind (hrun _ 1 (by simp [treeSetups])) fun out => ?_
    rcases out with _ | values
    · exact NoBadAt.of_steps (Steps.pure _ _)
    dsimp only
    change NoBadAt D S _ 2
    rw [← heldPath_map_monad (m := StepsQuiet (hs := hs) (E := E) D S) stepsVal hmap hbind]
    refine NoBadAt.bind (m := 2) (hq _ 2) fun path => ?_
    rw [← layerRoot_map_monad (m := StepsQuiet (hs := hs) (E := E) D S) stepsVal hmap hbind]
    refine NoBadAt.bind (m := 2) (hq _ 2) fun topRoot => ?_
    split_ifs
    · exact NoBadAt.of_steps (Steps.pure _ _)
    · exact NoBadAt.of_steps (Steps.pure _ _)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem steps_localStep {α : Type} {oa : OracleComp (LocalSpec hs C) α}
    (h : GameCount.OnlySign prims oa) (n : ℕ) :
    Steps D S (counterLift (StateT.lift (Dkg.localStep oa) :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α)) n n := by
  have hb : NoBad D S (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) :=
    Draws.noBad_localStep prims (DigestBudgets.noCall_of_onlySign prims (c := .stream) (by decide) h)
  exact Steps.counterLift (fun s => by
    change NoBad D S (Dkg.localStep oa >>= fun a => Pure.pure (a, s))
    exact Draws.NoBad.bind hb fun _ => SetupBudgets.PBound.pure _) n

/-- The hash calls of a slot ceremony with the lanes hash `signLanes`, as steps that keep the
counter with no bad draw. -/
def stepsHash : Tsig.Hash C (StepsQuiet (hs := hs) (E := E) D S) where
  lanes x := ⟨_, steps_localStep prims (GameCount.onlySign_signLanes prims x)⟩
  prf seed x := ⟨_, steps_localStep prims ((GameCount.onlySign_iff prims _).2
    ((GameCount.onlyHash prims).prf seed x).2)⟩
  mask key x message J := ⟨_, steps_localStep prims ((GameCount.onlySign_iff prims _).2
    ((GameCount.onlyHash prims).mask key x message J).2)⟩

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The lanes calls of `stepsHash` agree with those of `slotHash` on the arrays of the scheme. -/
theorem slotHash_lanesAgree_steps :
    LanesAgree (slotHash (E := E) prims).lanes
      (Reduction.MapMonad.mapHash stepsVal (stepsHash (D := D) (S := S) prims)).lanes := by
  intro a b c d rest hd
  change stepsVal _ = _
  unfold stepsVal
  change counterLift (StateT.lift (Dkg.localStep (GameCount.signLanes prims _))) =
    counterLift (StateT.lift (Dkg.localStep (prims.hash.lanes _)))
  rw [GameCount.lanesAgree_signLanes prims a b c d rest hd]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A slot ceremony at the ceremony counter `c` with fresh keys `fk` moves the counter to `c + 1`.
It has no bad draw for `S` when `S` allows each key of the overlay of `fk` under a hidden name. -/
theorem slotCeremony_steps (fresh : ℕ → Option (FreshKeys C)) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job) (c : ℕ) (fk : FreshKeys C) (hc : fresh c = some fk)
    (hgood : ∀ prss N k, Hidden D N → NameKey i (prssOverlay D i prss fk) N k → S N k) :
    Steps D S (slotCeremony prims K circuits settings D fresh i keys jobs) c (c + 1) := by
  unfold slotCeremony
  refine steps_get_bind (steps_set_bind ?_)
  refine Steps.bind (Steps.lift (Draws.NoBad.of_class prims
    (DigestBudgets.prssSetup_bound prims (c := .stream) (by decide) i)) _) fun prss => ?_
  simp only [hc, Option.map_some, Option.getD_some]
  unfold batched
  refine Steps.bind (Steps.mapM _ _ (fun js => ?_) _) fun _ => Steps.pure _ _
  refine Steps.bind (Steps.get _) fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine Steps.bind (Steps.lift (Draws.NoBad.of_class prims ((ClassBound.mapM _ 0 (fun job => ?_)
    _).mono (by simp))) _) fun inputs => ?_
  · have h := DigestBudgets.inputShares_bound (E := E) prims ⟨i, keys, prssOverlay D i prss fk⟩
      (c := .stream) (by decide) job
    simp only [DigestBudgets.signHash, inputShares_withLanes] at h
    exact h
  refine Steps.bind (Steps.lift ?_ _) fun r => ?_
  · have h := Draws.runJobs_noBad (D := D) prims K ⟨i, keys, prssOverlay D i prss fk⟩ settings.mode
      (js.map (circuits keys.publicParam ·.kind)) inputs
    simp only [realRunBuildingBlocks_withLanes] at h
    exact noBad_mono D S (fun N k hN hk => hgood prss N k hN hk) (h _)
  rcases r with ⟨outputs, state⟩
  exact Steps.bind (Steps.set _ _) fun _ => Steps.pure _ _

/-- The fresh keys `fk` are entries of the table `F` under their names. -/
def GoodFor {n : ℕ} (F : Table C n) (fk : FreshKeys C) : Prop :=
  (∀ T, TableAllows F (.term T) (fk.1 T)) ∧ ∀ p, TableAllows F (.pair p) (fk.2 p)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem goodFor_tableFresh {n : ℕ} (F : Table C n) (slot : ℕ) (h : slot < n) :
    ∃ fk, tableFresh F slot = some fk ∧ GoodFor F fk :=
  ⟨(fun T => F (⟨slot, h⟩, .inl T), fun p => F (⟨slot, h⟩, .inr p)), by simp [tableFresh, h],
    fun T => ⟨(⟨slot, h⟩, .inl T), rfl, rfl⟩, fun p => ⟨(⟨slot, h⟩, .inr p), rfl, rfl⟩⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of `tree` has no bad draw for the table `F`, when each
ceremony of the run has fresh keys from `F`. -/
theorem slotProgram_noBad {n : ℕ} (F : Table C n) (fresh : ℕ → Option (FreshKeys C)) (tree : Tree)
    (hfresh : ∀ c, c < treeSetups tree → ∃ fk, fresh c = some fk ∧ GoodFor F fk) (i : C.Party)
    (operator : OperatorState C) :
    NoBad D (TableAllows F) (slotProgram prims K circuits settings D fresh i operator tree) := by
  have htree : ∀ keys held, NoBad D (TableAllows F)
      (slotTree prims K circuits settings D fresh i keys held tree) := by
    intro keys held
    have hX := noBadAt_ceremonyOutput (D := D) (S := TableAllows F)
      (stepsHash prims) keys.publicParam
      (slotCeremony prims K circuits settings D fresh i keys) held tree (fun jobs c hc => by
        obtain ⟨fk, hfk, hgood⟩ := hfresh c hc
        refine slotCeremony_steps prims K circuits settings fresh i keys jobs c fk hfk
          fun prss N k hN hk => ?_
        rcases nameKey_overlay_hidden D i prss fk N k hk hN with ⟨T, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
        · exact hgood.1 T
        · exact hgood.2 p)
    unfold slotTree
    rw [← ceremonyOutput_withLanes (slotHash_lanesAgree_steps (D := D) (S := TableAllows F)
      prims)]
    refine Draws.NoBad.bind ?_ fun o => ?_
    · simp only [StateT.run'_eq, StateT.run_map]
      exact noBad_map D _ _ (noBad_map D _ _ (hX (0, 0)))
    · rcases o with _ | output
      · exact trivial
      · exact trivial
  cases tree with
  | top =>
    unfold slotProgram
    rcases operator.keys with _ | keys
    · exact trivial
    · exact htree keys _
  | bottom b =>
    unfold slotProgram
    rcases operator.keys with _ | keys <;> rcases operator.top with _ | top
    · exact trivial
    · exact trivial
    · exact trivial
    · exact htree keys top

end Programs

/-! ## The private table of `jointKeyWorld` -/

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  (D : C.Coalition)

/-- An honest call of `PRG` under a hidden name with a key that `A` does not allow. -/
abbrev WorldBad (A : KeyName C → Seed → Prop) : (WorldSpec (RoSpec hs C)).Domain → Prop :=
  SetupBudgets.HonestP (Draws.BadDraw (hs := hs) D A)

/-- The keys of the private table lie in `A`. -/
def KeysIn (A : KeyName C → Seed → Prop) (s : KeyJointState hs C) : Prop :=
  ∀ n k, s.keys (n, k) ≠ none → A n k

/-- One call of the ideal joint world keeps `KeysIn A` when it is no bad honest call. -/
theorem jointKeyWorld_keysIn (A : KeyName C → Seed → Prop) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ WorldBad D A t) (s : KeyJointState hs C) (hsk : KeysIn A s) :
    ∀ r ∈ support ((jointKeyWorld prims D false t).run s), KeysIn A r.2 := by
  intro r hr
  simp only [jointKeyWorld, StateT.run_mk, support_map, Set.mem_image] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  show KeysIn A p.2
  have hhash : ∀ (m : StateT hs.QueryCache ProbComp ((WorldSpec (RoSpec hs C)).Range t)),
      p ∈ support ((onJointHash m).run s) → KeysIn A p.2 := fun m hm => by
    obtain ⟨z, -, rfl⟩ := onJointHash_support _ s p hm
    exact hsk
  rcases t with ((u | q | x) | y) | (u | q | x)
  · exact hhash (prims.localAnswer (.inl u)) (by rw [← jointLocal_false]; exact hp)
  · exact hhash (prims.localAnswer (.inr (.inl q))) (by rw [← jointLocal_false]; exact hp)
  · exact hhash (prims.localAnswer (.inr (.inr x))) (by rw [← jointLocal_false]; exact hp)
  · exact hhash _ (by rw [← jointProgram_false]; exact hp)
  · exact hhash (prims.localAnswer (.inl u)) (by rw [← jointLocal_false]; exact hp)
  · exact hhash (prims.localAnswer (.inr (.inl q))) (by rw [← jointLocal_false]; exact hp)
  · by_cases hh : Hidden D x.1.1
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) = (do
          let h ← jointHidden prims false x.1
          pure (prims.aes.eval (aesKey h) x.2)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      have hA : A x.1.1 x.1.2 := by
        by_contra hn
        exact ht ⟨hh, hn⟩
      rcases hk : s.keys x.1 with _ | v
      · simp only [jointHidden, StateT.run_mk, hk, Bool.false_eq_true, ↓reduceIte, bind_pure_comp,
          support_map, Set.mem_image] at hw
        obtain ⟨v, -, rfl⟩ := hw
        intro n k hnk
        by_cases he : (n, k) = x.1
        · rw [← he] at hA
          exact hA
        · exact hsk n k (by simpa [QueryCache.cacheQuery_of_ne _ _ he] using hnk)
      · have hrun : (jointHidden prims false x.1).run s = pure (v, s) := by
          simp only [jointHidden, StateT.run_mk, hk]
        rw [hrun, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact hsk
    · have hc : jointKeyWorldCore prims D false (.inr (.inr (.inr x))) =
          jointLocal prims false (.inr (.inr x)) := by
        simp only [jointKeyWorldCore, hh, ↓reduceIte]
      rw [hc] at hp
      exact hhash (prims.localAnswer (.inr (.inr x))) (by rw [← jointLocal_false]; exact hp)

/-- A computation of the world with no bad honest call keeps `KeysIn A` in the ideal joint
world. -/
theorem simulateQ_keysIn (A : KeyName C → Seed → Prop) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (h : IsQueryBoundP oa (WorldBad D A) 0) :
    ∀ s, KeysIn A s → ∀ r ∈ support ((simulateQ (jointKeyWorld prims D false) oa).run s),
      KeysIn A r.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hs
  | query_bind t k ih =>
    intro s hs r hr
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    have ht : ¬ WorldBad D A t := by
      rcases h.1 with h1 | h1
      · exact h1
      · omega
    have hk := h.2 y.1
    simp only [ht, ↓reduceIte] at hk
    exact ih y.1 hk y.2 (jointKeyWorld_keysIn prims D A t ht s hs y hy) r hr

end World

/-! ## The walk of the game with a table -/

section Game

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)
  (D : C.Coalition) (F : Table C (gameSetups runLimit))

attribute [local instance] inhabitedField

/-- Each tree has at most `runLimit` runs. -/
def RunsIn {σ : Type} (s : RealState C σ) : Prop := ∀ tree, s.runs tree ≤ runLimit

/-- From each state with at most `runLimit` runs of each tree, `m` makes no bad honest call for
the table `F`, and it ends in such a state. -/
def RKeeps {σ α : Type} (m : WorldM hs C σ α) : Prop :=
  ∀ s, RunsIn runLimit s → IsQueryBoundP (m.run s) (WorldBad D (TableAllows F)) 0 ∧
    ∀ z ∈ support (m.run s), RunsIn runLimit z.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A ceremony of an allowed run has a slot below `gameSetups`. -/
theorem setupsBefore_add_lt (runs : Tree → ℕ) (hruns : ∀ tree, runs tree ≤ runLimit)
    (tree : Tree) (hrun : runs tree < runLimit) (c : ℕ) (hc : c < treeSetups tree) :
    setupsBefore runs + c < gameSetups runLimit := by
  have hsum : ∀ T : Finset (Fin (2 ^ LAYER_HEIGHT)),
      ∑ b ∈ T, runs (.bottom b) * treeSetups (.bottom b) ≤ T.card * (runLimit * 2) := fun T => by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by
      simp only [treeSetups, one_mul]; nlinarith [hruns (.bottom b)]
  have hcard : (Finset.univ : Finset (Fin (2 ^ LAYER_HEIGHT))).card = 2 ^ LAYER_HEIGHT := by simp
  have hpos : 0 < 2 ^ LAYER_HEIGHT := by positivity
  unfold setupsBefore gameSetups
  cases tree with
  | top =>
    simp only [treeSetups, Nat.lt_one_iff] at hc ⊢
    subst hc
    have := hsum Finset.univ
    rw [hcard] at this
    simp only [treeSetups] at this
    nlinarith
  | bottom b =>
    simp only [treeSetups] at hc ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have := hsum (Finset.univ.erase b)
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), hcard] at this
    have htop := hruns .top
    simp only [treeSetups] at this
    generalize ∑ x ∈ Finset.univ.erase b, runs (Tree.bottom x) * 2 = X at this ⊢
    obtain ⟨N, hN⟩ : ∃ N, 2 ^ LAYER_HEIGHT = N + 1 := ⟨2 ^ LAYER_HEIGHT - 1, by omega⟩
    rw [hN, Nat.add_sub_cancel] at this
    rw [hN]
    nlinarith

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The fresh keys of the ceremonies of an allowed run are entries of the table. -/
theorem runFresh_good (runs : Tree → ℕ) (hruns : ∀ tree, runs tree ≤ runLimit) (tree : Tree)
    (hrun : runs tree < runLimit) (c : ℕ) (hc : c < treeSetups tree) :
    ∃ fk, (List.map (fun x => tableFresh F (setupsBefore runs + x))
        (List.range (treeSetups tree))).getD c none = some fk ∧ GoodFor F fk := by
  obtain ⟨fk, hfk, hgood⟩ := goodFor_tableFresh F _
    (setupsBefore_add_lt runLimit runs hruns tree hrun c hc)
  refine ⟨fk, ?_, hgood⟩
  rw [← hfk, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A call of the monitor is no bad call. -/
theorem monitorCall_not_worldBad {A : KeyName C → Seed → Prop}
    {t : (WorldSpec (RoSpec hs C)).Domain} (h : GameCount.MonitorCall prims t) :
    ¬ WorldBad D A t := by
  rcases t with _ | (_ | _ | x)
  · exact fun hb => hb
  · exact fun hb => hb
  · exact fun hb => hb
  · exact (show False from h).elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The monitor makes no bad call. -/
theorem wrongOutput_noBad (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    IsQueryBoundP (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs))
      (WorldBad D (TableAllows F)) 0 :=
  (noCall_iff _ _).1 (GameCount.wrongOutput_noCall prims D _
    (fun _ ht => monitorCall_not_worldBad prims D ht) keys tree outputs)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A bad call is an honest call in class `stream`. -/
theorem worldBad_of_honestIn {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : IsQueryBoundP oa (HonestIn prims .stream) 0) :
    IsQueryBoundP oa (WorldBad D (TableAllows F)) 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with _ | (_ | _ | _)
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
    · rfl) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- A bad call is a call of `Adds .stream`. -/
theorem worldBad_of_adds {β : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) β}
    (h : IsQueryBoundP oa (FirstCounts.Adds prims .stream) 0) :
    IsQueryBoundP oa (WorldBad D (TableAllows F)) 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with _ | (_ | _ | _)
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
    · rfl) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- An allowed run of `tree` makes no bad call, and it keeps the bound on the runs. -/
theorem drawTreeRun_keeps (net : NetAdversary (RoSpec hs C) C E) (tree : Tree)
    (s : RealState C net.State) (hs : RunsIn runLimit s) (hrun : s.runs tree < runLimit) :
    IsQueryBoundP ((UsedHit.drawTreeRun prims K circuits settings
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net tree).run s)
        (WorldBad D (TableAllows F)) 0 ∧
      ∀ z ∈ support ((UsedHit.drawTreeRun prims K circuits settings
        (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net tree).run s),
          RunsIn runLimit z.2 := by
  unfold UsedHit.drawTreeRun
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set, List.mapM_pure, liftComp_pure, worldRoles_honest, free_pure]
  have hvote : ∀ (st : net.State) (outputs : C.Party → Option TreeOutput),
      IsQueryBoundP (voteRound worldRoles D net st fun i =>
          (outputs i).bind (treeVote prims.hash tree))
        (WorldBad D (TableAllows F)) 0 := fun st outputs =>
    worldBad_of_honestIn prims _ D F (FirstCounts.voteRound_honestIn prims .stream (by decide) D net
      st _ fun j q hq => by
        obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
        exact FirstCounts.isVote_treeVote prims tree o q ho)
  refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) ((SetupBudgets.executePhase_boundP _ D net _ _ _
    (fun _ => 0) fun j _ => slotProgram_noBad (D := D) prims K circuits settings F _ tree
      (runFresh_good runLimit F s.runs hs tree hrun) j _).mono (by simp)) fun r _ =>
      (isQueryBoundP_bind (n := 0) (m := 0) (wrongOutput_noBad prims runLimit D F _ _ _)
        fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0) (hvote _ _) fun _ _ =>
          isQueryBoundP_pure _ _ _).mono le_rfl).mono le_rfl).mono le_rfl, fun z hz => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, y, -, v, -, rfl⟩ := hz
  intro tree'
  by_cases ht : tree' = tree
  · subst ht
    simp only [afterRun, Function.update_self]
    omega
  · simp only [afterRun, Function.update_of_ne ht]
    exact hs tree'

end Game

section Walk

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) {runLimit : ℕ}
  {D : C.Coalition} {F : Table C (gameSetups runLimit)}

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_pure {σ α : Type} (a : α) : RKeeps runLimit D F (pure a : WorldM hs C σ α) :=
  fun s hs =>
  ⟨by rw [StateT.run_pure]; exact isQueryBoundP_pure _ _ _, fun z hz => by
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_bind {σ α β : Type} {x : WorldM hs C σ α} {f : α → WorldM hs C σ β}
    (hx : RKeeps runLimit D F x) (hf : ∀ a, RKeeps runLimit D F (f a)) :
    RKeeps runLimit D F (x >>= f) := fun s hs => by
  rw [StateT.run_bind]
  refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) (hx s hs).1 fun y hy =>
    (hf y.1 y.2 ((hx s hs).2 y hy)).1).mono le_rfl, fun z hz => ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact (hf y.1 y.2 ((hx s hs).2 y hy)).2 z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_get {σ : Type} : RKeeps runLimit D F (get : WorldM hs C σ _) := fun s hs => by
  rw [StateT.run_get]
  refine ⟨isQueryBoundP_pure _ _ _, fun z hz => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_map {σ α β : Type} {x : WorldM hs C σ α} (g : α → β)
    (hx : RKeeps runLimit D F x) : RKeeps runLimit D F (g <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact rkeeps_bind hx fun _ => rkeeps_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_get_bind {σ β : Type} {f : RealState C σ → WorldM hs C σ β}
    (hf : ∀ s, RunsIn runLimit s → RKeeps runLimit D F (f s)) :
    RKeeps runLimit D F (get >>= f) := fun s hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact hf s hs s hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_lift {σ α : Type} {oa : OracleComp (WorldSpec (RoSpec hs C)) α}
    (h : IsQueryBoundP oa (WorldBad D (TableAllows F)) 0) :
    RKeeps runLimit D F (StateT.lift oa : WorldM hs C σ α) := fun s hs => by
  rw [StateT.run_lift]
  refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) h fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl,
    fun z hz => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz
  exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_modify {σ : Type} (f : RealState C σ → RealState C σ)
    (hf : ∀ s, (f s).runs = s.runs) : RKeeps runLimit D F (modify f : WorldM hs C σ Unit) :=
  fun s hs => by
  rw [StateT.run_modify]
  refine ⟨isQueryBoundP_pure _ _ _, fun z hz => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  intro tree
  rw [hf]
  exact hs tree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem rkeeps_simulateQ {σ κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (WorldM hs C σ)) (h : ∀ q, RKeeps runLimit D F (impl q)) {α : Type}
    (oa : OracleComp spec α) : RKeeps runLimit D F (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact rkeeps_pure a
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    exact rkeeps_bind (h q) ih

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The allowed runs of `tree` make no bad call and keep the bound on the runs. -/
theorem drawTreeRuns_keeps (net : NetAdversary (RoSpec hs C) C E) (tree : Tree) : ∀ count,
    RKeeps runLimit D F (UsedHit.drawTreeRuns prims K circuits settings runLimit
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net tree count)
  | 0 => rkeeps_pure _
  | count + 1 => by
    intro s hs
    simp only [UsedHit.drawTreeRuns, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hmay
    · have h1 := drawTreeRun_keeps prims K circuits settings runLimit D F net tree s hs
        (FirstCounts.mayRun_lt runLimit hmay)
      rw [StateT.run_bind]
      refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) h1.1 fun y hy =>
        (drawTreeRuns_keeps net tree count y.2 (h1.2 y hy)).1).mono le_rfl, fun z hz => ?_⟩
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact (drawTreeRuns_keeps net tree count y.2 (h1.2 y hy)).2 z hz
    · exact rkeeps_pure _ s hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
theorem drawTreeRequest_keeps (net : NetAdversary (RoSpec hs C) C E)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    RKeeps runLimit D F (UsedHit.drawTreeRequest prims K circuits settings runLimit
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D net b) := by
  unfold UsedHit.drawTreeRequest
  refine rkeeps_bind (drawTreeRuns_keeps prims K circuits settings net _ 1) fun _ =>
    rkeeps_get_bind fun s _ => ?_
  split
  · refine rkeeps_bind (rkeeps_lift ?_) fun _ => rkeeps_pure _
    rw [worldRoles_honest]
    exact worldBad_of_adds prims _ D F (FirstCounts.free_noAdds prims (c := .stream) (by decide)
      (FirstCounts.onlySign_F prims _ _))
  · exact rkeeps_pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
theorem signRequest_keeps {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    RKeeps runLimit D F (signRequest worldRoles prims.hash D i leafIndex request :
      WorldM hs C σ _) := fun s hs => by
  unfold signRequest
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc]
  refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl,
    fun z hz => ?_⟩
  · rw [worldRoles_honest]
    exact worldBad_of_adds prims _ D F (DigestBudgets.signQuiet prims (c := .stream) (by decide) D _ _
      _)
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The signing phase makes no bad call and keeps the bound on the runs. -/
theorem drawSigning_keeps (A : Adversary (RoSpec hs C) C E) :
    RKeeps runLimit D F (UsedHit.drawSigning prims K circuits settings runLimit
      (fun slot => pure (tableFresh F slot)) (wrongOutput prims.hash.toHash D) D A) := by
  unfold UsedHit.drawSigning
  refine rkeeps_get_bind fun s _ => ?_
  split
  · exact rkeeps_pure _
  · refine rkeeps_bind (rkeeps_simulateQ _ (fun q => ?_) _) fun forgery => ?_
    · rcases q with t' | q | q
      · exact rkeeps_lift (worldBad_of_honestIn prims _ D F
          (DigestBudgets.honestIn_adversary prims (c := .stream) _))
      · rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact rkeeps_pure _
        · exact drawTreeRequest_keeps prims K circuits settings A.net b
        · exact signRequest_keeps prims _ _ _
        · exact signRequest_keeps prims _ _ _
      · rcases q with _ | state
        · exact rkeeps_map _ rkeeps_get
        · exact rkeeps_modify (fun s : RealState C A.net.State => { s with adversary := state })
            fun _ => rfl
    · refine rkeeps_get_bind fun s' _ => rkeeps_lift ?_
      rw [worldRoles_honest]
      exact worldBad_of_adds prims _ D F (FirstCounts.free_noAdds prims (c := .stream) (by decide)
        (ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit.onlySign_checkHeld prims D _ _ _))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The game with the table `F` makes no bad call. -/
theorem tableGame_noBad (A : Adversary (RoSpec hs C) C E) :
    IsQueryBoundP (UsedHit.tableGame prims K circuits settings runLimit F D A)
      (WorldBad D (TableAllows F)) 0 := by
  unfold UsedHit.tableGame UsedHit.drawGame UsedHit.drawRun
  rw [isQueryBoundP_map_iff, ← bind_assoc]
  refine (isQueryBoundP_bind (n := 0) (m := 0) (worldBad_of_honestIn prims _ D F
    ((GameCount.bound_iff _ _ _).1 (DigestBudgets.seedHonest prims (E := E) (c := .stream)
      (by decide) D A.net))) fun y _ => ?_).mono le_rfl
  obtain ⟨state, keys⟩ := y
  refine (isQueryBoundP_bind (n := 0) (m := 0) (worldBad_of_honestIn prims _ D F
    (FirstCounts.voteRound_honestIn prims .stream (by decide) D A.net state _ fun j q hq => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact FirstCounts.isVote_voteSeed prims _)) fun v _ => ?_).mono le_rfl
  obtain ⟨state, ok⟩ := v
  have hrun := (rkeeps_bind (drawTreeRuns_keeps prims K circuits settings (D := D) (F := F) A.net
    .top runLimit) fun _ => drawSigning_keeps prims K circuits settings A)
    (seedState D state keys ok) fun _ => Nat.zero_le _
  exact (isQueryBoundP_bind (n := 0) (m := 0) hrun.1 fun _ _ => isQueryBoundP_pure _ _ _).mono
    le_rfl

end Walk

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)
  {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- Each key of the private table at the end of the game with the table `F` is an entry of `F`
under its name. -/
theorem keyProvenance : UsedHit.KeyProvenance prims K circuits settings runLimit := by
  intro D A F r hr n k hk
  refine simulateQ_keysIn prims D (TableAllows F) _ (tableGame_noBad prims K circuits settings A)
    keyJointInitial (fun n k h => ?_) r hr n k hk
  exact absurd rfl h

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
