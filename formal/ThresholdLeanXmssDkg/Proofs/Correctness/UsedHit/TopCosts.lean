module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Collision.SetupBudgets
public import ThresholdLeanXmssDkg.Proofs.Correctness.UsedHit.Partition

/-!
# The cost of the reduction of a top slot

`slotHandler_bound` states that the handler of a slot reduction turns each call of the class
`prssSetup` on either copy into one counted call and makes no other counted call.
`simulateQ_pot` bounds a simulation on a state with a potential.
The other lemmas bound the calls of the class of the parts of the hybrid game, and
`topSlotPartCosts` proves `TopSlotPartCosts`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

attribute [local instance] Classical.propDecidable

/-! ## The handler of a slot reduction -/

section Handler

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A forwarded call of the class `prssSetup` is one counted call. -/
theorem forward_counted (q : ι) (hq : CellInClass prims .prssSetup q) {σ : Type} (s : σ) :
    IsQueryBoundP ((liftM (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C)
      (.inr (.inl q)))) : StateT σ (OracleComp (LocalSpec hs C)) _).run s) prims.Counted 1 := by
  have hc : prims.Counted (.inr (.inl q)) := by
    rcases hq with ⟨q', rfl, _⟩ | ⟨_, _, h⟩
    · simp [Primitives.Counted, prims.fixed_setupCell]
    · cases h
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr Nat.one_pos, fun u => ?_⟩
  simp [hc]

/-- One step of `slotHandler` makes one counted call for a call of `Adds .prssSetup` and none for
another call. -/
theorem slotHandler_step (D : C.Coalition) (t : (WorldSpec (RoSpec hs C)).Domain)
    (s : KeyJointState hs C) :
    IsQueryBoundP ((slotHandler prims D t).run s) prims.Counted
      (if FirstCounts.Adds prims .prssSetup t then 1 else 0) := by
  rcases t with ((u | q | x) | y) | (u | q | x)
  all_goals first
    | (by_cases hq : CellInClass prims .prssSetup q
       · simp only [slotHandler, hq, ite_true]
         exact (forward_counted prims q hq s).mono (by
           simp [FirstCounts.Adds, InClass, hq])
       · simp only [slotHandler, hq, ite_false, StateT.run_mk]
         exact (ThresholdLeanXmssSecurity.isQueryBoundP_liftComp_counted prims _).mono (Nat.zero_le _))
    | (simp only [slotHandler, StateT.run_mk]
       exact (ThresholdLeanXmssSecurity.isQueryBoundP_liftComp_counted prims _).mono (Nat.zero_le _))

/-- A computation with at most `n` calls of `Adds .prssSetup` gives, under `slotHandler`, a
computation with at most `n` counted calls, from each private state. -/
theorem slotHandler_bound (D : C.Coalition) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α)
    (n : ℕ) (h : IsQueryBoundP oa (FirstCounts.Adds prims .prssSetup) n) (s : KeyJointState hs C) :
    IsQueryBoundP ((simulateQ (slotHandler prims D) oa).run s) prims.Counted n :=
  h.simulateQ_run_StateT_of_step (slotHandler_step prims D) s

end Handler

/-! ## A simulation on a state with a potential -/

/-- A simulation on a state with a potential `Φ`. Each step of the handler from the state `s`
makes at most `d` calls of `P`, and each state at its end has a potential of at most `Φ s` plus `c`
for a call of `Q`, less `d`. Then a source with at most `n` calls of `Q` makes at most `n c + Φ s`
calls of `P` from `s`. -/
theorem simulateQ_pot {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (Q : ι → Prop) (P : ι' → Prop)
    (Φ : σ → ℕ) (c : ℕ)
    (hstep : ∀ t s, ∃ d, d ≤ Φ s + (if Q t then c else 0) ∧ IsQueryBoundP ((impl t).run s) P d ∧
      ∀ r ∈ support ((impl t).run s), Φ r.2 + d ≤ Φ s + if Q t then c else 0)
    (oa : OracleComp spec α) :
    ∀ n, IsQueryBoundP oa Q n → ∀ s, IsQueryBoundP ((simulateQ impl oa).run s) P (n * c + Φ s) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ s; simp
  | query_bind t k ih =>
    intro n h s
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨d, hd, hb, hsupp⟩ := hstep t s
    rw [simulateQ_query_bind, StateT.run_bind]
    change IsQueryBoundP (((impl t).run s) >>= fun p => (simulateQ impl (k p.1)).run p.2) P _
    refine (isQueryBoundP_bind hb
      (m := (if Q t then n - 1 else n) * c + (Φ s + (if Q t then c else 0) - d))
      fun r hr => (ih r.1 _ (h.2 r.1) r.2).mono ?_).mono ?_
    · have := hsupp r hr
      omega
    · by_cases hq : Q t
      · have hn := h.1.resolve_left (not_not.2 hq)
        simp only [hq, ↓reduceIte] at hd ⊢
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
      · simp only [hq, ↓reduceIte] at hd ⊢
        omega

/-! ## The calls of the class of one operator -/

section Operator

open SetupBudgets DigestBudgets

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PBound.map {p : (LocalSpec hs C).Domain → Prop} {α β : Type}
    {prog : PartyM (RoSpec hs C) C E RealSpec α} {n : ℕ}
    (f : α → β) (h : PBound p prog n) : PBound p (f <$> prog) n := by
  unfold PBound at h ⊢
  simpa [OptionT.run_map] using h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The setup with commit, reveal and echo of the PRSS of one operator makes at most
`4 n + termCount C` calls of the class `prssSetup`. -/
theorem commitRevealEcho_classBound (i : C.Party) (own : Parts C) :
    PBound (InClass prims .prssSetup) (commitRevealEcho prims.hash .prss i own :
      PartyM (RoSpec hs C) C E RealSpec _) (4 * C.n + termCount C) := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  have h1 : ∀ q : ThresholdLeanXmss.Dkg.SetupQuery C, ∀ oa, setupCall prims.real q = some oa →
      IsQueryBoundP (liftStreams (C := C) oa) (InClass prims .prssSetup) 1 :=
    fun q oa h => setup_queryBound prims _ q oa h 1 fun _ => Nat.one_pos
  have hex : ∀ outbox : Mail C E, PBound (InClass prims .prssSetup) (exchange outbox :
      PartyM (RoSpec hs C) C E RealSpec _) 0 :=
    fun outbox => PBound.of_class prims hp (ClassBound.exchange outbox)
  have hreq : ∀ q : Prop, PBound (InClass prims .prssSetup) (require q :
      PartyM (RoSpec hs C) C E RealSpec Unit) 0 :=
    fun q => PBound.of_class prims hp (ClassBound.require q)
  have hcommit : ∀ (f : C.Party → C.Party × C.Party × List Seed),
      IsQueryBoundP (C.parties.mapM fun j => prims.hash.commit .prss (f j).1 (f j).2.1 (f j).2.2)
        (InClass prims .prssSetup) C.n := fun f => by
    exact (queryBound_mapM _ _ 1 C.parties fun j _ =>
      h1 (.commit .prss (f j).1 (f j).2.1 (f j).2.2) _ rfl).mono
        (by rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupAgree.parties_length, Nat.mul_one])
  have hshared : ∀ (f : C.Party → List Seed),
      IsQueryBoundP (C.parties.mapM fun j => prims.hash.sharedKeys .prss (f j))
        (InClass prims .prssSetup) C.n := fun f => by
    exact (queryBound_mapM _ _ 1 C.parties fun j _ =>
      h1 (.sharedKeys .prss (f j)) _ rfl).mono (by rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupAgree.parties_length, Nat.mul_one])
  unfold commitRevealEcho
  refine (PBound.bind (PBound.localStep (hcommit fun j => (i, j, _))) fun _ =>
    PBound.bind (n := 0) (hex _) fun _ => PBound.bind (n := 0) (hex _) fun _ =>
    PBound.bind (PBound.localStep (hcommit fun j => (j, i, _))) fun _ =>
    PBound.bind (n := 0) (hreq _) fun _ =>
    PBound.bind (PBound.localStep (deriveKeys_count prims _ i _)) fun _ =>
    PBound.bind (PBound.localStep (hshared _)) fun _ =>
    PBound.bind (n := 0) (hex _) fun _ => PBound.bind (n := 0) (hreq _) fun _ =>
      PBound.pure _).mono ?_
  rw [ThresholdLeanXmssSecurity.DkgCorrectnessProof.SetupAgree.parties_length, check_terms_length, termCount]
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One PRSS setup of one operator makes at most `4 n + termCount C` calls of the class
`prssSetup`. -/
theorem prssSetup_classBound (i : C.Party) :
    PBound (InClass prims .prssSetup) (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec _)
      (4 * C.n + termCount C) := by
  unfold prssSetup prssSetupWith
  exact (PBound.bind (n := 0) (PBound.localStep (liftComp_prob_bound prims .prssSetup _))
    fun own => PBound.bind (m := 0) (commitRevealEcho_classBound prims i own) fun _ =>
      PBound.pure _).mono (by omega)

/-- A program on a state over the counter of the ceremonies makes at most `n` local calls of `p`
from each state and each counter. -/
def PState2 (p : (LocalSpec hs C).Domain → Prop) {σ α : Type}
    (prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) (n : ℕ) : Prop :=
  ∀ s, PState p (prog.run s) n

section PState2

variable {p : (LocalSpec hs C).Domain → Prop}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.mono {σ α : Type} {prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {n m : ℕ} (h : PState2 p prog n) (hnm : n ≤ m) : PState2 p prog m := fun s => (h s).mono hnm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.pure {σ α : Type} (a : α) :
    PState2 p (pure a : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) 0 :=
  fun _ => PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.bind {σ α β : Type} {prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n m : ℕ}
    (h : PState2 p prog n) (hf : ∀ a, PState2 p (f a) m) : PState2 p (prog >>= f) (n + m) :=
  fun s => PState.bind (h s) fun a => hf a.1 a.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.bind_le {σ α β : Type}
    {prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {n m k : ℕ}
    (h : PState2 p prog n) (hf : ∀ a, PState2 p (f a) m) (hk : n + m ≤ k) :
    PState2 p (prog >>= f) k :=
  (PState2.bind h hf).mono hk

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.zero_bind {σ α β : Type}
    {prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α}
    {f : α → StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β} {m : ℕ}
    (h : PState2 p prog 0) (hf : ∀ a, PState2 p (f a) m) : PState2 p (prog >>= f) m :=
  (PState2.bind h hf).mono (Nat.zero_add m).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.lift {σ α : Type} {prog : StateT ℕ (PartyM (RoSpec hs C) C E RealSpec) α} {n : ℕ}
    (h : PState p prog n) :
    PState2 p (StateT.lift prog : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α) n :=
  fun s => by
    change PState p (prog >>= fun a => Pure.pure (a, s)) n
    simpa using PState.bind h fun a => PState.pure (p := p) (a, s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.counterLift {α : Type} {prog : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α}
    {n : ℕ} (h : PState p prog n) : PState2 p (counterLift prog) n :=
  fun s => PState.lift (h s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.get {σ : Type} :
    PState2 p (get : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) σ) 0 :=
  fun _ => PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.set {σ : Type} (s : σ) :
    PState2 p (set s : StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) PUnit) 0 :=
  fun _ => PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PState2.mapM {σ α β : Type} (f : α → StateT σ (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) β)
    (n : ℕ) (hf : ∀ a, PState2 p (f a) n) : ∀ xs : List α, PState2 p (xs.mapM f) (xs.length * n)
  | [] => by simpa using PState2.pure (p := p) (σ := σ) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (hf a).bind fun b => (PState2.mapM f n hf xs).bind fun bs => PState2.pure (p := p) (b :: bs)

end PState2

/-- A computation of a slot ceremony with no call in class `prssSetup`. -/
def Quiet2 (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α //
    PState2 (InClass prims .prssSetup) x 0}

/-- The computation of an element of `Quiet2`. -/
def quietVal2 {α : Type} (x : Quiet2 (E := E) prims α) :
    StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec)) α :=
  x.1

instance : Monad (Quiet2 (E := E) prims) where
  pure a := ⟨pure a, PState2.pure a⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, PState2.zero_bind x.2 fun a => (f a).2⟩

instance : LawfulMonad (Quiet2 (E := E) prims) := LawfulMonad.mk'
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

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree on the counter of the ceremonies make the calls of `p` of
`treeSetups tree` runs, when each hash call is a step with no call in class `prssSetup`. -/
theorem ceremonyOutput_pbound2 {p : (LocalSpec hs C).Domain → Prop}
    (hp : ∀ t, p t → InClass prims .prssSetup t)
    (H : Tsig.Hash C (Quiet2 (E := E) prims)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (StateT ℕ (PartyM (RoSpec hs C) C E RealSpec))
      (Option (List (List Bit)))) (R : ℕ)
    (hrun : ∀ jobs, PState2 p (run jobs) R) (held : HeldTop) (tree : Tree) :
    PState2 p (ceremonyOutput (Reduction.MapMonad.mapHash (quietVal2 prims) H) publicParam run
      held tree) (treeSetups tree * R) := by
  have hq : ∀ {α : Type} (x : Quiet2 (E := E) prims α), PState2 p (quietVal2 prims x) 0 :=
    fun x s c => PBound.of_class prims hp (x.2 s c)
  have hmap : ∀ {β : Type} (b : β),
      quietVal2 prims (pure b : Quiet2 (E := E) prims β) = pure b := fun _ => rfl
  have hbind : ∀ {β γ : Type} (x : Quiet2 (E := E) prims β) (g : β → Quiet2 (E := E) prims γ),
      quietVal2 prims (x >>= g) = quietVal2 prims x >>= fun b => quietVal2 prims (g b) :=
    fun _ _ => rfl
  cases tree with
  | top =>
    unfold ceremonyOutput
    refine PState2.bind_le (hrun topJobs) (m := 0) (fun out => ?_) (by simp [treeSetups])
    rcases out with _ | outputs
    · exact PState2.pure _
    dsimp only
    rw [← topOutputOf_map_monad (m := Quiet2 (E := E) prims) (quietVal2 prims) hmap hbind,
      map_eq_bind_pure_comp]
    refine PState2.zero_bind ?_ ?_
    · exact hq _
    · intro _
      exact PState2.pure _
  | bottom b =>
    unfold ceremonyOutput
    refine PState2.bind_le (hrun (bottomJobs b)) (m := R) (fun out => ?_)
        (by simp [treeSetups]; omega)
    rcases out with _ | outputs
    · exact (PState2.pure _).mono (Nat.zero_le _)
    dsimp only
    rw [← Reduction.MapMonad.treeRoot_map_monad (m := Quiet2 (E := E) prims) (quietVal2 prims)
      hmap hbind]
    refine PState2.zero_bind ?_ ?_
    · exact hq _
    intro root
    refine PState2.zero_bind ?_ ?_
    · exact hq (H.lanes _)
    intro base
    rw [show (Reduction.MapMonad.mapHash (quietVal2 prims) H).lanes =
      fun x => quietVal2 prims (H.lanes x) from rfl]
    rw [← findCodeword_map_monad (m := Quiet2 (E := E) prims) (quietVal2 prims) hmap hbind]
    refine PState2.zero_bind ?_ ?_
    · exact hq _
    intro found
    rcases found with _ | ⟨randomizer, x⟩
    · exact (PState2.pure _).mono (Nat.zero_le _)
    dsimp only
    refine PState2.bind_le (hrun _) (m := 0) (fun out => ?_) (by omega)
    rcases out with _ | values
    · exact PState2.pure _
    dsimp only
    rw [← heldPath_map_monad (m := Quiet2 (E := E) prims) (quietVal2 prims) hmap hbind]
    refine PState2.zero_bind ?_ ?_
    · exact hq _
    intro path
    rw [← layerRoot_map_monad (m := Quiet2 (E := E) prims) (quietVal2 prims) hmap hbind]
    refine PState2.zero_bind ?_ ?_
    · exact hq _
    intro topRoot
    split_ifs
    · exact PState2.pure _
    · exact PState2.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem slotQuiet_lanes (L : Array UInt64 → OracleComp (LocalSpec hs C) Hash.Keccak.Lanes4)
    (hL : ∀ x, NoCall (InClass prims .prssSetup) (L x)) (x : Array UInt64) :
    PState2 (InClass prims .prssSetup) (counterLift (StateT.lift (Dkg.localStep (L x)) :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _)) 0 :=
  PState2.counterLift (PState.of_class prims (fun _ h => h)
    (stateBound_liftLocal (E := E) prims _ (hL x)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem slotQuiet_prf (seed : Seed) (x : Tsig.Point) :
    PState2 (InClass prims .prssSetup) (counterLift (StateT.lift (Dkg.localStep
      (prims.hash.prf seed x)) : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _)) 0 := by
  have h : NoCall (InClass prims .prssSetup) (prims.hash.prf seed x) :=
    DigestBudgets.noCall_of_onlySign prims (c := .prssSetup) (by decide)
      ((GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).prf seed x).2)
  exact PState2.counterLift (PState.of_class prims (fun _ h => h)
    (stateBound_liftLocal (E := E) prims _ h))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem slotQuiet_mask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    PState2 (InClass prims .prssSetup) (counterLift (StateT.lift (Dkg.localStep
      (prims.hash.mask key x message J)) :
        StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _)) 0 := by
  have h : NoCall (InClass prims .prssSetup) (prims.hash.mask key x message J) :=
    DigestBudgets.noCall_of_onlySign prims (c := .prssSetup) (by decide)
      ((GameCount.onlySign_iff prims _).2 ((GameCount.onlyHash prims).mask key x message J).2)
  exact PState2.counterLift (PState.of_class prims (fun _ h => h)
    (stateBound_liftLocal (E := E) prims _ h))

/-- The hash calls of a slot ceremony with the lanes hash `signLanes`, as computations with no
call in class `prssSetup`. -/
def slotQuietHash (L : Array UInt64 → OracleComp (LocalSpec hs C) Hash.Keccak.Lanes4)
    (hL : ∀ x, NoCall (InClass prims .prssSetup) (L x)) : Tsig.Hash C (Quiet2 (E := E) prims) where
  lanes x := ⟨_, slotQuiet_lanes prims L hL x⟩
  prf seed x := ⟨_, slotQuiet_prf prims seed x⟩
  mask key x message J := ⟨_, slotQuiet_mask prims key x message J⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The lanes calls of `slotQuietHash` agree with those of `slotHash` on the arrays of the
scheme. -/
theorem slotHash_lanesAgree [Field E] [Algebra Bit E]
    (L : Array UInt64 → OracleComp (LocalSpec hs C) Hash.Keccak.Lanes4)
    (hL : ∀ x, NoCall (InClass prims .prssSetup) (L x))
    (hLA : LanesAgree prims.hash.toHash.lanes L) :
    LanesAgree (slotHash (E := E) prims).lanes
      (Reduction.MapMonad.mapHash (quietVal2 prims) (slotQuietHash (E := E) prims L hL)).lanes := by
  intro a b c d rest hd
  change counterLift (StateT.lift (Dkg.localStep (L _))) =
    counterLift (StateT.lift (Dkg.localStep (prims.hash.lanes _)))
  rw [hLA a b c d rest hd]

end Operator

/-! ## The calls of the class of the programs of one operator in a run -/

section Trees

open SetupBudgets DigestBudgets

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Algebra Bit E]
  (K : Constants C E) (circuits : Circuits) (settings : Settings)

attribute [local instance] inhabitedField

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony of a slot makes the calls of the class `prssSetup` of its PRSS setup, for each
choice of fresh keys. -/
theorem slotCeremony_classBound (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C))
    (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    PState2 (InClass prims .prssSetup) (slotCeremony prims K circuits settings D fresh i keys jobs)
      (4 * C.n + termCount C) := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  unfold slotCeremony
  refine PState2.bind_le (n := 0) (PState2.lift (PState.of_class prims hp StateBound.get))
    (fun c => ?_) (Nat.zero_add _).le
  refine PState2.bind_le (n := 0) (PState2.lift (PState.of_class prims hp (StateBound.set _)))
    (fun _ => ?_) (Nat.zero_add _).le
  refine PState2.bind_le (PState2.lift (PState.lift (prssSetup_classBound prims i))) (m := 0)
    (fun prss => ?_) (by omega)
  unfold batched
  refine PState2.bind_le (m := 0) ((PState2.mapM _ 0 (fun batch => ?_) _).mono (by simp))
    (fun _ => PState2.pure _) (Nat.add_zero _).le
  refine PState2.bind_le (n := 0) PState2.get (fun lk => ?_) (Nat.zero_add _).le
  rcases lk with ⟨label, k⟩
  refine PState2.bind_le (n := 0) (PState2.lift (PState.lift (PBound.of_class prims hp
    ((ClassBound.mapM _ 0 (fun job => ?_) _).mono (by simp))))) (fun inputs => ?_)
    (Nat.zero_add _).le
  · have h := inputShares_bound (E := E) prims
      ⟨i, keys, ((fresh c).map (prssOverlay D i prss)).getD prss⟩ (c := .prssSetup) (by decide) job
    simp only [signHash, inputShares_withLanes] at h
    exact h
  refine PState2.bind_le (n := 0) (PState2.lift (PState.lift (PBound.of_class prims hp ?_)))
    (fun r => ?_) (Nat.zero_add _).le
  · have h := runJobs_bound prims K ⟨i, keys, ((fresh c).map (prssOverlay D i prss)).getD prss⟩
      (c := .prssSetup) (by decide) (by decide) settings.mode
      (jobs := batch.map (circuits keys.publicParam ·.kind)) inputs ⟨fun _ => [], label, k⟩
    simp only [realRunBuildingBlocks_withLanes] at h
    exact h.mono (by simp [digestCost, copyCost])
  rcases r with ⟨outputs, state⟩
  exact PState2.bind_le (n := 0) (PState2.set _) (fun _ => PState2.pure _) (Nat.zero_add _).le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree at one operator make the calls of the class `prssSetup` of
`treeSetups tree` PRSS setups, for each choice of fresh keys. -/
theorem slotTree_classBound (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (keys : Tsig.Keys C) (held : HeldTop) (tree : Tree) :
    PBound (InClass prims .prssSetup) (slotTree prims K circuits settings D fresh i keys held tree)
      (treeSetups tree * (4 * C.n + termCount C)) := by
  have hc : HashClass.prssSetup ≠ .signing := by decide
  have hL : ∀ x, NoCall (InClass prims .prssSetup) (GameCount.signLanes prims x) :=
    fun x => noCall_of_onlySign prims hc (GameCount.onlySign_signLanes prims x)
  have hrun := ceremonyOutput_pbound2 prims (fun _ h => h)
    (slotQuietHash prims (GameCount.signLanes prims) hL) keys.publicParam
    (slotCeremony prims K circuits settings D fresh i keys) _
    (fun jobs => slotCeremony_classBound prims K circuits settings D fresh i keys jobs) held tree
    (0, 0) 0
  unfold slotTree
  rw [← ceremonyOutput_withLanes (slotHash_lanesAgree prims (GameCount.signLanes prims) hL
    (GameCount.lanesAgree_signLanes prims))]
  refine (PBound.bind (m := 0) ?_ fun out => ?_).mono (Nat.add_zero _).le
  · simp only [StateT.run'_eq, StateT.run_map]
    exact PBound.map _ (PBound.map _ hrun)
  · rcases out with _ | output
    · exact isQueryBoundP_pure _ _ _
    · exact PBound.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of `tree` makes the calls of the class `prssSetup` of
`treeSetups tree` PRSS setups, for each choice of fresh keys. -/
theorem slotProgram_classBound (D : C.Coalition) (fresh : ℕ → Option (FreshKeys C)) (i : C.Party)
    (operator : OperatorState C) (tree : Tree) :
    PBound (InClass prims .prssSetup) (slotProgram prims K circuits settings D fresh i operator tree)
      (treeSetups tree * (4 * C.n + termCount C)) := by
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [slotProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [slotProgram, hk]
      exact slotTree_classBound prims K circuits settings D fresh i keys _ _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [slotProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [slotProgram, hk]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [slotProgram, hk, ht]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    · simp only [slotProgram, hk, ht]
      exact slotTree_classBound prims K circuits settings D fresh i keys _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a top run after its PRSS setup makes no call of the class
`prssSetup`. -/
theorem topAfterSetup_classBound (i : C.Party) (keys : Tsig.Keys C) (prss : PrssKeys C) :
    PBound (InClass prims .prssSetup) (topAfterSetup prims K circuits settings i keys prss) 0 := by
  have hp : ∀ t, InClass prims .prssSetup t → InClass prims .prssSetup t := fun _ h => h
  have hc : HashClass.prssSetup ≠ .signing := by decide
  have hL : ∀ x, NoCall (InClass prims .prssSetup) (GameCount.signLanes prims x) :=
    fun x => noCall_of_onlySign prims hc (GameCount.onlySign_signLanes prims x)
  unfold topAfterSetup
  dsimp only
  rw [← ceremonyOutput_withLanes ((GameCount.lanesAgree_signLanes prims).ceremonyHash
    (E := E) (G := RealSpec))]
  refine (PBound.bind (m := 0) ?_ fun out => ?_).mono le_rfl
  · simp only [StateT.run'_eq]
    refine PBound.map _ ?_
    refine (ceremonyOutput_pbound prims (GameCount.signLanes prims) hp hL keys.publicParam _ 0
      (fun jobs => PState.of_class prims hp ?_) emptyHeld .top (0, 0)).mono
        (by simp [treeSetups])
    unfold batched
    refine StateBound.bind_zero' prims ((StateBound.mapM _ 0 (fun batch => ?_) _).mono
      (by simp)) fun _ => StateBound.pure _
    refine StateBound.zero_bind prims StateBound.get fun lk => ?_
    rcases lk with ⟨label, k⟩
    refine StateBound.zero_bind prims (StateBound.lift_zero prims ((ClassBound.mapM _ 0
      (fun job => ?_) _).mono (by simp))) fun inputs => ?_
    · have h := inputShares_bound (E := E) prims ⟨i, keys, prss⟩ (c := .prssSetup) (by decide) job
      simp only [signHash, inputShares_withLanes] at h
      exact h
    have h := fun s => runJobs_bound prims K ⟨i, keys, prss⟩ (c := .prssSetup) (by decide)
      (by decide) settings.mode (jobs := batch.map (circuits keys.publicParam ·.kind)) inputs s
    simp only [realRunBuildingBlocks_withLanes] at h
    refine StateBound.bind_zero' prims (StateBound.lift ((h _).mono
      (by simp [digestCost, copyCost]))) fun r => ?_
    rcases r with ⟨outputs, state⟩
    exact StateBound.bind_zero prims (StateBound.set _) fun _ => StateBound.pure _
  · rcases out with _ | output
    · exact isQueryBoundP_pure _ _ _
    · exact PBound.pure _

end Trees

/-! ## The calls of the class in the parts of the hybrid game -/

section Game

open SetupBudgets DigestBudgets FirstCounts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Private coins on the free copy add no cell of a class. -/
theorem free_prob_adds (c : HashClass) {α : Type} (pc : ProbComp α) :
    IsQueryBoundP (worldRoles.honest (liftComp pc (LocalSpec hs C))) (Adds prims c) 0 := by
  rw [worldRoles_honest]
  induction pc using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    have e : free (liftComp (liftM (unifSpec.query n) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl n))) :
          OracleComp (WorldSpec (RoSpec hs C)) _) >>= fun u =>
          free (liftComp (k u) (LocalSpec hs C)) := by
      rw [liftComp_bind, ThresholdLeanXmss.Dkg.free_bind]
      rfl
    rw [e]
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl fun h => h, fun u => by
      simpa using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation of the adversary with `n` calls of the class makes `n` calls of `Adds`. -/
theorem adversary_adds {β : Type} (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa (InClass prims .prssSetup) n) :
    IsQueryBoundP (worldRoles.adversary oa) (Adds prims .prssSetup) n :=
  (isQueryBoundP_add (fun _ => adds_or prims .prssSetup) _ _ _
    (ownAdds_adversary prims .prssSetup _ _ h)
    (honestIn_adversary prims .prssSetup oa)).mono (by omega)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase on the network with an adversary of `step` calls of the class in each round and honest
programs of `R` calls each makes at most `fuel step + n R` calls of `Adds`. -/
theorem phase_adds {α : Type} (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (fuel : ℕ) (st : net.State) (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α) (R : ℕ)
    (hp : ∀ i, PBound (InClass prims .prssSetup) (program i) R) :
    IsQueryBoundP (executePhase worldRoles D net fuel st program) (Adds prims .prssSetup)
      (fuel * step + C.n * R) := by
  have honest := DigestBudgets.executePhase_bound prims .prssSetup D net fuel st program
    (fun _ => R) fun j _ => hp j
  refine isQueryBoundP_add (fun _ => adds_or prims .prssSetup) _ _ _
    (ownAdds_executePhase prims .prssSetup D net step hround fuel st program)
    (honest.mono (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The monitor adds no cell of the class. -/
theorem wrongOutput_adds (D : C.Coalition) (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree)
    (outputs : C.Party → Option TreeOutput) :
    IsQueryBoundP (worldRoles.honest (wrongOutput prims.hash.toHash D keys tree outputs))
      (Adds prims .prssSetup) 0 :=
  (GameCount.bound_iff _ _ _).1 (bound_of_noCall (GameCount.wrongOutput_noCall prims D
    (Adds prims .prssSetup) (fun _ ht => monitorCall_not_adds prims (by decide) ht) keys tree
      outputs))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The win test calls `H` only off the setup cells. -/
theorem onlySign_checkHeld {σ : Type} (D : C.Coalition) (s : RealState C σ)
    (publicKey : PublicKey) (forgery : Tsig.Forgery) :
    GameCount.OnlySign prims (checkHeld prims.hash.toHash D s publicKey forgery) := by
  have hL := GameCount.lanesAgree_signLanes prims
  rw [GameCount.onlySign_iff, ← checkHeld_withLanes hL, ← GameCount.mapHash_onlyHash,
    ← checkHeld_map_monad (m := GameCount.Only (spec := LocalSpec hs C)
      (GameCount.LocalSignCall prims)) GameCount.onlyVal (fun _ => rfl) (fun _ _ => rfl)]
  exact GameCount.allQueries_onlyVal _

variable [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One run of `tree` in hybrid `j` from each state, with its vote, makes at most
`(treeFuel + 1) step + treeSetups tree setupClassCalls` calls of `Adds`. -/
theorem fixedTreeRun_adds (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (tree : Tree) (s : RealState C net.State) :
    IsQueryBoundP ((fixedTreeRun prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D net tree).run s)
      (Adds prims .prssSetup)
        ((treeFuel circuits settings + 1) * step + treeSetups tree * setupClassCalls C) := by
  unfold fixedTreeRun
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_assoc,
    StateT.run_set]
  refine (isQueryBoundP_bind (n := 0) (free_prob_adds prims _ _) fun fresh _ => ?_).mono
    (Nat.zero_add _).le
  refine (isQueryBoundP_bind (phase_adds prims D net step hround _ _ _ _
    fun i => slotProgram_classBound prims K circuits settings D _ i _ tree) (m := step)
      fun r _ => ?_).mono ?_
  · refine (isQueryBoundP_bind (n := 0) (m := step) (wrongOutput_adds prims D _ tree r.2)
      fun b _ => ?_).mono (Nat.zero_add _).le
    refine (isQueryBoundP_bind (n := step) (m := 0) (voteRound_adds prims .prssSetup (by decide) D
      net step hround _ _ fun j q hq => ?_) fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl
    obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
    exact isVote_treeVote prims tree o q ho
  · simp only [setupClassCalls]
    nlinarith

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- At most `count` runs of `tree` make at most `count` times the cost of one run. -/
theorem fixedTreeRuns_adds (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (tree : Tree) :
    ∀ count (s : RealState C net.State),
      IsQueryBoundP ((fixedTreeRuns prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net tree count).run s)
        (Adds prims .prssSetup)
        (count * ((treeFuel circuits settings + 1) * step + treeSetups tree * setupClassCalls C))
  | 0, s => isQueryBoundP_pure _ _ _
  | count + 1, s => by
    unfold fixedTreeRuns
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rw [StateT.run_bind]
      exact (isQueryBoundP_bind (fixedTreeRun_adds prims K circuits settings runLimit j D net step
        hround tree s) fun r _ => fixedTreeRuns_adds j D net step hround tree count r.2).mono
          (by rw [Nat.succ_mul count]; omega)
    · exact isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The first `count` top runs of the prefix make at most `count` times the cost of one top
run. -/
theorem topLoop_adds (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step) :
    ∀ count (s : RealState C net.State),
      IsQueryBoundP ((topLoop prims K circuits settings runLimit j D net count).run s)
        (Adds prims .prssSetup)
        (count * ((treeFuel circuits settings + 1) * step + setupClassCalls C))
  | 0, s => isQueryBoundP_pure _ _ _
  | count + 1, s => by
    unfold topLoop
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rw [StateT.run_bind]
      have h := fixedTreeRun_adds prims K circuits settings runLimit j D net step hround .top s
      simp only [treeSetups, one_mul] at h
      exact (isQueryBoundP_bind h fun r _ => topLoop_adds j D net step hround count r.2).mono
        (by rw [Nat.succ_mul count]; omega)
    · exact isQueryBoundP_pure _ _ _

end Game

/-! ## The calls of the class in the signing phase -/

section Signing

open SetupBudgets DigestBudgets FirstCounts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The cost of one run of each tree in the signing phase. The signing phase runs no top tree. -/
def bottomCost (step : ℕ) : Tree → ℕ
  | .top => 0
  | .bottom _ => (treeFuel circuits settings + 1) * step + 2 * setupClassCalls C

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A call of `forge` to the local oracles costs one call of `Adds` when it is in the class. -/
theorem forger_step {σ : Type} (Φ : RealState C σ → ℕ) (t : (unifSpec + RoSpec hs C).Domain)
    (s : RealState C σ) :
    ∃ d, d ≤ Φ s + (if LiftedForgeIn prims .prssSetup (σ := σ) (.inl t) then 1 else 0) ∧
      IsQueryBoundP ((StateT.lift (worldRoles.adversary (OracleComp.lift
        (OracleSpec.query (spec := LocalSpec hs C) t))) : WorldM hs C σ _).run s)
        (Adds prims .prssSetup) d ∧
      ∀ r ∈ support ((StateT.lift (worldRoles.adversary (OracleComp.lift
          (OracleSpec.query (spec := LocalSpec hs C) t))) : WorldM hs C σ _).run s),
        Φ r.2 + d ≤ Φ s + (if LiftedForgeIn prims .prssSetup (σ := σ) (.inl t) then 1 else 0) := by
  have hq : IsQueryBoundP (liftM ((WorldSpec (RoSpec hs C)).query (.inl (.inl t))) :
      OracleComp (WorldSpec (RoSpec hs C)) _) (Adds prims .prssSetup)
      (if LiftedForgeIn prims .prssSetup (σ := σ) (.inl t) then 1 else 0) :=
    (isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp only [show LiftedForgeIn prims .prssSetup (σ := σ) (.inl t) from h, ↓reduceIte,
        Nat.one_pos]
  refine ⟨_, Nat.le_add_left _ _, ?_, fun r hr => ?_⟩
  · rw [StateT.run_lift]
    refine (isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl
    rw [adversary_query]
    exact hq
  · rw [StateT.run_lift] at hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact le_rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A signing request adds no cell of the class and keeps the runs. -/
theorem signRequest_quiet {σ : Type} (D : C.Coalition) (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) (s : RealState C σ) :
    IsQueryBoundP ((signRequest worldRoles prims.hash D i leafIndex request :
        WorldM hs C σ _).run s) (Adds prims .prssSetup) 0 ∧
      ∀ r ∈ support ((signRequest worldRoles prims.hash D i leafIndex request :
        WorldM hs C σ _).run s), r.2.runs = s.runs := by
  unfold signRequest
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_get, StateT.run_lift,
    StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
  refine ⟨isQueryBoundP_bind (n := 0) (m := 0) (signQuiet prims (by decide) D _ _ _)
    fun _ _ => isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The rest of a request of bottom tree `b` after its run adds no cell of the class and keeps the
state. -/
theorem requestRest_adds {σ : Type} (D : C.Coalition) (b : Fin (2 ^ LAYER_HEIGHT))
    (s : RealState C σ) :
    IsQueryBoundP ((do
        let s ← get
        match heldBottom D s.operators b with
        | some tree => do
            let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
              (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))))
            pure (some (tree, opened))
        | none => pure none : WorldM hs C σ (Option (Tsig.BottomTree × Digest))).run s)
      (Adds prims .prssSetup) 0 ∧
      ∀ r ∈ support ((do
        let s ← get
        match heldBottom D s.operators b with
        | some tree => do
            let opened ← StateT.lift (worldRoles.honest (Tsig.F prims.hash.toHash
              (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b))))
            pure (some (tree, opened))
        | none => pure none : WorldM hs C σ (Option (Tsig.BottomTree × Digest))).run s),
        r.2 = s := by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · have hb := free_noAdds prims (c := .prssSetup) (by decide) (onlySign_F prims
      (gameSeeds D fun i => (s.operators i).keys) (.randomizer .top (topKey b)))
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, StateT.run_pure, pure_bind,
      worldRoles_honest]
    refine ⟨isQueryBoundP_bind (n := 0) (m := 0) hb fun _ _ => isQueryBoundP_pure _ _ _,
      fun r hr => ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · refine ⟨isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A request of bottom tree `b` from a state `s` makes at most `d` calls of `Adds` and takes `d`
from the budget of the runs that remain. -/
theorem fixedTreeRequest_step (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C net.State) :
    ∃ d, d ≤ remaining runLimit (bottomCost (C := C) circuits settings step) s.runs + 0 ∧
      IsQueryBoundP ((fixedTreeRequest prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net b).run s) (Adds prims .prssSetup) d ∧
      ∀ r ∈ support ((fixedTreeRequest prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net b).run s),
        remaining runLimit (bottomCost (C := C) circuits settings step) r.2.runs + d ≤
          remaining runLimit (bottomCost (C := C) circuits settings step) s.runs + 0 := by
  unfold fixedTreeRequest
  rw [StateT.run_bind]
  by_cases hm : mayRun runLimit D s (.bottom b)
  · have hupdate := remaining_update runLimit (bottomCost (C := C) circuits settings step) s.runs
      (.bottom b) (mayRun_lt runLimit hm)
    refine ⟨bottomCost circuits settings step (.bottom b), by omega, ?_, ?_⟩
    · have hrun := fixedTreeRun_adds prims K circuits settings runLimit j D net step hround
        (.bottom b) s
      simp only [treeSetups] at hrun
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte]
      rw [bind_assoc]
      refine (isQueryBoundP_bind hrun (m := 0) fun r _ => ?_).mono (by simp [bottomCost])
      simp only [StateT.run_pure, pure_bind]
      exact (requestRest_adds prims D b r.2).1
    · intro r hr
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        bind_assoc, StateT.run_pure, mem_support_bind_iff] at hr
      obtain ⟨x, hx, hy⟩ := hr
      rw [(requestRest_adds prims D b x.2).2 r hy,
        fixedTreeRun_runs prims K circuits settings runLimit j D net _ s x hx]
      omega
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        StateT.run_pure]
      exact (requestRest_adds prims D b s).1
    · intro r hr
      simp only [fixedTreeRuns, StateT.run_bind, StateT.run_get, pure_bind, hm, ↓reduceIte,
        StateT.run_pure] at hr
      rw [(requestRest_adds prims D b s).2 r hr]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A request of the forger to the operators in hybrid `j` from a state `s` makes at most `d` calls
of `Adds` and takes `d` from the budget of the runs that remain. -/
theorem fixedOracles_step (j : ℕ) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (step : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (net.round st sent) (InClass prims .prssSetup) step)
    (q : Tsig.Request C) (s : RealState C net.State) :
    ∃ d, d ≤ remaining runLimit (bottomCost (C := C) circuits settings step) s.runs + 0 ∧
      IsQueryBoundP ((fixedOracles prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net q).run s) (Adds prims .prssSetup) d ∧
      ∀ r ∈ support ((fixedOracles prims K circuits settings runLimit j
          (wrongOutput prims.hash.toHash D) D net q).run s),
        remaining runLimit (bottomCost (C := C) circuits settings step) r.2.runs + d ≤
          remaining runLimit (bottomCost (C := C) circuits settings step) s.runs + 0 := by
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
    simp only [fixedOracles] at hr
    rw [hr]
  · exact fixedTreeRequest_step prims K circuits settings runLimit j D net step hround b s
  · obtain ⟨hb, hs⟩ := signRequest_quiet prims D i e (.round1 i J e message) s
    exact ⟨0, Nat.zero_le _, hb, fun r hr => by simp only [hs r hr]; omega⟩
  · obtain ⟨hb, hs⟩ := signRequest_quiet prims D i e (.round2 i J e message parts) s
    exact ⟨0, Nat.zero_le _, hb, fun r hr => by simp only [hs r hr]; omega⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing phase in hybrid `j` from a state `s` makes at most `forge` calls of `Adds` for
the calls of `forge` and the budget of the runs of the bottom trees that remain. -/
theorem fixedSigning_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge)
    (s : RealState C A.net.State) :
    IsQueryBoundP ((fixedSigning prims K circuits settings runLimit j
        (wrongOutput prims.hash.toHash D) D A).run s) (Adds prims .prssSetup)
      (forge + remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) := by
  unfold fixedSigning
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact isQueryBoundP_pure _ _ _
  · rw [StateT.run_bind]
    refine (isQueryBoundP_bind (m := 0) ((simulateQ_pot _ (LiftedForgeIn prims .prssSetup)
      (Adds prims .prssSetup) (fun s : RealState C A.net.State =>
        remaining runLimit (bottomCost (C := C) circuits settings step) s.runs) 1 ?_ _ forge
          (hforge _) s)) fun p _ => ?_).mono (by omega)
    · intro t s'
      rcases t with t | q | q
      · simp only [fixedForgeImpl]
        rw [show (liftM ((unifSpec + RoSpec hs C).query t) : OracleComp (LocalSpec hs C) _) =
          OracleComp.lift (OracleSpec.query t) from rfl]
        exact forger_step prims (fun s => remaining runLimit
          (bottomCost (C := C) circuits settings step) s.runs) t s'
      · simp only [LiftedForgeIn, ↓reduceIte, fixedForgeImpl]
        exact fixedOracles_step prims K circuits settings runLimit j D A.net step hround q s'
      · simp only [LiftedForgeIn, ↓reduceIte]
        rcases q with _ | state
        · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
          change r ∈ support (pure (s'.adversary, s') :
            OracleComp (WorldSpec (RoSpec hs C)) _) at hr
          obtain rfl : r = (s'.adversary, s') := hr
          exact le_rfl
        · refine ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ _, fun r hr => ?_⟩
          change r ∈ support (pure (PUnit.unit, { s' with adversary := state }) :
            OracleComp (WorldSpec (RoSpec hs C)) _) at hr
          obtain rfl : r = (PUnit.unit, { s' with adversary := state }) := hr
          exact le_rfl
    · simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, worldRoles_honest]
      exact isQueryBoundP_bind (n := 0) (m := 0) (free_noAdds prims (c := .prssSetup) (by decide)
        (onlySign_checkHeld prims D _ _ _)) fun _ _ => isQueryBoundP_pure _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The budget of the runs of the bottom trees that remain is at most `runLimit` runs of each
bottom tree. -/
theorem remaining_bottom_le (step : ℕ) (runs : Tree → ℕ) :
    remaining runLimit (bottomCost (C := C) circuits settings step) runs ≤
      runLimit * 2 ^ LAYER_HEIGHT *
        ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) := by
  unfold remaining
  simp only [bottomCost, Nat.mul_zero, Nat.zero_add]
  calc ∑ b : Fin (2 ^ LAYER_HEIGHT), (runLimit - runs (.bottom b)) *
        ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)
      ≤ ∑ _b : Fin (2 ^ LAYER_HEIGHT), runLimit *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) :=
        Finset.sum_le_sum fun b _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = runLimit * 2 ^ LAYER_HEIGHT *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The game after top run `j` makes at most the cost of the later top runs, the calls of `forge`
and `runLimit` runs of each bottom tree. -/
theorem topRest_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge)
    (s : RealState C A.net.State) :
    IsQueryBoundP (topRest prims K circuits settings runLimit j D A s) (Adds prims .prssSetup)
      ((runLimit - (j + 1)) * ((treeFuel circuits settings + 1) * step + setupClassCalls C) +
        (forge + runLimit * 2 ^ LAYER_HEIGHT *
          ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C))) := by
  unfold topRest
  rw [isQueryBoundP_map_iff, StateT.run_bind]
  have hruns := fixedTreeRuns_adds prims K circuits settings runLimit (j + 1) D A.net step hround
    .top (runLimit - (j + 1)) s
  simp only [treeSetups, one_mul] at hruns
  exact isQueryBoundP_bind hruns fun p _ =>
    (fixedSigning_adds prims K circuits settings runLimit (j + 1) D A step forge hround hforge
      p.2).mono (Nat.add_le_add_left (remaining_bottom_le circuits settings runLimit step _) _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of a live top run `j` after its setup, with its vote, and the game after it. -/
theorem topLiveRest_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge)
    (s : RealState C A.net.State) (r : A.net.State × (C.Party → Option (Tsig.Keys C))) :
    IsQueryBoundP (topLiveRest prims K circuits settings runLimit j D A s r)
      (Adds prims .prssSetup)
      ((treeFuel circuits settings - setupRounds) * step + C.n * 0 + step +
        ((runLimit - (j + 1)) * ((treeFuel circuits settings + 1) * step + setupClassCalls C) +
          (forge + runLimit * 2 ^ LAYER_HEIGHT *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)))) := by
  unfold topLiveRest
  refine (isQueryBoundP_bind (phase_adds prims D A.net step hround _ _ _ 0 fun i => ?_)
    fun p _ => ?_).mono (Nat.add_assoc _ _ _).ge
  · split
    · exact topAfterSetup_classBound prims K circuits settings _ _ _
    · exact isQueryBoundP_pure _ _ _
  · obtain ⟨state, outputs⟩ := p
    refine (isQueryBoundP_bind (n := 0) (wrongOutput_adds prims D _ .top outputs)
      fun b _ => ?_).mono (Nat.zero_add _).le
    refine isQueryBoundP_bind (voteRound_adds prims .prssSetup (by decide) D A.net step hround _ _
      fun j q hq => ?_) fun _ _ =>
        topRest_adds prims K circuits settings runLimit j D A step forge hround hforge _
    obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 hq
    exact isVote_treeVote prims .top o q ho

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The rest of the game at a dead or an absent top slot `j`. -/
theorem topSkipRest_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (step forge : ℕ)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step)
    (hforge : ∀ out, IsQueryBoundP (A.forge out) (LiftedForgeIn prims .prssSetup) forge)
    (s : RealState C A.net.State) (runJ : Bool) :
    IsQueryBoundP (topSkipRest prims K circuits settings runLimit j D A s runJ)
      (Adds prims .prssSetup)
      (((treeFuel circuits settings + 1) * step + setupClassCalls C) +
        ((runLimit - (j + 1)) * ((treeFuel circuits settings + 1) * step + setupClassCalls C) +
          (forge + runLimit * 2 ^ LAYER_HEIGHT *
            ((treeFuel circuits settings + 1) * step + 2 * setupClassCalls C)))) := by
  unfold topSkipRest
  split
  · have hrun := fixedTreeRun_adds prims K circuits settings runLimit (j + 1) D A.net step hround
      .top s
    simp only [treeSetups, one_mul] at hrun
    exact isQueryBoundP_bind hrun fun p _ =>
      topRest_adds prims K circuits settings runLimit j D A step forge hround hforge _
  · rw [isQueryBoundP_map_iff]
    exact (fixedSigning_adds prims K circuits settings runLimit (j + 1) D A step forge hround
      hforge s).mono ((Nat.add_le_add_left (remaining_bottom_le (C := C) circuits settings
        runLimit step s.runs) forge).trans (by omega))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The prefix of hybrid `j` up to top slot `j`. -/
theorem topPrefix_adds (j : ℕ) (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (start step : ℕ)
    (hstart : IsQueryBoundP A.net.start (InClass prims .prssSetup) start)
    (hround : ∀ st sent, IsQueryBoundP (A.net.round st sent) (InClass prims .prssSetup) step) :
    IsQueryBoundP (topPrefix prims K circuits settings runLimit j D A) (Adds prims .prssSetup)
      (start + ((setupRounds * step + C.n * 0) + (step + (j *
        ((treeFuel circuits settings + 1) * step + setupClassCalls C) + 0)))) := by
  unfold topPrefix
  refine isQueryBoundP_bind (adversary_adds prims _ _ hstart) fun st _ => ?_
  refine isQueryBoundP_bind (phase_adds prims D A.net step hround _ _ _ 0 fun i =>
    seedGen_bound prims (c := .prssSetup) (by decide) i) fun p _ => ?_
  obtain ⟨state, keys⟩ := p
  refine isQueryBoundP_bind (voteRound_adds prims .prssSetup (by decide) D A.net step hround _ _
    fun j q hq => ?_) fun v _ => ?_
  · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact isVote_voteSeed prims _
  obtain ⟨state, ok⟩ := v
  refine isQueryBoundP_bind (topLoop_adds prims K circuits settings runLimit j D A.net step hround
    j _) fun q _ => ?_
  obtain ⟨ran, s⟩ := q
  dsimp only
  split_ifs <;> exact isQueryBoundP_pure _ _ _

end Signing

/-! ## The leaf -/

section Leaf

open FirstCounts

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E]
  [Algebra Bit E] in
/-- The arithmetic of the distinguisher at a live and at a skipped slot. -/
theorem topDistinguisher_arith (j a h F step forge X : ℕ) (hj : j < runLimit)
    (ha : a ≤ F * step + h) :
    a + ((runLimit - (j + 1)) * (F * step + h) + (forge + X)) ≤
      (runLimit - j) * (F * step + h) + forge + X := by
  obtain ⟨m, rfl⟩ : ∃ m, runLimit = j + 1 + m := ⟨runLimit - (j + 1), by omega⟩
  have e1 : j + 1 + m - (j + 1) = m := by omega
  have e2 : j + 1 + m - j = m + 1 := by omega
  rw [e1, e2]
  nlinarith

omit [Fintype E] [DecidableEq E] in
/-- `TopSlotPartCosts`. The start, each round and the distinguisher of the reduction of a top
slot stay within their budgets in the class `prssSetup`. -/
theorem topSlotPartCosts : TopSlotPartCosts prims K circuits settings runLimit := by
  intro D A start step forge hs hr hf j hj
  have hs' : IsQueryBoundP A.liftStreams.net.start (InClass prims .prssSetup) start :=
    isQueryBoundP_liftStreams_inClass prims .prssSetup _ _ hs
  have hr' : ∀ st sent, IsQueryBoundP (A.liftStreams.net.round st sent)
      (InClass prims .prssSetup) step := fun st sent =>
    isQueryBoundP_liftStreams_inClass prims .prssSetup _ _ (hr st sent)
  have hf' : ∀ out, IsQueryBoundP (A.liftStreams.forge out) (LiftedForgeIn prims .prssSetup)
      forge := fun out => isQueryBoundP_forge_liftStreams prims .prssSetup A out forge (hf out)
  refine ⟨?_, fun st sent => ?_, fun r => ?_⟩
  · simp only [topReduction]
    rw [isQueryBoundP_map_iff]
    refine slotHandler_bound prims D _ _ ((topPrefix_adds prims K circuits settings runLimit j D
      A.liftStreams start step hs' hr').mono (le_of_eq ?_)) _
    simp only [setupRounds]
    ring
  · rcases st with ⟨priv, place⟩
    cases place with
    | live s =>
      simp only [topReduction]
      rw [isQueryBoundP_map_iff]
      exact slotHandler_bound prims D _ _ (adversary_adds prims _ _ (hr' _ _)) _
    | skip s runJ => exact isQueryBoundP_pure _ _ _
  · rcases r with ⟨⟨priv, place⟩, out⟩
    unfold topDistinguisher
    rw [isQueryBoundP_map_iff]
    refine slotHandler_bound prims D _ _ ?_ _
    cases place with
    | live s =>
      exact (topLiveRest_adds prims K circuits settings runLimit j D A.liftStreams step forge hr'
        hf' s _).mono (topDistinguisher_arith runLimit j _ (setupClassCalls C)
          (treeFuel circuits settings + 1) step forge _ hj (by
            rw [Nat.mul_zero, Nat.add_zero, Nat.add_one_mul]
            exact Nat.le_add_right_of_le (Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)))
    | skip s runJ =>
      exact (topSkipRest_adds prims K circuits settings runLimit j D A.liftStreams step forge hr'
        hf' s runJ).mono (topDistinguisher_arith runLimit j _ _ _ _ _ _ hj le_rfl)

end Leaf

end ThresholdLeanXmssSecurity.DkgCorrectnessProof.UsedHit

end

end
