module

public import ThresholdLeanXmssDkg.Proofs.Completeness.TopRuns
public import ThresholdLeanXmssDkg.Proofs.Trees.Tree

/-!
# The start cache of the tree runs

The honest seed generation makes no query at a coin cell, so it ends in a cache with
`StartInvariant` (`seedGenEnd`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

section SeedGenEnd

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} (prims : Primitives hs C)

/-! ## Programs with no coin query -/

/-- A query of the local oracles that is no coin key and no expansion. -/
def LocalSafe : (LocalSpec hs C).Domain → Prop
  | .inl _ => True
  | .inr (.inl q) => ¬ IsCoin prims q
  | .inr (.inr _) => True

/-- A query of the program of an operator whose local part is `LocalSafe`. -/
def PartySafe {κ : Type} {G : OracleSpec κ} : (PartySpec (RoSpec hs C) C E G).Domain → Prop
  | .inl (.inl t) => LocalSafe prims t
  | _ => True

/-- A program of an operator that makes no coin query on any path. -/
def SafeProg {κ : Type} {G : OracleSpec κ} {α : Type}
    (p : OracleComp (PartySpec (RoSpec hs C) C E G) α) : Prop :=
  AllQueriesSatisfy p (PartySafe (E := E) (G := G) prims)

/-- A step whose continuation makes no coin query on any path. -/
def StepSafe {κ : Type} {G : OracleSpec κ} {α : Type} : Step (RoSpec hs C) C E G α → Prop
  | .done _ => True
  | .wait _ k => ∀ m, SafeProg prims (k m)
  | .call _ k => ∀ r, SafeProg prims (k r)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- The honest seed generation from the empty cache ends in a cache with `StartInvariant`. -/
def SeedGenEnd : Prop :=
  ∀ z ∈ support ((simulateQ prims.localAnswer (seedGenLocal (E := E) prims.hash)).run ∅),
    StartInvariant prims z.2

/-- A local query that is no coin query keeps `StartInvariant`. -/
theorem localAnswer_startInvariant (t : (LocalSpec hs C).Domain) (ht : LocalSafe prims t)
    (s : hs.QueryCache) (hst : StartInvariant prims s)
    (z : (LocalSpec hs C).Range t × hs.QueryCache)
    (hz : z ∈ support ((prims.localAnswer t).run s)) : StartInvariant prims z.2 := by
  refine ⟨(localAnswer_support (prims := prims) (fun t => Classical.arbitrary (hs.Range t)) t s z
    hz).2.1 hst.1, cacheOK_of_frame hst.2 ?_⟩
  rcases t with n | q | x
  · change z ∈ support ((unifFwdImpl hs n).run s) at hz
    simp [unifFwdImpl] at hz
    obtain ⟨a, rfl⟩ := hz
    exact fun _ _ => rfl
  · have h1 : simulateQ (prims.hashAnswer + prims.prgAnswer)
        (query (spec := RoSpec hs C) (.inl q) : OracleComp (RoSpec hs C) _) =
          prims.hashAnswer q := (simulateQ_query _ _).trans (id_map _)
    exact FrameR.hashQuery (prims := prims) ht s z (by rw [h1]; exact hz)
  · have h1 : simulateQ (prims.hashAnswer + prims.prgAnswer)
        (query (spec := RoSpec hs C) (.inr x) : OracleComp (RoSpec hs C) Bit) = prims.prgAnswer x :=
      (simulateQ_query _ _).trans (id_map _)
    exact FrameR.prg (prims := prims) x s z (by rw [h1]; exact hz)

/-- `advance` of a program with no coin query keeps `StartInvariant` and stops at a step whose
continuation makes no coin query. -/
theorem advance_safe {κ : Type} {G : OracleSpec κ} {α : Type}
    (p : OracleComp (PartySpec (RoSpec hs C) C E G) (Option α)) (hp : SafeProg prims p) :
    ∀ (s : hs.QueryCache) (z : Step (RoSpec hs C) C E G α × hs.QueryCache),
      StartInvariant prims s → z ∈ support ((simulateQ prims.localAnswer (advance p)).run s) →
        StartInvariant prims z.2 ∧ StepSafe prims z.1 := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro s z hst hz
    change z ∈ support ((simulateQ prims.localAnswer (pure (Step.done x))).run s) at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hst, trivial⟩
  | query_bind t k ih =>
    intro s z hst hz
    rw [SafeProg, allQueriesSatisfy_query_bind_iff] at hp
    rcases t with (t | outbox) | input
    · change z ∈ support ((simulateQ prims.localAnswer
        (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t) >>= fun r =>
          advance (k r))).run s) at hz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      have hy' : y ∈ support ((prims.localAnswer t).run s) := by
        simpa [simulateQ_query] using hy
      exact ih y.1 (hp.2 y.1) y.2 z (localAnswer_startInvariant prims t hp.1 s hst y hy') hz
    · change z ∈ support ((simulateQ prims.localAnswer (pure (Step.wait outbox k))).run s) at hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hst, hp.2⟩
    · change z ∈ support ((simulateQ prims.localAnswer (pure (Step.call input k))).run s) at hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hst, hp.2⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Local computations that keep an invariant and give results with a property, in sequence. -/
theorem sequenceFin_inv [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {β : Type}
    (Inv : hs.QueryCache → Prop) (Q : β → Prop) :
    ∀ {n : ℕ} (f : Fin n → OracleComp (LocalSpec hs C) β),
      (∀ i s z, Inv s → z ∈ support ((simulateQ prims.localAnswer (f i)).run s) →
        Inv z.2 ∧ Q z.1) →
      ∀ s z, Inv s →
        z ∈ support ((simulateQ prims.localAnswer (OverPermutation.sequenceFin f)).run s) →
          Inv z.2 ∧ ∀ i, Q (z.1 i)
  | 0, f, _, s, z, hs, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, fun i => i.elim0⟩
  | n + 1, f, hf, s, z, hs, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    obtain ⟨hy1, hy2⟩ := hf 0 s y hs hy
    obtain ⟨hw1, hw2⟩ := sequenceFin_inv Inv Q (fun i : Fin n => f i.succ) (fun i => hf i.succ)
      y.2 w hy1 hw
    refine ⟨hw1, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hy2
    | succ i => exact hw2 i

/-- One honest step of programs with no coin query keeps `StartInvariant`, and the next steps make
no coin query. -/
theorem honestStep_safe {κ : Type} {G : OracleSpec κ} {α : Type}
    (steps : C.Party → Step (RoSpec hs C) C E G α) (hsteps : ∀ i, StepSafe prims (steps i))
    (s : hs.QueryCache) (z : (C.Party → Step (RoSpec hs C) C E G α) × hs.QueryCache)
    (hst : StartInvariant prims s)
    (hz : z ∈ support ((simulateQ prims.localAnswer (honestStep steps)).run s)) :
    StartInvariant prims z.2 ∧ ∀ i, StepSafe prims (z.1 i) := by
  unfold honestStep at hz
  refine sequenceFin_inv prims (StartInvariant prims) (StepSafe prims) _
    (fun j s' z' hs' hz' => ?_) s z hst hz
  have hj := hsteps j
  split at hz'
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨hs', trivial⟩
  · rename_i heq
    rw [heq] at hj
    exact advance_safe prims _ (hj _) s' z' hs' hz'
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨hs', trivial⟩

/-- The honest rounds of programs with no coin query keep `StartInvariant`. -/
theorem honestRounds_safe {κ : Type} {G : OracleSpec κ} {α : Type} :
    ∀ (fuel : ℕ) (steps : C.Party → Step (RoSpec hs C) C E G α), (∀ i, StepSafe prims (steps i)) →
      ∀ s z, StartInvariant prims s →
        z ∈ support ((simulateQ prims.localAnswer (honestRounds fuel steps)).run s) →
          StartInvariant prims z.2
  | 0, steps, _, s, z, hst, hz => by
    simp only [honestRounds, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hst
  | fuel + 1, steps, hsteps, s, z, hst, hz => by
    unfold honestRounds at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hst
    · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      obtain ⟨hy1, hy2⟩ := honestStep_safe prims steps hsteps s y hst hy
      exact honestRounds_safe fuel y.1 hy2 y.2 z hy1 hz

/-! ## The programs of the seed generation -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup input other than an expansion and a coin key has no coin cell. -/
theorem not_isCoin_setupCell (q : SetupQuery C) (hexp : ∀ k idx, q ≠ .expand k idx)
    (hcoin : ∀ tag ρ v, q ≠ .coinKey tag ρ v) : ¬ IsCoin prims (prims.setupCell q) := by
  rintro (⟨k, idx, h⟩ | ⟨tag, ρ, v, h⟩)
  · exact hexp k idx (prims.setupCell_injective h)
  · exact hcoin tag ρ v (prims.setupCell_injective h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A setup call at a cell that is no coin cell makes no coin query. -/
theorem setupCall_safe (q : SetupQuery C) (hq : ¬ IsCoin prims (prims.setupCell q))
    {oa : OracleComp (unifSpec + hs) Seed} (h : setupCall prims.real q = some oa) :
    AllQueriesSatisfy (liftStreams (C := C) oa) (LocalSafe prims) := by
  rw [prims.setup_eq q oa h]
  refine AllQueriesSatisfy.simulateQ (P := fun t => match t with
    | .inl _ => True
    | .inr c => ¬ IsCoin prims c) ?_ ?_
  · rw [map_eq_bind_pure_comp]
    exact (allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨hq, fun _ => allQueriesSatisfy_pure _ _⟩
  · rintro (n | c) hc
    · exact (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inl n) _).2 trivial
    · exact (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inr (.inl c)) _).2 hc

/-- A program of an operator with no coin query on any path, as a program of `PartyM`. -/
def SafeM {κ : Type} {G : OracleSpec κ} {α : Type} (x : PartyM (RoSpec hs C) C E G α) : Prop :=
  SafeProg prims x.run

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftComp_prob_safe {β : Type} (oa : ProbComp β) :
    AllQueriesSatisfy (liftComp oa (LocalSpec hs C)) (LocalSafe prims) := by
  refine AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
    (fun _ => trivial) oa) fun t _ => ?_
  exact (allQueriesSatisfy_query_iff (spec := LocalSpec hs C) (.inl t) _).2 trivial

section SafeM

variable {κ : Type} {G : OracleSpec κ}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

theorem SafeM.pure {α : Type} (a : α) :
    SafeM (E := E) (G := G) prims (Pure.pure a : PartyM (RoSpec hs C) C E G α) := by
  unfold SafeM SafeProg
  rw [OptionT.run_pure]
  exact allQueriesSatisfy_pure _ _

theorem SafeM.failure {α : Type} :
    SafeM (E := E) (G := G) prims (Alternative.failure : PartyM (RoSpec hs C) C E G α) := by
  unfold SafeM SafeProg
  rw [OptionT.run_failure]
  exact allQueriesSatisfy_pure _ _

theorem SafeM.bind {α β : Type} {x : PartyM (RoSpec hs C) C E G α}
    {f : α → PartyM (RoSpec hs C) C E G β} (hx : SafeM prims x)
    (hf : ∀ a, SafeM prims (f a)) : SafeM prims (x >>= f) := by
  unfold SafeM SafeProg at *
  rw [OptionT.run_bind]
  refine allQueriesSatisfy_bind hx fun o => ?_
  cases o with
  | none => exact allQueriesSatisfy_pure _ _
  | some a => exact hf a

theorem SafeM.lift {β : Type} {m : OracleComp (PartySpec (RoSpec hs C) C E G) β}
    (h : SafeProg prims m) : SafeM prims (OptionT.lift m : PartyM (RoSpec hs C) C E G β) := by
  unfold SafeM
  rw [OptionT.run_lift]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

theorem SafeM.localStep {β : Type} {oa : OracleComp (LocalSpec hs C) β}
    (h : AllQueriesSatisfy oa (LocalSafe prims)) :
    SafeM (E := E) (G := G) prims (localStep oa) := by
  unfold SafeM SafeProg Dkg.localStep
  rw [OptionT.run_lift]
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  refine AllQueriesSatisfy.simulateQ h fun t ht => ?_
  rcases t with n | q | x <;>
    exact (allQueriesSatisfy_query_iff (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inl _))
      _).2 ht

theorem SafeM.exchange (outbox : Mail C E) :
    SafeM (E := E) (G := G) prims (exchange outbox) := by
  unfold Dkg.exchange
  refine SafeM.bind prims (SafeM.lift prims ((allQueriesSatisfy_query_iff
    (spec := PartySpec (RoSpec hs C) C E G) (.inl (.inr outbox)) _).2 trivial)) fun inbox => ?_
  split_ifs
  · exact SafeM.failure prims
  · exact SafeM.pure prims _

theorem SafeM.require (c : Prop) : SafeM (E := E) (G := G) prims (require c) := by
  unfold Dkg.require
  split_ifs
  · exact SafeM.pure prims _
  · exact SafeM.failure prims

end SafeM

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mapM_safe {κ : Type} {spec : OracleSpec κ} {α β : Type} (P : κ → Prop)
    (f : α → OracleComp spec β) (hf : ∀ a, AllQueriesSatisfy (f a) P) :
    ∀ l : List α, AllQueriesSatisfy (l.mapM f) P
  | [] => allQueriesSatisfy_pure _ _
  | a :: l => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (hf a) fun _ =>
      allQueriesSatisfy_bind (mapM_safe P f hf l) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem deriveKeys_safe (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    AllQueriesSatisfy (deriveKeys prims.hash phase i view) (LocalSafe prims) := by
  have hd : ∀ (k : KeyKind) (l : List Seed),
      AllQueriesSatisfy (prims.hash.derive phase k l) (LocalSafe prims) := fun k l =>
    setupCall_safe prims (.derive phase k l)
      (not_isCoin_setupCell prims _ (fun _ _ h => by cases h) fun _ _ _ h => by cases h) rfl
  unfold Dkg.deriveKeys
  dsimp only
  split_ifs <;>
  refine allQueriesSatisfy_bind (by first | exact hd _ _ | exact allQueriesSatisfy_pure _ _)
    fun _ => allQueriesSatisfy_bind (mapM_safe _ _ (fun T => ?_) _)
      fun _ => allQueriesSatisfy_bind (mapM_safe _ _ (fun j => ?_) _)
        fun _ => allQueriesSatisfy_pure _ _ <;>
  split_ifs <;> first | exact hd _ _ | exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitRevealEcho_safe {κ : Type} {G : OracleSpec κ} (phase : Phase) (i : C.Party)
    (own : Parts C) : SafeM (E := E) (G := G) prims (commitRevealEcho prims.hash phase i own) := by
  have hc : ∀ a b l, AllQueriesSatisfy (prims.hash.commit phase a b l) (LocalSafe prims) :=
    fun a b l => setupCall_safe prims (.commit phase a b l)
      (not_isCoin_setupCell prims _ (fun _ _ h => by cases h) fun _ _ _ h => by cases h) rfl
  have hs' : ∀ l, AllQueriesSatisfy (prims.hash.sharedKeys phase l) (LocalSafe prims) :=
    fun l => setupCall_safe prims (.sharedKeys phase l)
      (not_isCoin_setupCell prims _ (fun _ _ h => by cases h) fun _ _ _ h => by cases h) rfl
  unfold commitRevealEcho
  refine SafeM.bind prims (SafeM.localStep prims (mapM_safe _ _ (fun _ => hc _ _ _) _))
    fun commitments => ?_
  refine SafeM.bind prims (SafeM.exchange prims _) fun committed => ?_
  refine SafeM.bind prims (SafeM.exchange prims _) fun revealed => ?_
  refine SafeM.bind prims (SafeM.localStep prims (mapM_safe _ _ (fun _ => hc _ _ _) _))
    fun opens => ?_
  refine SafeM.bind prims (SafeM.require prims _) fun _ => ?_
  refine SafeM.bind prims (SafeM.localStep prims (deriveKeys_safe prims _ _ _)) fun keys => ?_
  refine SafeM.bind prims (SafeM.localStep prims (mapM_safe _ _ (fun _ => hs' _) _))
    fun shared => ?_
  refine SafeM.bind prims (SafeM.exchange prims _) fun received => ?_
  refine SafeM.bind prims (SafeM.require prims _) fun _ => ?_
  exact SafeM.pure prims _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem seedGen_safe (i : C.Party) :
    SafeProg (E := E) prims (seedGen prims.hash i :
      PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)).run := by
  change SafeM prims (seedGen prims.hash i)
  unfold seedGen seedGenWith
  refine SafeM.bind prims (SafeM.localStep prims (liftComp_prob_safe prims _)) fun own => ?_
  refine SafeM.bind prims (commitRevealEcho_safe prims _ _ _) fun keys => ?_
  exact SafeM.pure prims _

/-- The honest seed generation from the empty cache ends in a cache with `StartInvariant`. -/
theorem seedGenEnd : SeedGenEnd (E := E) prims := by
  intro z hz
  unfold seedGenLocal honestStart at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨hy1, hy2⟩ := sequenceFin_inv prims (StartInvariant prims) (StepSafe prims) _
    (fun i s w hs hw => advance_safe prims _ (seedGen_safe prims i) s w hs hw) ∅ y
    ⟨noMpc_empty prims, fun _ hq => (hq rfl).elim⟩ hy
  exact honestRounds_safe prims setupRounds y.1 hy2 y.2 z hy1 hz

end SeedGenEnd

end ThresholdLeanXmssSecurity.DkgCompletenessProof
