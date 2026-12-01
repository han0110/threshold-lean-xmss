module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Statements
public import ThresholdLeanXmssDkg.Proofs.Correctness.Ready.Glue
public import ThresholdLeanXmssDkg.Proofs.Correctness.Setup
public import ThresholdLeanXmssDkg.Proofs.Correctness.HonestBudgets

/-!
# The walk of the hidden draws

`SafeThen D post oa Q` states that each free `PRG` call of `oa` under a hidden name has its key
in `Q`, where `Q` grows by the answer of each `.derive .prss` call on the path.
It also states that each end of `oa` has `post` with the keys at that end.
A phase on the network keeps `HiddenProvenance` when each honest program has `SafeThen` from the
empty set of keys.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

namespace Draws

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## Programs that draw under derived keys -/

/-- A free `PRG` call under a hidden name with a key that `A` does not allow for that name. -/
def BadDraw (D : C.Coalition) (A : KeyName C → Seed → Prop) : (LocalSpec hs C).Domain → Prop
  | .inr (.inr x) => Hidden D x.1.1 ∧ ¬ A x.1.1 x.1.2
  | _ => False

/-- The answer `u` of `H` at the cell `t` is the key of a derive input of a PRSS setup. -/
def DerivedAt (t : ι) (u : hs.Range t) (key : Seed) : Prop :=
  ∃ kind parts, ∃ h : prims.setupCell (.derive .prss kind parts) = t,
    key = prims.setupEquiv _ (cast (congrArg hs.Range h.symm) u)

/-- The keys after a local call with the answer `u`.
A call of `H` at the cell of a derive input of a PRSS setup adds its key. -/
def addDerived : (t : (LocalSpec hs C).Domain) → (LocalSpec hs C).Range t →
    (Seed → Prop) → Seed → Prop
  | .inr (.inl t), u, Q => fun key => Q key ∨ DerivedAt prims t u key
  | _, _, Q => Q

/-- A local call of an operator that is a bad draw. -/
def PartyBad (D : C.Coalition) (A : KeyName C → Seed → Prop) : (PartySpec
    (RoSpec hs C) C E RealSpec).Domain → Prop :=
  SetupBudgets.PartyP (BadDraw (hs := hs) D A)

/-- The keys after a call of an operator. -/
def partyAdd : (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain) → (PartySpec
    (RoSpec hs C) C E RealSpec).Range t →
    (Seed → Prop) → Seed → Prop
  | .inl (.inl t), u, Q => addDerived prims t u Q
  | _, _, Q => Q

/-- Each free `PRG` call of `oa` under a hidden name has its key in the keys `Q` at the call, the
keys grow by the key of each derive call, and each end has `post` with its keys. -/
def SafeThen (D : C.Coalition) {α : Type} (post : α → (Seed → Prop) → Prop)
    (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) : (Seed → Prop) → Prop :=
  OracleComp.construct (C := fun _ => (Seed → Prop) → Prop) post
    (fun t _ ih Q => ¬ PartyBad D (fun _ k => Q k) t ∧ ∀ u, ih u (partyAdd prims t u Q)) oa

variable (D : C.Coalition)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem safeThen_query_bind {α : Type} (post : α → (Seed → Prop) → Prop) (t : (PartySpec
    (RoSpec hs C) C E RealSpec).Domain)
    (k : (PartySpec (RoSpec hs C) C E RealSpec).Range t → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) (Q : Seed → Prop) :
    SafeThen prims D post (liftM (OracleSpec.query t) >>= k) Q ↔
      ¬ PartyBad D (fun _ k => Q k) t ∧ ∀ u, SafeThen prims D post (k u) (partyAdd prims t u Q) :=
  Iff.rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem safeThen_bind {α β : Type} (post : β → (Seed → Prop) → Prop)
    (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) (f : α → OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) β) :
    ∀ Q, SafeThen prims D post (oa >>= f) Q ↔
      SafeThen prims D (fun a Q' => SafeThen prims D post (f a) Q') oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro Q; rw [pure_bind]; exact Iff.rfl
  | query_bind t k ih =>
    intro Q
    rw [bind_assoc, safeThen_query_bind, safeThen_query_bind]
    exact and_congr_right fun _ => forall_congr' fun u => ih u _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem partyBad_anti {A A' : KeyName C → Seed → Prop} (hA : ∀ N k, A N k → A' N k)
    (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain) (h : ¬ PartyBad D A t) :
    ¬ PartyBad D A' t := by
  rcases t with ((_ | _ | x) | _) | _
  · exact fun h' => h'
  · exact fun h' => h'
  · exact fun h' => h ⟨h'.1, fun hq => h'.2 (hA _ _ hq)⟩
  · exact fun h' => h'
  · exact fun h' => h'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem partyAdd_mono {Q Q' : Seed → Prop} (hQ : ∀ k, Q k → Q' k) (t : (PartySpec
    (RoSpec hs C) C E RealSpec).Domain)
    (u : (PartySpec (RoSpec hs C) C E RealSpec).Range t) :
    ∀ k, partyAdd prims t u Q k → partyAdd prims t u Q' k := by
  rcases t with ((_ | q | x) | _) | _
  · exact hQ
  · exact fun k hk => hk.imp (hQ k) id
  · exact hQ
  · exact hQ
  · exact hQ

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem le_partyAdd (t : (PartySpec (RoSpec hs C) C E RealSpec).Domain) (u : (PartySpec
    (RoSpec hs C) C E RealSpec).Range t)
    (Q : Seed → Prop) : ∀ k, Q k → partyAdd prims t u Q k := by
  rcases t with ((_ | q | x) | _) | _
  · exact fun _ h => h
  · exact fun _ h => Or.inl h
  · exact fun _ h => h
  · exact fun _ h => h
  · exact fun _ h => h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SafeThen.mono {α : Type} {post post' : α → (Seed → Prop) → Prop}
    (hpost : ∀ a P P', (∀ k, P k → P' k) → post a P → post' a P') (oa : OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) :
    ∀ {Q Q' : Seed → Prop}, (∀ k, Q k → Q' k) → SafeThen prims D post oa Q →
      SafeThen prims D post' oa Q' := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun hQ h => hpost a _ _ hQ h
  | query_bind t k ih =>
    intro Q Q' hQ h
    rw [safeThen_query_bind] at h ⊢
    exact ⟨partyBad_anti D (fun _ k => hQ k) t h.1, fun u => ih u (partyAdd_mono prims hQ t u)
      (h.2 u)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem SafeThen.imp {α : Type} {post post' : α → (Seed → Prop) → Prop}
    (hpost : ∀ a P, post a P → post' a P) (oa : OracleComp (PartySpec
        (RoSpec hs C) C E RealSpec) α) :
    ∀ {Q : Seed → Prop}, SafeThen prims D post oa Q → SafeThen prims D post' oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun h => hpost a _ h
  | query_bind t k ih =>
    intro Q h
    rw [safeThen_query_bind] at h ⊢
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A program with no bad draw for the keys `S` has `SafeThen` from each larger set of keys, for
each end condition that holds above those keys. -/
theorem safeThen_of_noBad {α : Type} (S : KeyName C → Seed → Prop) (oa : OracleComp (PartySpec
    (RoSpec hs C) C E RealSpec) α)
    (h : IsQueryBoundP oa (PartyBad (hs := hs) (E := E) D S) 0) :
    ∀ (post : α → (Seed → Prop) → Prop) (Q : Seed → Prop), (∀ N k, S N k → Q k) →
      (∀ a Q', (∀ k, Q k → Q' k) → post a Q') → SafeThen prims D post oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun post Q _ hpost => hpost a Q fun _ h => h
  | query_bind t k ih =>
    intro post Q hS hpost
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ PartyBad (hs := hs) D S t := h.1.resolve_right (lt_irrefl 0)
    rw [safeThen_query_bind]
    exact ⟨partyBad_anti D hS t ht, fun u => ih u (by simpa only [ht, ite_false] using h.2 u) post _
      (fun N k hk => le_partyAdd prims t u Q k (hS N k hk)) fun a Q' hQ' => hpost a Q'
        fun k hk => hQ' k (le_partyAdd prims t u Q k hk)⟩

/-! ## The stream world -/

section World

/-- Each key of `Q` has a cached derive input of a PRSS setup in the hash cache `cache`. -/
def KeysDerived (cache : hs.QueryCache) (Q : Seed → Prop) : Prop :=
  ∀ key, Q key → ∃ kind parts, seedAt prims cache (.derive .prss kind parts) = some key

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem KeysDerived.mono {cache cache' : hs.QueryCache} {Q : Seed → Prop}
    (h : KeysDerived prims cache Q) (hle : cache ≤ cache') : KeysDerived prims cache' Q :=
  fun key hk => by
    obtain ⟨kind, parts, h⟩ := h key hk
    exact ⟨kind, parts, seedAt_mono prims hle h⟩

/-- A free `PRG` call under a hidden name with a key with a derive cell keeps the provenance. -/
theorem streamWorld_prg_keeps (x : PrgInput C) (w : StreamState hs C)
    (hw : HiddenProvenance prims D w)
    (hkey : Hidden D x.1.1 → ∃ kind parts, seedAt prims w.1 (.derive .prss kind parts) = some x.1.2) :
    ∀ z ∈ support ((streamWorld prims D (.inr (.inr (.inr x)))).run w),
      HiddenProvenance prims D z.2 := by
  intro z hz
  have hle := Ready.streamWorld_le prims D _ w z hz
  change z ∈ support ((if Hidden D x.1.1 then _ else _ : StateT
      (StreamState hs C) ProbComp _).run w) at hz
  split_ifs at hz with hx
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    intro name key ρ idx position hname hcell
    rcases FirstCounts.randomOracle_cells _ _ r hr _ hcell with h | h
    · exact hw name key ρ idx position hname h
    · have hk : key = x.1.2 := congrArg (fun y => y.1.2) h
      subst hk
      exact hkey hx
  · obtain ⟨r, -, rfl⟩ := FirstCounts.onHash_support hz
    exact hiddenProvenance_of_le prims hw hle.1 rfl

/-- A local call of an honest operator that is no bad draw keeps the provenance, and the keys with
the key of a derive call keep their derive cells. -/
theorem streamWorld_local_safe (q : (LocalSpec hs C).Domain) (Q : Seed → Prop)
    (w : StreamState hs C) (hw : HiddenProvenance prims D w) (hQ : KeysDerived prims w.1 Q)
    (hq : ¬ BadDraw D (fun _ k => Q k) q) :
    ∀ y ∈ support ((streamWorld prims D (.inr q)).run w),
      HiddenProvenance prims D y.2 ∧ KeysDerived prims y.2.1 (addDerived prims q y.1 Q) := by
  intro y hy
  have hle := (Ready.streamWorld_le prims D _ w y hy).1
  rcases q with n | t | x
  · exact ⟨streamWorld_keepsProvenance prims D _ (fun _ h => by cases h) w hw y hy,
      hQ.mono prims hle⟩
  · refine ⟨streamWorld_keepsProvenance prims D _ (fun _ h => by cases h) w hw y hy, ?_⟩
    rintro key (hk | ⟨kind, parts, h, rfl⟩)
    · exact hQ.mono prims hle key hk
    · subst h
      refine ⟨kind, parts, ?_⟩
      obtain ⟨r, hr, rfl⟩ := FirstCounts.onHash_support hy
      have hc := hashAnswer_cached prims (q := prims.setupCell (.derive .prss kind parts))
        (by simp [IsFixed, prims.fixed_setupCell]) w.1 r hr
      simp [seedAt, hc]
  · refine ⟨streamWorld_prg_keeps prims D x w hw (fun hx => hQ _ ?_) y hy, hQ.mono prims hle⟩
    by_contra hk
    exact hq ⟨hx, hk⟩

end World

/-! ## The network -/

section Network

/-- The continuation of a stopped program draws only under the keys `Q`. -/
def StepSafe (Q : Seed → Prop) {α : Type} : Step (RoSpec hs C) C E RealSpec α → Prop
  | .wait _ resume => ∀ inbox, SafeThen prims D (fun _ _ => True) (resume inbox) Q
  | _ => True

/-- The local steps of an honest operator keep the provenance and stop at a step that draws only
under keys with a derive cell. -/
theorem advance_safe {α : Type} (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec)
    (Option α)) :
    ∀ (Q : Seed → Prop) (w : StreamState hs C), SafeThen prims D (fun _ _ => True) oa Q →
      HiddenProvenance prims D w →
      KeysDerived prims w.1 Q → ∀ z ∈ support ((simulateQ (streamWorld prims D) (free
          (advance oa))).run w),
        HiddenProvenance prims D z.2 ∧ ∃ Q', KeysDerived prims z.2.1 Q' ∧ StepSafe prims D Q' z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure out =>
    intro Q w _ hw hQ z hz
    simp only [advance_pure, free, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hw, Q, hQ, trivial⟩
  | query_bind t k ih =>
    intro Q w h hw hQ z hz
    rw [safeThen_query_bind] at h
    rcases t with (q | outbox) | input
    · change z ∈ support ((simulateQ (streamWorld prims D) (free (OracleComp.lift
        (OracleSpec.query (spec := LocalSpec hs C) q) >>= fun r => advance (k r)))).run w) at hz
      simp only [free, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [simulateQ_HasQuery_query] at hy
      obtain ⟨hw', hQ'⟩ := streamWorld_local_safe prims D q Q w hw hQ h.1 y hy
      exact ih y.1 _ y.2 (h.2 y.1) hw' hQ' z hz
    · change z ∈ support ((simulateQ (streamWorld prims D) (free (pure
        (Step.wait outbox k)))).run w) at hz
      simp only [free, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hw, Q, hQ, fun inbox => h.2 inbox⟩
    · exact input.elim

/-- A sequence of computations from a world above `w₀` with the invariant `I` keeps it, and each
value has a property that a larger world keeps. -/
theorem sequenceFin_keeps {β : Type} (I : StreamState hs C → Prop) (w₀ : StreamState hs C) :
    ∀ {n : ℕ} (P : Fin n → β → StreamState hs C → Prop) (f : Fin n → OracleComp (WorldSpec
        (RoSpec hs C)) β),
      (∀ i b w w', P i b w → w ≤ w' → P i b w') →
      (∀ i w y, w₀ ≤ w → I w → y ∈ support ((simulateQ (streamWorld prims D) (f i)).run w) →
        I y.2 ∧ P i y.1 y.2) →
      ∀ w z, w₀ ≤ w → I w →
        z ∈ support ((simulateQ (streamWorld prims D) (OverPermutation.sequenceFin f)).run w) →
        I z.2 ∧ ∀ i, P i (z.1 i) z.2
  | 0, _, _, _, _, w, z, _, hw, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hw, fun i => i.elim0⟩
  | n + 1, P, f, hmono, hf, w, z, h₀, hw, hz => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, v, hv, rfl⟩ := hz
    obtain ⟨hy₁, hy₂⟩ := hf 0 w y h₀ hw hy
    obtain ⟨hv₁, hv₂⟩ := sequenceFin_keeps I w₀ (fun i => P i.succ) (fun i => f i.succ)
        (fun i => hmono i.succ)
      (fun i => hf i.succ) y.2 v (h₀.trans (Ready.simulateQ_le prims D _ w y hy)) hy₁ hv
    refine ⟨hv₁, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hmono 0 _ _ _ hy₂ (Ready.simulateQ_le prims D _ y.2 v hv)
    | succ i => exact hv₂ i

/-- The world has the provenance, and each honest step draws only under keys with a derive cell. -/
def StepsOk {α : Type} (w : StreamState hs C) (steps : C.Party → Step
    (RoSpec hs C) C E RealSpec α) : Prop :=
  HiddenProvenance prims D w ∧ ∀ j, j ∉ D.1 → ∃ Q, KeysDerived prims w.1 Q ∧
    StepSafe prims D Q (steps j)

/-- One round keeps `StepsOk`. -/
theorem stepRound_safe {α : Type} (A : NetAdversary (RoSpec hs C) C E) (st : A.State)
    (steps : C.Party → Step (RoSpec hs C) C E RealSpec α) (w : StreamState hs C)
    (hw : StepsOk prims D w steps)
    (y : (A.State × (C.Party → Step (RoSpec hs C) C E RealSpec α) × (C.Party → C.Party → Option
        (Msg E))) × StreamState hs C)
    (hy : y ∈ support ((simulateQ (streamWorld prims D) (stepRound worldRoles D A st steps)).run
      w)) :
    StepsOk prims D y.2 y.1.2.1 := by
  unfold stepRound at hy
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨a, ha, v, hv, rfl⟩ := hy
  have hle : w ≤ a.2 := Ready.simulateQ_le prims D _ w a ha
  have ha' : HiddenProvenance prims D a.2 := provenanceCounted prims D _ w hw.1 a ha
  refine sequenceFin_keeps prims D (HiddenProvenance prims D) a.2 (fun j next w' => j ∉ D.1 →
      ∃ Q, KeysDerived prims w'.1 Q ∧ StepSafe prims D Q next) _
    (fun j b w₁ w₂ h hle₁ hj => (h hj).imp fun Q hQ => ⟨hQ.1.mono prims hle₁.1, hQ.2⟩)
        (fun j w' u hw₀ hw' hu => ?_)
    a.2 v le_rfl ha' hv
  rcases hsj : steps j with out | ⟨outbox, resume⟩ | ⟨input, resume⟩
  · simp only [hsj, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨hw', fun _ => ⟨fun _ => False, fun _ h => h.elim, trivial⟩⟩
  · by_cases hj : j ∈ D.1
    · simp only [hsj, hj, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨hw', fun _ => ⟨fun _ => False, fun _ h => h.elim, trivial⟩⟩
    · simp only [hsj, hj, ↓reduceIte] at hu
      obtain ⟨Q, hQ, hsafe⟩ := hw.2 j hj
      rw [hsj] at hsafe
      obtain ⟨hp, Q', hQ', hs⟩ := advance_safe prims D _ Q w' (hsafe _) hw'
        (hQ.mono prims ((hle.trans hw₀).1)) u hu
      exact ⟨hp, fun _ => ⟨Q', hQ', hs⟩⟩
  · simp only [hsj, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨hw', fun _ => ⟨fun _ => False, fun _ h => h.elim, trivial⟩⟩

/-- The rounds keep the provenance. -/
theorem executeRounds_safe {α : Type} (A : NetAdversary (RoSpec hs C) C E) :
    ∀ (fuel : ℕ) (st : A.State) (steps : C.Party → Step (RoSpec hs C) C E RealSpec α)
        (w : StreamState hs C), StepsOk prims D w steps →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) (executeRounds worldRoles D A fuel st
          steps)).run w),
        HiddenProvenance prims D z.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st steps w hw z hz
    simp only [executeRounds, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact hw.1
  | succ fuel ih =>
    intro st steps w hw z hz
    unfold executeRounds at hz
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hw.1
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact ih y.1.1 y.1.2.1 y.2 (stepRound_safe prims D A st steps w hw y hy) z hz

/-- A phase on the network keeps the provenance of the hidden keys when each honest program draws
only under keys that its own derive calls gave. -/
theorem executePhase_keepsProvenance {α : Type} (A : NetAdversary (RoSpec hs C) C E) (fuel : ℕ)
    (st : A.State) (program : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (hp : ∀ i, i ∉ D.1 → SafeThen prims D (fun _ _ => True) (program i).run fun _ => False) :
    KeepsProvenance prims D (executePhase worldRoles D A fuel st program) := by
  intro w hw z hz
  unfold executePhase at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  unfold startSteps at hy
  have hstart := sequenceFin_keeps prims D (HiddenProvenance prims D) w
    (fun j v w' => j ∉ D.1 → ∃ Q, KeysDerived prims w'.1 Q ∧ StepSafe prims D Q v) _
    (fun j b w₁ w₂ h hle₁ hj => (h hj).imp fun Q hQ => ⟨hQ.1.mono prims hle₁.1, hQ.2⟩)
        (fun j w' u _ hw' hu => ?_)
    w y le_rfl hw hy
  · exact executeRounds_safe prims D A fuel st y.1 y.2 hstart z hz
  by_cases hj : j ∈ D.1
  · simp only [hj, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨hw', fun _ => ⟨fun _ => False, fun _ h => h.elim, trivial⟩⟩
  · simp only [hj, ↓reduceIte] at hu
    obtain ⟨hq, Q', hQ', hs⟩ := advance_safe prims D _ _ w' (hp j hj) hw' (fun _ h => h.elim) u hu
    exact ⟨hq, fun _ => ⟨Q', hQ', hs⟩⟩

end Network

/-! ## The calculus on operator programs -/

section Programs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem safeThen_grow {α : Type} (post : α → (Seed → Prop) → Prop)
    (oa : OracleComp (PartySpec (RoSpec hs C) C E RealSpec) α) :
    ∀ Q, SafeThen prims D post oa Q →
      SafeThen prims D (fun a Q' => (∀ k, Q k → Q' k) ∧ post a Q') oa Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun Q h => ⟨fun _ hk => hk, h⟩
  | query_bind t k ih =>
    intro Q h
    rw [safeThen_query_bind] at h ⊢
    exact ⟨h.1, fun u => SafeThen.imp prims D (fun a P h' => ⟨fun k hk => h'.1 k
        (le_partyAdd prims t u Q k hk), h'.2⟩) _
      (ih u _ (h.2 u))⟩

/-- `SafeThen` of an operator program, with the end condition on its value.
An abort ends with no condition. -/
def PSafe {α : Type} (post : α → (Seed → Prop) → Prop) (p : PartyM (RoSpec hs C) C E RealSpec α)
    (Q : Seed → Prop) : Prop :=
  SafeThen prims D (fun o Q' => ∀ a, o = some a → post a Q') p.run Q

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PSafe.mono {α : Type} {post post' : α → (Seed → Prop) → Prop}
    (hpost : ∀ a P P', (∀ k, P k → P' k) → post a P → post' a P') (p : PartyM
        (RoSpec hs C) C E RealSpec α)
    {Q Q' : Seed → Prop} (hQ : ∀ k, Q k → Q' k) (h : PSafe prims D post p Q) :
    PSafe prims D post' p Q' :=
  SafeThen.mono prims D (fun _ P P' hP h' a ho => hpost a P P' hP (h' a ho)) _ hQ h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem PSafe.grow {α : Type} {post : α → (Seed → Prop) → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    {Q : Seed → Prop} (h : PSafe prims D post p Q) : PSafe prims D (fun a Q' =>
        (∀ k, Q k → Q' k) ∧ post a Q') p Q :=
  SafeThen.imp prims D (fun _ _ h' a ho => ⟨h'.1, h'.2 a ho⟩) _ (safeThen_grow prims D _ _ Q h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_pure {α : Type} (post : α → (Seed → Prop) → Prop) (a : α) (Q : Seed → Prop) :
    PSafe prims D post (pure a : PartyM (RoSpec hs C) C E RealSpec α) Q ↔ post a Q := by
  unfold PSafe
  exact ⟨fun h => h a rfl, fun h b hb => by cases hb; exact h⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_failure {α : Type} (post : α → (Seed → Prop) → Prop) (Q : Seed → Prop) :
    PSafe prims D post (failure : PartyM (RoSpec hs C) C E RealSpec α) Q :=
  fun _ h => by cases h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_bind {α β : Type} (post : β → (Seed → Prop) → Prop) (p : PartyM
    (RoSpec hs C) C E RealSpec α)
    (f : α → PartyM (RoSpec hs C) C E RealSpec β) (Q : Seed → Prop) (h : PSafe prims D
        (fun a Q' => PSafe prims D post (f a) Q') p Q) :
    PSafe prims D post (p >>= f) Q := by
  unfold PSafe at h ⊢
  rw [OptionT.run_bind]
  unfold Option.elimM
  rw [safeThen_bind]
  refine SafeThen.imp prims D (fun o P h' => ?_) _ h
  rcases o with _ | a
  · exact fun _ hb => by cases hb
  · exact h' a rfl

end Programs

/-! ## Programs with no bad draw -/

section NoBad

open DigestBudgets (ClassBound StateBound)
open SetupBudgets (PBound PState)

/-- An operator program with no bad draw for the keys `S`. -/
def NoBad {α : Type} (S : KeyName C → Seed → Prop) (p : PartyM
    (RoSpec hs C) C E RealSpec α) : Prop :=
  PBound (BadDraw (hs := hs) D S) p 0

/-- A program on a state with no bad draw for the keys `S` from each state. -/
def NoBadS {σ α : Type} (S : KeyName C → Seed → Prop) (p : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) : Prop :=
  ∀ s, NoBad D S (p.run s)

variable {D}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_of_noBad {α : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α} (h : NoBad D S p)
    (post : α → (Seed → Prop) → Prop) (Q : Seed → Prop) (hS : ∀ N k, S N k → Q k)
    (hpost : ∀ a Q', (∀ k, Q k → Q' k) → post a Q') : PSafe prims D post p Q :=
  safeThen_of_noBad prims D S _ h _ Q hS fun _ Q' hQ' a _ => hpost a Q' hQ'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A bad draw is a call in class `stream`. -/
theorem badDraw_stream {S : KeyName C → Seed → Prop} (t : (LocalSpec hs C).Domain)
    (h : BadDraw D S t) :
    InClass prims .stream t := by
  rcases t with _ | _ | _
  · exact h.elim
  · exact h.elim
  · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBad.of_class {α : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    (h : ClassBound prims .stream p 0) : NoBad D S p :=
  PBound.of_class prims (badDraw_stream prims) h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBadS.of_state {σ α : Type} {S : KeyName C → Seed → Prop}
    {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : StateBound prims .stream p 0) : NoBadS D S p := fun s => NoBad.of_class prims (h s)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noBad_localStep {α : Type} {S : KeyName C → Seed → Prop}
    {oa : OracleComp (LocalSpec hs C) α} (h : NoCall (InClass prims .stream) oa) :
    NoBad D S (Dkg.localStep oa : PartyM (RoSpec hs C) C E RealSpec α) :=
  NoBad.of_class prims (DigestBudgets.ClassBound.localStep_zero h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBad.bind {α β : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α} {f : α → PartyM (RoSpec hs C) C E RealSpec β}
    (h : NoBad D S p) (hf : ∀ a, NoBad D S (f a)) : NoBad D S (p >>= f) :=
  PBound.bind h hf

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBadS.bind {σ α β : Type} {S : KeyName C → Seed → Prop}
    {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β} (h : NoBadS D S p)
        (hf : ∀ a, NoBadS D S (f a)) :
    NoBadS D S (p >>= f) :=
  PState.bind_zero h hf

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBadS.lift {σ α : Type} {S : KeyName C → Seed → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α} (h : NoBad D S p) :
    NoBadS D S (StateT.lift p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) :=
  PState.lift h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBadS.pure {σ α : Type} {S : KeyName C → Seed → Prop} (a : α) :
    NoBadS D S (Pure.pure a : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) :=
  PState.pure a

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem NoBadS.mapM {σ α β : Type} {S : KeyName C → Seed → Prop} (f : α → StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) β)
    (hf : ∀ a, NoBadS D S (f a)) : ∀ xs : List α, NoBadS D S (xs.mapM f)
  | [] => by simpa using NoBadS.pure (D := D) (S := S) (σ := σ) ([] : List β)
  | a :: xs => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (NoBadS.mapM f hf xs).bind fun bs => NoBadS.pure _

end NoBad

/-! ## The draws of one ceremony after its setup -/

section Body

open DigestBudgets (ClassBound StateBound signHash)
open SetupBudgets (PBound PState)

/-- The keys of operator `i` under the PRSS keys `prss`, one for each held term and each pair. -/
def KeysOf (i : C.Party) (prss : PrssKeys C) (key : Seed) : Prop := ∃ name, NameKey i prss name key

variable {D}

variable {q : (LocalSpec hs C).Domain → Prop}

/-!
The lemmas from `prssRandomness_pstate` to `runJobs_pstate` hold for each predicate `q` on the
local calls that holds only on calls in class `stream` (`hq`) and on no `PRG` call under a key
of the operator (`hkey`).
-/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem pstate_localStep {σ α : Type} {oa : OracleComp (LocalSpec hs C) α} (h : NoCall q oa) :
    PState q (StateT.lift (Dkg.localStep oa) : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) 0 :=
  PState.lift (PBound.localStep ((noCall_iff _ _).1 h))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_of_stream (hq : ∀ t, q t → InClass prims .stream t) {α : Type}
    {oa : OracleComp (LocalSpec hs C) α}
    (h : NoCall (InClass prims .stream) oa) : NoCall q oa := by
  rw [noCall_iff] at h ⊢
  exact IsQueryBoundP.of_imp (fun t ht => hq _ ht) h

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem prssRandomness_pstate (hq : ∀ t, q t → InClass prims .stream t) {R : Type} [Zero R]
    (codec : Codec (RoSpec hs C) C E R)
    (hdraw : ∀ name key, NameKey ctx.self ctx.prss name key → ∀ ρ idx count,
      NoCall q (codec.draw name key ρ idx count)) (idx count : ℕ) :
    PState q (prssRandomness ctx codec idx count : RunM (RoSpec hs C) C E RealSpec _) 0 := by
  unfold prssRandomness freshLabel
  refine PState.bind_zero (PState.of_class prims hq (StateBound.modifyGet (prims := prims)
      (c := .stream) _)) fun ρ => ?_
  refine PState.bind_zero (pstate_localStep (noCall_mapM _ _ _ fun T => ?_)) fun _ => ?_
  · split_ifs with hT
    · exact hdraw _ _ (Or.inl ⟨T, hT, rfl, rfl⟩) _ _ _
    · exact noCall_pure _ _
  refine PState.bind_zero (pstate_localStep (noCall_mapM _ _ _ fun j => ?_)) fun _ => PState.pure _
  split
  · exact noCall_pure _ _
  · rename_i h
    exact hdraw _ _ (Or.inr ⟨j, h, rfl, rfl⟩) _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem noCall_prgBits_of (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 →
    ¬ q (.inr (.inr x)))
    (name : KeyName C) (key : Seed) (h : NameKey ctx.self ctx.prss name key) (ρ idx count : ℕ) :
    NoCall q (prgBits (signHash prims) name key ρ idx count) := by
  unfold prgBits
  exact noCall_bind _ (noCall_mapM _ _ _ fun _ => noCall_query _ _
      (hkey _ h)) fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem prssElements_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (idx count : ℕ) :
    PState q (prssRandomness ctx (elementCodec (signHash prims) K) idx count : RunM
        (RoSpec hs C) C E RealSpec _) 0 :=
  prssRandomness_pstate prims ctx hq _ (fun name key h _ _ _ =>
    noCall_bind _ (noCall_prgBits_of prims ctx hkey name key h _ _ _) fun _ => noCall_pure _ _)
      idx count

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem prssBits_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (idx count : ℕ) :
    PState q (prssRandomness ctx (bitCodec (C := C) (E := E) (signHash prims)) idx count : RunM
      (RoSpec hs C) C E RealSpec _) 0 :=
  prssRandomness_pstate prims ctx hq _ (fun name key h _ _ _ =>
    noCall_prgBits_of prims ctx hkey name key h _ _ _) idx count

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem coin_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (count : ℕ) :
    PState q ((realCheckBuildingBlocks (signHash prims) K ctx).coin count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks coinWith
  exact PState.bind_zero (prssElements_pstate prims K ctx hq hkey _ _) fun _ =>
    PState.bind_zero (PState.lift (PBound.of_class prims hq (DigestBudgets.openSh_bound
        (c := .stream) prims K ctx _ _)))
      fun _ => PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem extendMult_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (products : List (Product C E)) :
    PState q ((realCheckBuildingBlocks (signHash prims) K ctx).extendMult products : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks
  exact PState.bind_zero (prssElements_pstate prims K ctx hq hkey _ _) fun _ =>
    PState.of_class prims hq (DigestBudgets.reshare_bound (c := .stream) prims K ctx _ _ _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem coinKey_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x))) :
    PState q (coinKey (signHash prims) K (realCheckBuildingBlocks (signHash prims) K ctx) : RunM
      (RoSpec hs C) C E RealSpec _) 0 := by
  unfold coinKey
  exact PState.bind_zero (PState.of_class prims hq (StateBound.get (prims := prims)
      (c := .stream))) fun _ =>
    PState.bind_zero (coin_pstate prims K ctx hq hkey 2) fun _ => pstate_localStep
      (noCall_of_stream prims hq (DigestBudgets.noCall_setup prims (.coinKey _ _ _) _ rfl
        (show HashClass.challenge ≠ .stream by decide)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem challenge_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x))) :
    PState q (challenge (signHash prims) K (realCheckBuildingBlocks (signHash prims) K ctx) : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold challenge
  refine PState.bind_zero (coinKey_pstate prims K ctx hq hkey) fun key => ?_
  refine PState.bind_zero (pstate_localStep (noCall_of_stream prims hq
    (DigestBudgets.noCall_findChallenge prims K (by decide) key _ _))) fun r => ?_
  split
  · exact PState.pure _
  · exact PState.lift (PBound.of_class prims hq (DigestBudgets.ClassBound.failure (prims := prims)
      (c := .stream)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem check_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (tuples : List (Tuple C)) :
    PState q (check (signHash prims) K ctx (realCheckBuildingBlocks (signHash prims) K ctx) tuples :
      RunM (RoSpec hs C) C E RealSpec Unit) 0 := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact PState.pure _
  refine PState.bind_zero (coinKey_pstate prims K ctx hq hkey) fun key => ?_
  refine PState.bind_zero (PState.of_class prims hq (DigestBudgets.expand_bound (c := .stream)
      prims K (by decide) key _)) fun τ => ?_
  refine PState.bind_zero (PState.lift (PBound.of_class prims hq
      (DigestBudgets.ClassBound.require (prims := prims) (c := .stream) _))) fun _ => ?_
  refine PState.bind_zero (PState.foldlM _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨xs, ys, d⟩
    exact PState.bind_zero (extendMult_pstate prims K ctx hq hkey _) fun _ =>
      PState.bind_zero (challenge_pstate prims K ctx hq hkey) fun _ => PState.pure _
  rcases v with ⟨xs, ys, d⟩
  refine PState.bind_zero (PState.foldlM _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨A, B, d⟩
    exact PState.bind_zero (extendMult_pstate prims K ctx hq hkey _) fun _ =>
      PState.bind_zero (challenge_pstate prims K ctx hq hkey) fun _ => PState.pure _
  rcases v with ⟨A, B, d⟩
  refine PState.bind_zero (prssElements_pstate prims K ctx hq hkey _ _) fun w => ?_
  refine PState.bind_zero (extendMult_pstate prims K ctx hq hkey _) fun products => ?_
  refine PState.bind_zero (prssBits_pstate prims ctx hq hkey _ _) fun salts => ?_
  refine PState.bind_zero (PState.of_class prims hq ((DigestBudgets.compareDigests_bound
      (c := .stream) prims ctx _).mono (by simp [DigestBudgets.digestCost]))) fun _ => ?_
  exact PState.bind_zero (challenge_pstate prims K ctx hq hkey) fun _ =>
    PState.bind_zero (PState.lift (PBound.of_class prims hq (DigestBudgets.openSh_bound
        (c := .stream) prims K ctx _ _)))
      fun _ => PState.lift (PBound.of_class prims hq (DigestBudgets.ClassBound.require
        (prims := prims) (c := .stream) _))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mult_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (mode : ReshareMode)
    (x y : Shares C Bit) (count : ℕ) :
    PState q ((realRunBuildingBlocks (signHash prims) K ctx mode).mult x y count : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks reshareWith
  refine PState.bind_zero (prssBits_pstate prims ctx hq hkey _ _) fun r => ?_
  cases mode
  · exact PState.of_class prims hq (DigestBudgets.reshare_bound (c := .stream) prims K ctx _ _ _ _)
  · exact PState.of_class prims hq (DigestBudgets.reshareCollector_bound (c := .stream) prims K ctx
      _ _ _)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runJobs_pstate (hq : ∀ t, q t → InClass prims .stream t)
    (hkey : ∀ x : PrgInput C, NameKey ctx.self ctx.prss x.1.1 x.1.2 → ¬ q (.inr (.inr x)))
        (mode : ReshareMode)
    (jobs : List Circuit) (inputs : List (C.Term → List Bit)) :
    PState q (runJobs K (realRunBuildingBlocks (signHash prims) K ctx mode) jobs inputs : RunM
        (RoSpec hs C) C E RealSpec _) 0 := by
  unfold runJobs
  refine PState.bind_zero (PState.foldlM _ (fun v layer => ?_) _ _) fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact PState.bind_zero (mult_pstate prims K ctx hq hkey mode _ _ _) fun _ => PState.pure _
  rcases v with ⟨wires, tuples⟩
  refine PState.bind_zero (?_ : PState q ((realRunBuildingBlocks (signHash prims) K ctx mode).rerand
      _ _) 0) fun v' => ?_
  · unfold realRunBuildingBlocks
    exact PState.bind_zero (prssBits_pstate prims ctx hq hkey _ _) fun _ =>
      PState.of_class prims hq (DigestBudgets.reshare_bound (c := .stream) prims K ctx _ _ _ _)
  refine PState.bind_zero (check_pstate prims K ctx hq hkey _) fun _ => ?_
  exact PState.bind_zero (PState.lift (PBound.of_class prims hq ((DigestBudgets.openRep_bound
      (c := .stream) prims K ctx _ _).mono (by simp [DigestBudgets.copyCost])))) fun _ =>
    PState.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem runJobs_noBad (mode : ReshareMode) (jobs : List Circuit) (inputs : List
    (C.Term → List Bit)) :
    NoBadS D (NameKey ctx.self ctx.prss) (runJobs K (realRunBuildingBlocks (signHash prims) K ctx
      mode) jobs inputs : RunM (RoSpec hs C) C E RealSpec _) :=
  runJobs_pstate prims K ctx (badDraw_stream (D := D) prims) (fun _ h h' => h'.2 h) mode jobs inputs

end Body

/-! ## The setup gives derived keys -/

section Setup

open DigestBudgets (ClassBound StateBound)

variable {D}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_noBad_bind {α β : Type} {post : β → (Seed → Prop) → Prop}
    {p : PartyM (RoSpec hs C) C E RealSpec α}
    {f : α → PartyM (RoSpec hs C) C E RealSpec β} {Q : Seed → Prop} (h : NoBad D
        (fun _ _ => False) p)
    (hf : ∀ a Q', (∀ k, Q k → Q' k) → PSafe prims D post (f a) Q') :
    PSafe prims D post (p >>= f) Q :=
  psafe_bind prims D _ _ _ _ (psafe_of_noBad prims h _ Q (fun _ _ h => h.elim) hf)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A derive call of a PRSS setup adds its key. -/
theorem psafe_derive (post : Seed → (Seed → Prop) → Prop) (kind : KeyKind) (parts : List Seed)
    (Q : Seed → Prop) (h : ∀ v Q', (∀ k, Q k → Q' k) → Q' v → post v Q') :
    PSafe prims D post (Dkg.localStep (prims.hash.derive .prss kind parts) : PartyM
        (RoSpec hs C) C E RealSpec _) Q := by
  unfold PSafe
  rw [show prims.hash.derive .prss kind parts = liftComp (roSetup prims (.derive .prss kind parts))
    (LocalSpec hs C) from liftStreams_setupCall prims _ rfl]
  change SafeThen prims D _ (liftM (OracleSpec.query (spec := PartySpec (RoSpec hs C) C E RealSpec)
    (.inl (.inl (.inr (.inl (prims.setupCell (.derive .prss kind parts))))))) >>= fun u =>
      pure (some (prims.setupEquiv _ u))) Q
  rw [safeThen_query_bind]
  exact ⟨fun h' => h', fun u a ha => by
    cases ha
    exact h _ _ (fun k hk => Or.inl hk) (Or.inr ⟨kind, parts, rfl, rfl⟩)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem psafe_mapM {γ β : Type} (g : γ → PartyM (RoSpec hs C) C E RealSpec β) (R : γ → β →
    (Seed → Prop) → Prop)
    (hR : ∀ a b P P', (∀ k, P k → P' k) → R a b P → R a b P')
    (hg : ∀ a Q, PSafe prims D (fun b Q' => R a b Q') (g a) Q) :
    ∀ (l : List γ) (Q : Seed → Prop),
      PSafe prims D (fun bs Q' => List.Forall₂ (fun a b => R a b Q') l bs) (l.mapM g) Q
  | [], Q => by
    rw [List.mapM_nil]
    exact (psafe_pure prims D _ _ _).2 List.Forall₂.nil
  | a :: l, Q => by
    rw [List.mapM_cons]
    refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun b P P' hP hb => ?_) _
      (fun _ hk => hk) (hg a Q))
    refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun bs P₁ P₂ hP₁ hbs => ?_) _
      (fun _ hk => hk) (PSafe.grow prims D (psafe_mapM g R hR hg l P')))
    exact (psafe_pure prims D _ _ _).2 (List.Forall₂.cons (hR a b P P₂ (fun k hk => hP₁ k (hbs.1 k
        (hP k hk))) hb)
      (List.Forall₂.imp (fun x y h => hR x y P₁ P₂ hP₁ h) hbs.2))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_bind' {γ β : Type} (oa : OracleComp (LocalSpec hs C) γ) (ob : γ → OracleComp
    (LocalSpec hs C) β) :
    (Dkg.localStep (oa >>= ob) : PartyM (RoSpec hs C) C E RealSpec β) =
      Dkg.localStep oa >>= fun a => Dkg.localStep (ob a) := by
  simp only [Dkg.localStep, liftComp_bind]
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_lift]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_pure' {γ : Type} (a : γ) :
    (Dkg.localStep (pure a : OracleComp (LocalSpec hs C) γ) : PartyM
        (RoSpec hs C) C E RealSpec γ) = pure a := by
  simp [Dkg.localStep]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localStep_mapM' {γ β : Type} (f : γ → OracleComp (LocalSpec hs C) β) :
    ∀ l : List γ, (Dkg.localStep (l.mapM f) : PartyM (RoSpec hs C) C E RealSpec _) =
      l.mapM fun a => Dkg.localStep (f a)
  | [] => by simp only [List.mapM_nil, localStep_pure']
  | a :: l => by
    simp only [List.mapM_cons, localStep_bind', localStep_mapM' f l, localStep_pure']

theorem list_forall₂_getD {γ β : Type} {R : γ → β → Prop} {l : List γ} {bs : List β}
    (h : List.Forall₂ R l bs)
    (n : ℕ) (hn : n < l.length) (d : β) : R l[n] (bs.getD n d) := by
  have h' := List.forall₂_iff_get.1 h
  have hn' : n < bs.length := h'.1 ▸ hn
  rw [List.getD_eq_getElem _ _ hn']
  exact h'.2 n hn hn'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `deriveKeys` of a PRSS setup gives each held term key and each pair key as the answer of a
derive call. -/
theorem psafe_deriveKeys (i : C.Party) (view : C.Party → Parts C) (Q : Seed → Prop) :
    PSafe prims D (fun keys Q' => ∀ key, KeysOf i (SetupAgree.prssOf keys) key → Q' key)
      (Dkg.localStep (deriveKeys prims.hash .prss i view) : PartyM
          (RoSpec hs C) C E RealSpec _) Q := by
  unfold deriveKeys
  simp only [reduceCtorEq, ↓reduceIte, localStep_bind', localStep_pure', pure_bind,
      localStep_mapM']
  refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun term P P' hP hterm => ?_) _
    (fun _ hk => hk)
    (psafe_mapM prims _ (fun T b Q' => i ∈ C.holders T → Q' b)
      (fun _ _ P P' hP h hT => hP _ (h hT)) (fun T Q => ?_) C.terms Q))
  · refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun pair P₁ P₂ hP₁ hpair => ?_) _
      (fun _ hk => hk)
      (PSafe.grow prims D (psafe_mapM prims _ (fun j b Q' => j ≠ i → Q' b)
        (fun _ _ P P' hP h hj => hP _ (h hj)) (fun j Q => ?_) C.parties P')))
    · rw [psafe_pure]
      rintro key ⟨name, (⟨T, hT, -, rfl⟩ | ⟨j, hj, -, rfl⟩)⟩
      · have hmem : T ∈ C.terms := by simp [Committee.terms]
        have h := list_forall₂_getD hterm (C.terms.idxOf T) (List.idxOf_lt_length_of_mem hmem)
          zeroSeed
        rw [List.getElem_idxOf] at h
        exact hP₁ _ (hpair.1 _ (hP _ (h hT)))
      · have h := list_forall₂_getD hpair.2 j.val (by rw [SetupAgree.parties_length]; exact j.2)
          zeroSeed
        rw [SetupAgree.parties_getElem] at h
        exact hP₁ _ (h hj)
    · split
      · rename_i hji
        exact (psafe_pure prims D _ _ _).2 fun h => absurd hji h
      · exact psafe_derive prims _ _ _ Q fun v Q' _ hv _ => hv
  · split_ifs with hT
    · exact psafe_derive prims _ _ _ Q fun v Q' _ hv _ => hv
    · exact (psafe_pure prims D _ _ _).2 fun h => absurd h hT

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The PRSS setup of an operator ends with keys that its own derive calls gave. -/
theorem psafe_prssSetup (i : C.Party) (Q : Seed → Prop) :
    PSafe prims D (fun prss Q' => ∀ key, KeysOf i prss key → Q' key) (prssSetup prims.hash i :
      PartyM (RoSpec hs C) C E RealSpec _) Q := by
  have hne : phaseClass .prss ≠ HashClass.stream := by decide
  unfold prssSetup prssSetupWith
  simp only [commitRevealEcho_eq, bind_assoc, pure_bind]
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.localStep
      (DigestBudgets.liftComp_prob_bound prims .stream _))) fun own Q1 _ => ?_
  refine psafe_noBad_bind prims (noBad_localStep prims (noCall_mapM _ _ _ fun j =>
      DigestBudgets.noCall_setup prims (.commit .prss _ _ _) _ rfl hne)) fun commitments Q2 _ => ?_
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.exchange _))
    fun committed Q3 _ => ?_
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.exchange _))
    fun revealed Q4 _ => ?_
  refine psafe_noBad_bind prims (noBad_localStep prims (noCall_mapM _ _ _ fun j =>
      DigestBudgets.noCall_setup prims (.commit .prss _ _ _) _ rfl hne)) fun opens Q5 _ => ?_
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.require _))
    fun _ Q6 _ => ?_
  refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun keys P P' hP hkeys => ?_) _
    (fun _ hk => hk) (psafe_deriveKeys prims i _ Q6))
  refine psafe_noBad_bind prims (noBad_localStep prims (noCall_mapM _ _ _ fun j =>
      DigestBudgets.noCall_setup prims (.sharedKeys .prss _) _ rfl hne)) fun shared Q7 h7 => ?_
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.exchange _))
    fun received Q8 h8 => ?_
  refine psafe_noBad_bind prims (NoBad.of_class prims (DigestBudgets.ClassBound.require _))
    fun _ Q9 h9 => ?_
  obtain ⟨a, term, pair⟩ := keys
  exact (psafe_pure prims D _ _ _).2 fun key hk => h9 _ (h8 _ (h7 _ (hP _ (hkeys key hk))))

end Setup

/-! ## The programs of a ceremony and of a tree -/

section Trees

open DigestBudgets (ClassBound StateBound signHash)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

variable {D} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
    (settings : Settings)

/-- A program on a state that draws only under keys that its own derive calls gave, from each state
and each set of keys, for each end condition that always holds. -/
def SOk {σ α : Type} (p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α) : Prop :=
  ∀ (post : α × σ → (Seed → Prop) → Prop) s Q, (∀ a Q', post a Q') → PSafe prims D post (p.run s) Q

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem SOk.bind {σ α β : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    {f : α → StateT σ (PartyM (RoSpec hs C) C E RealSpec) β}
    (h : SOk prims (D := D) p) (hf : ∀ a, SOk prims (D := D) (f a)) :
    SOk prims (D := D) (p >>= f) := by
  intro post s Q hpost
  rw [StateT.run_bind]
  exact psafe_bind prims D _ _ _ _ (h _ s Q fun a Q' => hf a.1 post a.2 Q' hpost)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem SOk.of_noBad {σ α : Type} {p : StateT σ (PartyM (RoSpec hs C) C E RealSpec) α}
    (h : NoBadS D (fun _ _ => False) p) :
    SOk prims (D := D) p :=
  fun post s Q hpost => psafe_of_noBad prims (h s) post Q (fun _ _ h => h.elim) fun a Q' _ =>
    hpost a Q'

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem SOk.pure {σ α : Type} (a : α) : SOk prims (D := D) (Pure.pure a : StateT σ (PartyM
    (RoSpec hs C) C E RealSpec) α) :=
  SOk.of_noBad prims (NoBadS.pure a)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony is its PRSS setup and then a program that draws only under the keys of that
setup. -/
theorem ceremonyRun_split (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    ∃ f : PrssKeys C → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List
        (List Bit))),
      ceremonyRun (signHash prims) K circuits settings
          (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs =
        StateT.lift (prssSetup prims.hash i) >>= f ∧ ∀ prss, NoBadS D (NameKey i prss) (f prss) := by
  unfold ceremonyRun
  rw [show prssSetup (E := E) (G := RealSpec) (signHash prims) = prssSetup prims.hash from
    prssSetup_withLanes]
  refine ⟨_, rfl, fun prss s => ?_⟩
  dsimp only
  unfold batched
  refine NoBadS.bind (NoBadS.mapM _ (fun batch => ?_) _) (fun _ => NoBadS.pure _) s
  refine NoBadS.bind (NoBadS.of_state prims (StateBound.get (prims := prims) (c := .stream)))
    fun lk => ?_
  rcases lk with ⟨label, k⟩
  refine NoBadS.bind (NoBadS.lift (NoBad.of_class prims ((DigestBudgets.ClassBound.mapM _ 0
    (fun job => DigestBudgets.inputShares_bound prims _ (by decide) job) _).mono
        (by simp)))) fun inputs => ?_
  refine NoBadS.bind (NoBadS.lift (runJobs_noBad prims K ⟨i, keys, prss⟩ _ _ _ _)) fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact NoBadS.bind (NoBadS.of_state prims (StateBound.set _)) fun _ => NoBadS.pure _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- One ceremony draws only under the keys of its own PRSS setup. -/
theorem ceremonyRun_ok (i : C.Party) (keys : Tsig.Keys C) (jobs : List Job) :
    SOk prims (D := D) (ceremonyRun (signHash prims) K circuits settings
      (fun ctx _ _ => realRunBuildingBlocks (signHash prims) K ctx settings.mode) i keys jobs :
      StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) _) := by
  intro post s Q hpost
  obtain ⟨f, hf, hnb⟩ := ceremonyRun_split prims (D := D) K circuits settings i keys jobs
  rw [hf, StateT.run_bind, StateT.run_lift, bind_assoc]
  simp only [pure_bind]
  refine psafe_bind prims D _ _ _ _ (PSafe.mono prims D (fun prss P P' hP hprss => ?_) _
    (fun _ hk => hk) (psafe_prssSetup prims i Q))
  exact psafe_of_noBad prims (hnb prss s) post P' (fun N k hk => hP k
      (hprss k ⟨N, hk⟩)) fun a Q' _ => hpost a Q'

variable (D) in
/-- A computation of a ceremony that draws only under keys that its own derive calls gave. -/
def Safe (α : Type) : Type :=
  {x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α // SOk prims (D := D) x}

variable (D) in
/-- The computation of an element of `Safe`. -/
def safeVal {α : Type} (x : Safe (E := E) prims D α) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α :=
  x.1

variable (D) in
/-- The element of `Safe` of a computation with `SOk`. -/
def safeMk {α : Type} (x : StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) α)
    (h : SOk prims (D := D) x) : Safe (E := E) prims D α :=
  ⟨x, h⟩

instance : Monad (Safe (E := E) prims D) where
  pure a := ⟨pure a, SOk.pure prims a⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, SOk.bind prims x.2 fun a => (f a).2⟩

instance : LawfulMonad (Safe (E := E) prims D) := LawfulMonad.mk'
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

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
variable (D) in
/-- A computation of a ceremony with no call in class `stream` draws under no key. -/
def quietSafe {α : Type} (x : DigestBudgets.Quiet (E := E) prims .stream α) :
    Safe (E := E) prims D α :=
  ⟨x.1, SOk.of_noBad prims (NoBadS.of_state prims x.2)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
variable (D) in
/-- The ceremony hash with the lanes hash `signLanes` as computations that draw under no key. -/
def safeHash : Tsig.Hash C (Safe (E := E) prims D) :=
  mapHash (quietSafe prims D) (DigestBudgets.quietHash (E := E) prims (GameCount.signLanes prims)
    (show HashClass.stream ≠ .signing by decide) fun x =>
      DigestBudgets.noCall_of_onlySign prims (show HashClass.stream ≠ .signing by decide)
        (GameCount.onlySign_signLanes prims x))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- The ceremonies of a tree on a hash of computations that draw under no key draw only under
derived keys. -/
theorem ceremonyOutput_ok (H : Tsig.Hash C (Safe (E := E) prims D)) (publicParam : PublicParam)
    (run : List Job → StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E RealSpec) (Option (List (List Bit))))
    (hrun : ∀ jobs, SOk prims (D := D) (run jobs)) (held : HeldTop) (tree : Tree) :
    SOk prims (D := D) (ceremonyOutput (mapHash (safeVal prims D) H) publicParam run held tree) := by
  have h : SOk prims (D := D) (safeVal prims D (ceremonyOutput H publicParam
      (fun jobs => safeMk prims D (run jobs) (hrun jobs)) held tree)) :=
    (ceremonyOutput H publicParam (fun jobs => safeMk prims D (run jobs) (hrun jobs)) held tree).2
  rw [ceremonyOutput_map_monad (m := Safe (E := E) prims D) (safeVal prims D) (fun _ => rfl)
    (fun _ _ => rfl) (hash := H)] at h
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in a run of a tree draws only under keys that its own derive calls
gave. -/
theorem treeProgram_safe (i : C.Party) (operator : OperatorState C) (tree : Tree) :
    SafeThen prims D (fun _ _ => True) (treeProgram prims.hash K circuits settings i operator
      tree).run fun _ => False := by
  rw [← treeProgram_withLanes (GameCount.lanesAgree_signLanes prims) K circuits settings]
  have hnew : ∀ keys held tree, PSafe prims D (fun _ _ => True) (newTree (signHash prims) K circuits
      settings i keys held tree) fun _ => False := by
    intro keys held tree
    have hout := ceremonyOutput_ok prims (safeHash prims D) keys.publicParam _
      (fun jobs => ceremonyRun_ok prims K circuits settings i keys jobs) held tree
    unfold newTree newTreeWith StateT.run'
    rw [ceremonyHash_withLanes, map_eq_bind_pure_comp, bind_assoc]
    refine psafe_bind prims D _ _ _ _ (hout _ _ _ fun a Q' => ?_)
    simp only [Function.comp_apply, pure_bind]
    split
    · exact (psafe_pure prims D _ _ _).2 trivial
    · exact psafe_failure prims D _ _
  refine SafeThen.imp prims D (fun _ _ _ => trivial) _ (?_ : PSafe prims D (fun _ _ => True) _ _)
  cases tree with
  | top =>
    rcases hk : operator.keys with _ | keys
    · simp only [treeProgram, hk]
      exact psafe_failure prims D _ _
    · simp only [treeProgram, hk]
      exact hnew _ _ _
  | bottom b =>
    rcases hk : operator.keys with _ | keys <;> rcases ht : operator.top with _ | top
    · simp only [treeProgram, hk]
      exact psafe_failure prims D _ _
    · simp only [treeProgram, hk]
      exact psafe_failure prims D _ _
    · simp only [treeProgram, hk, ht]
      exact psafe_failure prims D _ _
    · simp only [treeProgram, hk, ht]
      exact hnew _ _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The program of an operator in one ceremony draws only under keys that its own derive calls
gave. -/
theorem ceremonyProgram_safe (i : C.Party) {σ : Type} (c : CeremonyStart C σ) :
    SafeThen prims D (fun _ _ => True) (ceremonyProgram prims K circuits settings i c).run
      fun _ => False := by
  refine SafeThen.imp prims D (fun _ _ _ => trivial) _ (?_ : PSafe prims D (fun _ _ => True) _ _)
  unfold ceremonyProgram
  split
  · have e : (fun (ctx : Context C) (_ : ℕ) (_ : List Job) =>
        realRunBuildingBlocks (G := RealSpec) prims.hash K ctx settings.mode) =
        fun ctx _ _ => realRunBuildingBlocks (G := RealSpec) (signHash prims) K ctx
          settings.mode := by
      funext ctx _ _
      exact (realRunBuildingBlocks_withLanes (h := prims.hash) (L := GameCount.signLanes prims) K
        ctx settings.mode).symm
    rw [e, ← ceremonyRun_withLanes (h := prims.hash) (L := GameCount.signLanes prims)]
    refine psafe_bind prims D _ _ _ _ (ceremonyRun_ok prims K circuits settings i _ _ _ _ _
      fun p Q' => ?_)
    rcases p with ⟨_ | outputs, counters⟩
    · exact psafe_failure prims D _ _
    · exact (psafe_pure prims D _ _ _).2 trivial
  · exact psafe_failure prims D _ _

end Trees

end Draws

/-! ## The provenance in one ceremony and in a run of a tree -/

section Leaves

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E]

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- One ceremony keeps the provenance of the hidden keys, also when an operator aborts. -/
theorem ceremonyProvenance : CeremonyProvenance prims K circuits settings := by
  intro D net rounds c world hw r hr
  exact Draws.executePhase_keepsProvenance prims D net rounds c.adversary _
    (fun i _ => Draws.ceremonyProgram_safe prims K circuits settings i c) world hw r hr

/-- The phase of a run of a tree keeps the provenance of the hidden keys, also when an operator
aborts. -/
theorem treePhaseProvenance : TreePhaseProvenance prims K circuits settings := by
  intro D net tree s
  exact Draws.executePhase_keepsProvenance prims D net _ s.adversary _
    (fun i _ => Draws.treeProgram_safe prims K circuits settings i (s.operators i) tree)

end Leaves

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
