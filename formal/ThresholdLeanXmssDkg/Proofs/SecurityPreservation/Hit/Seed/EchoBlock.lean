module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoCollide
public import ThresholdLeanXmssDkg.Proofs.Completeness.SeedGenEnd

/-!
# The block of round 2 in two passes

The local step of operator `j` in round 2 is `passOne`, with the open calls, the open test and the
derive calls, and then `passTwo`, with the shared key calls. The block of round 2 is `localBlock`
on the free copy. It makes no stream call, and pass 1 asks no shared key cell.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)]

/-! ## The two passes -/

section Passes

variable {E : Type} (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
  (committed : C.Party → Mail C E) (d : C.Party → Option Unit)
  (sent : C.Party → C.Party → Option (Msg E))

/-- The inbox of operator `j` in round 2. -/
abbrev blockInbox (j : C.Party) : Mail C E :=
  levelInbox D d (fun i _ => revealOutbox .seedGen i (parts i)) sent j

/-- The first part of the local step of operator `j` in round 2. It makes the open calls, the open
test and the derive calls. -/
def passOne (j : C.Party) : OracleComp (LocalSpec hs C) (Option (Seed × (C.Term → Seed) ×
    (C.Party → Seed))) :=
  if j ∈ D.1 then pure none else
  match d j with
  | none => pure none
  | some _ => if anyAbort (blockInbox D parts d sent j) then pure none else
      C.parties.mapM (fun k => liftComp (roSetup prims
          (openAddress D parts j (blockInbox D parts d sent j) k))
              (LocalSpec hs C)) >>= fun opens =>
      if openCheck .seedGen j (parts j) (committed j)
          (normRevealed D parts j (blockInbox D parts d sent j)) opens then
        deriveKeys prims.hash .seedGen j (normView D parts j (blockInbox D parts d sent j)) >>=
          fun keys => pure (some keys)
      else pure none

/-- The second part of the local step of operator `j` in round 2, the shared key calls. -/
def passTwo (j : C.Party) :
    Option (Seed × (C.Term → Seed) × (C.Party → Seed)) →
      OracleComp (LocalSpec hs C) (Option (SeedGenEchoData C))
  | none => pure none
  | some keys => C.parties.mapM (fun l => liftComp (roSetup prims (sharedAddress j l keys.2.1))
      (LocalSpec hs C)) >>= fun sh => pure (some (keys, sh))

/-- The block of round 2 on the local oracles. -/
def localBlock : OracleComp (LocalSpec hs C) (C.Party → Option (SeedGenEchoData C)) :=
  OverPermutation.sequenceFin fun j => passOne prims D parts committed d sent j >>= passTwo prims j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem revealBlock_eq :
    revealBlock prims D parts committed d sent = free (localBlock prims D parts committed d
        sent) := by
  unfold revealBlock localBlock
  rw [free_sequenceFin]
  congr 1
  funext j
  by_cases hj : j ∈ D.1
  · simp [passOne, hj, passTwo]
  rcases hd : d j with _ | u
  · simp [passOne, hj, hd, passTwo]
  by_cases ha : anyAbort (blockInbox D parts d sent j) = true
  · simp [passOne, hj, hd, ha, passTwo]
  simp only [passOne, hj, hd, ha, ite_false, Bool.false_eq_true, revealNext, bind_assoc, free_bind]
  refine bind_congr fun opens => ?_
  split_ifs
  · simp only [free_bind, bind_assoc, free_pure, pure_bind, passTwo]
  · simp only [free_pure, pure_bind, passTwo]

end Passes

/-! ## The calls of the two passes -/

section Calls

/-- A call of `H` that asks no cell with `P`.
A stream call is excluded. -/
def LocalAvoid (hs : OracleSpec ι) (P : ι → Prop) : (LocalSpec hs C).Domain → Prop
  | .inr (.inl q) => ¬ P q
  | .inr (.inr _) => False
  | .inl _ => True

/-- A call of `H` on the oracles of `H` and of the streams that asks no cell with `P`. -/
def RoAvoid (hs : OracleSpec ι) (P : ι → Prop) : (RoSpec hs C).Domain → Prop
  | .inl q => ¬ P q
  | .inr _ => False

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noStream_of_avoid (P : ι → Prop) (t : (LocalSpec hs C).Domain) (h : LocalAvoid hs P t) :
    NoStream t := by
  rcases t with n | q | x
  · trivial
  · trivial
  · exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem avoid_liftComp (P : ι → Prop) {α : Type} (R : OracleComp (RoSpec hs C) α)
    (hR : AllQueriesSatisfy R (RoAvoid hs P)) :
    AllQueriesSatisfy (liftComp R (LocalSpec hs C)) (LocalAvoid hs P) := by
  induction R using OracleComp.inductionOn with
  | pure a => simp only [liftComp_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hR
    rw [liftComp_bind]
    refine allQueriesSatisfy_bind ?_ fun a => ih a (hR.2 a)
    have e : liftComp (liftM (OracleSpec.query t) : OracleComp (RoSpec hs C) _) (LocalSpec hs C) =
        (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr t)) :
          OracleComp (LocalSpec hs C) _) := by
      simp
      rfl
    rw [e, allQueriesSatisfy_query_iff]
    rcases t with q | x
    · exact hR.1
    · exact hR.1

variable (prims : Primitives hs C) in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem avoid_roSetup (P : ι → Prop) (q : SetupQuery C) (hq : ¬ P (prims.setupCell q)) :
    AllQueriesSatisfy (roSetup prims q) (RoAvoid hs P) := by
  unfold roSetup
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind
    ((allQueriesSatisfy_query_iff (spec := RoSpec hs C) (.inl (prims.setupCell q)) _).2 hq)
    fun _ => allQueriesSatisfy_pure _ _

variable (prims : Primitives hs C) in
omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem avoid_liftComp_roSetup (P : ι → Prop) (q : SetupQuery C) (hq : ¬ P (prims.setupCell q)) :
    AllQueriesSatisfy (liftComp (roSetup prims q) (LocalSpec hs C)) (LocalAvoid hs P) :=
  avoid_liftComp P _ (avoid_roSetup prims P q hq)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem avoid_sequenceFin {α : Type} (Q : (LocalSpec hs C).Domain → Prop) :
    ∀ {n : ℕ} (f : Fin n → OracleComp (LocalSpec hs C) α), (∀ j, AllQueriesSatisfy (f j) Q) →
      AllQueriesSatisfy (OverPermutation.sequenceFin f) Q
  | 0, f, _ => by simp only [OverPermutation.sequenceFin]; exact allQueriesSatisfy_pure _ _
  | n + 1, f, hf => by
    simp only [OverPermutation.sequenceFin]
    exact allQueriesSatisfy_bind (hf 0) fun a => allQueriesSatisfy_bind
      (avoid_sequenceFin Q (fun j : Fin n => f j.succ) fun j => hf j.succ) fun _ =>
        allQueriesSatisfy_pure _ _

/-- A shared key cell of the seed generation. -/
def SharedCell (prims : Primitives hs C) (q : ι) : Prop :=
  ∃ L, q = prims.setupCell (.sharedKeys .seedGen L)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem avoid_deriveKeys {E : Type} (prims : Primitives hs C) (D : C.Coalition)
    (parts : C.Party → Parts C) (i : C.Party) (inbox : Mail C E) :
    AllQueriesSatisfy (deriveKeys prims.hash .seedGen i (normView D parts i inbox))
      (LocalAvoid hs (SharedCell prims)) := by
  rw [deriveKeys_normView]
  refine allQueriesSatisfy_bind (avoid_liftComp_roSetup prims _ _ fun ⟨L, h⟩ => by
    have := prims.setupCell_injective h; cases this) fun _ => ?_
  refine allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun T => ?_) _) fun _ => ?_
  · split_ifs
    · exact avoid_liftComp_roSetup prims _ _ fun ⟨L, h⟩ => by
        have := prims.setupCell_injective h; simp [termAddress] at this
    · exact allQueriesSatisfy_pure _ _
  refine allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun j => ?_) _) fun _ => allQueriesSatisfy_pure _ _
  split_ifs
  · exact allQueriesSatisfy_pure _ _
  · exact avoid_liftComp_roSetup prims _ _ fun ⟨L, h⟩ => by
      have := prims.setupCell_injective h; cases this

variable {E : Type} (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
  (committed : C.Party → Mail C E) (d : C.Party → Option Unit)
  (sent : C.Party → C.Party → Option (Msg E))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passOne_avoid (j : C.Party) :
    AllQueriesSatisfy (passOne prims D parts committed d sent j) (LocalAvoid hs
        (SharedCell prims)) := by
  unfold passOne
  by_cases hj : j ∈ D.1
  · rw [ite_eq_left hj]
    exact allQueriesSatisfy_pure _ _
  rw [ite_eq_right hj]
  rcases d j with _ | u
  · exact allQueriesSatisfy_pure _ _
  dsimp only
  by_cases ha : anyAbort (blockInbox D parts d sent j) = true
  · rw [ite_eq_left ha]
    exact allQueriesSatisfy_pure _ _
  rw [ite_eq_right ha]
  refine allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun k => ?_) _) fun opens => ?_
  · exact avoid_liftComp_roSetup prims _ _ fun ⟨L, h⟩ => by
      have := prims.setupCell_injective h; simp [openAddress] at this
  split_ifs
  · exact allQueriesSatisfy_bind (avoid_deriveKeys prims D parts j _) fun _ =>
      allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem passTwo_noStream (j : C.Party) (k : Option (Seed × (C.Term → Seed) × (C.Party → Seed))) :
    AllQueriesSatisfy (passTwo prims j k) (LocalAvoid hs (fun _ => False)) := by
  rcases k with _ | keys
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (ThresholdLeanXmssSecurity.DkgCompletenessProof.mapM_safe _ _ (fun l => avoid_liftComp_roSetup prims _ _ id) _)
      fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localBlock_noStream :
    AllQueriesSatisfy (localBlock prims D parts committed d sent) (NoStream (hs := hs)) := by
  unfold localBlock
  refine avoid_sequenceFin _ _ fun j => allQueriesSatisfy_bind ?_ fun k => ?_
  · exact (passOne_avoid prims D parts committed d sent j).mono fun t ht => noStream_of_avoid _ t ht
  · exact (passTwo_noStream prims j k).mono fun t ht => noStream_of_avoid _ t ht

end Calls

/-! ## The support facts -/

section Support

theorem forall₂_getD_idxOf {α β : Type} [BEq α] [LawfulBEq α] (R : α → β → Prop) (xs : List α)
    (ys : List β)
    (h : List.Forall₂ R xs ys) (x : α) (hx : x ∈ xs) (d : β) : R x (ys.getD (xs.idxOf x) d) := by
  rw [List.forall₂_iff_get] at h
  obtain ⟨hlen, hget⟩ := h
  have hl : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr hx
  have hl' : xs.idxOf x < ys.length := hlen ▸ hl
  have e := hget (xs.idxOf x) hl hl'
  simp only [List.get_eq_getElem, List.getElem_idxOf] at e
  rw [List.getD_eq_getElem _ _ hl']
  exact e

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)
    (seed : C.Term → Seed)

theorem compLocal_step_mono (t : (LocalSpec hs C).Domain) (c : hs.QueryCache) :
    ∀ z ∈ support ((compLocal prims D parts seed t).run c), c ≤ z.2 := by
  intro z hz
  rcases t with n | q | x
  · exact grows_localAnswer prims (.inl n) c z hz
  · rcases hT : hiddenTermOf prims D parts q with _ | T
    · rw [compLocal_none prims D parts seed hT] at hz
      exact grows_localAnswer prims _ c z hz
    · rw [compLocal_some prims D parts seed hT] at hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · exact grows_localAnswer prims (.inr (.inr x)) c z hz

theorem compLocal_run_mono {α : Type} (X : OracleComp (LocalSpec hs C) α) (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed) X).run c), c ≤ z.2 :=
  OracleComp.simulateQ_run_preservesInv _ (fun s => c ≤ s)
    (fun t s hs z hz => le_trans hs (compLocal_step_mono prims D parts seed t s z hz)) X c le_rfl

theorem hashAnswer_keep_other (q q' : ι) (hne : q' ≠ q) (c : hs.QueryCache) :
    ∀ z ∈ support ((prims.hashAnswer q).run c), z.2 q' = c q' := by
  intro z hz
  by_cases hf : IsFixed prims q
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hf
    rw [hashAnswer_of_isFixed prims hu, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · rw [hashAnswer_of_not_isFixed prims hf] at hz
    rcases hc : c q with _ | u
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hc] at hz
      erw [support_map, Set.mem_image] at hz
      obtain ⟨v, -, rfl⟩ := hz
      exact QueryCache.cacheQuery_of_ne _ _ hne
    · rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hc, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]

theorem compLocal_step_keep (P : ι → Prop) (t : (LocalSpec hs C).Domain) (ht : LocalAvoid hs P t)
    (c : hs.QueryCache) :
    ∀ z ∈ support ((compLocal prims D parts seed t).run c), ∀ q, P q → z.2 q = c q := by
  intro z hz q hq
  rcases t with n | q0 | x
  · have h : ∀ z ∈ support ((prims.localAnswer (.inl n)).run c), z.2 = c := by
      intro z hz
      simp only [Primitives.localAnswer, QueryImpl.add_apply_inl, unifFwdImpl,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    rw [h z hz]
  · rcases hT : hiddenTermOf prims D parts q0 with _ | T
    · rw [compLocal_none prims D parts seed hT] at hz
      exact hashAnswer_keep_other prims q0 q (fun e => ht (e ▸ hq)) c z hz
    · rw [compLocal_some prims D parts seed hT] at hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · exact absurd ht id

theorem compLocal_run_keep (P : ι → Prop) {α : Type} (X : OracleComp (LocalSpec hs C) α)
    (hX : AllQueriesSatisfy X (LocalAvoid hs P)) (c : hs.QueryCache) :
    ∀ z ∈ support ((simulateQ (compLocal prims D parts seed) X).run c), ∀ q, P q → z.2 q = c q := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro z hz q _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hX
    intro z hz q hq
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query,
      monadLift_self, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [ih p.1 (hX.2 p.1) p.2 z hz q hq, compLocal_step_keep prims D parts seed P t hX.1 c p hp q
        hq]

/-- A support fact of each step of a list, kept along the later steps, holds for the whole list. -/
theorem compLocal_mapM_support {β γ : Type} (f : β → OracleComp (LocalSpec hs C) γ)
    (Q : β → γ → hs.QueryCache → Prop)
    (hmono : ∀ x a c c', c ≤ c' → Q x a c → Q x a c')
    (hf : ∀ x c, ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
        (f x)).run c), Q x z.1 z.2) :
    ∀ (xs : List β) (c : hs.QueryCache), ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
        (xs.mapM f)).run c),
      List.Forall₂ (fun x a => Q x a z.2) xs z.1
  | [], c, z, hz => by
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
    rw [hz]
    exact List.Forall₂.nil
  | x :: xs, c, z, hz => by
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        support_bind,
      Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, r, hr, rfl⟩ := hz
    exact List.Forall₂.cons (hmono _ _ _ _ (compLocal_run_mono prims D parts seed _ _ r hr)
        (hf x c p hp))
      (compLocal_mapM_support f Q hmono hf xs p.2 r hr)

/-- A support fact of each step of a sequence, kept along the later steps, holds for the
sequence. -/
theorem compLocal_sequenceFin_support {γ : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp (LocalSpec hs C) γ) (Q : Fin n → γ → hs.QueryCache → Prop),
    (∀ j a c c', c ≤ c' → Q j a c → Q j a c') →
    (∀ j c, ∀ z ∈ support ((simulateQ (compLocal prims D parts seed) (f j)).run c), Q j z.1 z.2) →
    ∀ (c : hs.QueryCache), ∀ z ∈ support ((simulateQ (compLocal prims D parts seed)
        (OverPermutation.sequenceFin f)).run c),
      ∀ j, Q j (z.1 j) z.2
  | 0, f, Q, _, _, c, z, _, j => j.elim0
  | n + 1, f, Q, hmono, hf, c, z, hz, j => by
    simp only [OverPermutation.sequenceFin, simulateQ_bind, StateT.run_bind, simulateQ_pure,
        StateT.run_pure,
      support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, r, hr, rfl⟩ := hz
    cases j using Fin.cases with
    | zero => exact hmono 0 _ _ _ (compLocal_run_mono prims D parts seed _ _ r hr) (hf 0 c p hp)
    | succ j =>
      exact compLocal_sequenceFin_support (fun j : Fin n => f j.succ) (fun j => Q j.succ)
        (fun j => hmono j.succ) (fun j => hf j.succ) p.2 r hr j

end Support

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
