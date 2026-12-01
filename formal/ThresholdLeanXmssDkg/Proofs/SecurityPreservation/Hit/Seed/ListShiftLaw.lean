module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.ListShiftAlias

/-!
# The law of the round-2 mail from a change of the honest commit cells

`midShiftLaw_of_commit` proves `MidShiftLaw` from `MidCommitLaw`.
`listPreAt` is `listPre` with the commit cells of the honest operators as a parameter.
On parts with a hidden term `T'` shifted, `listPre` is `listPreAt` on the unshifted parts with
the commit cells of the shifted parts.
`listPreAt` makes no free call at a hidden cell, so `compWorld` runs it as `loggedWorld`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

attribute [local irreducible] MonadAttach.support

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

section Hidden

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C)

/-- A free call of `H` at a hidden cell. -/
def HiddenFree : (WorldSpec (RoSpec hs C)).Domain → Prop := fun t => ∃ q, t = .inr (.inr
    (.inl q)) ∧ HiddenCell prims D parts q

theorem compWorld_of_not_hiddenFree (seed : C.Term → Seed) (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ HiddenFree prims D parts t) : compWorld prims D parts seed t = loggedWorld prims D t :=
  compWorld_of_ne prims D parts seed t fun q e => by
    subst e
    unfold hiddenTermOf
    split_ifs with h
    · exact absurd ⟨q, rfl, h⟩ ht
    · rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_counted_hidden {α : Type} (oa : OracleComp (SimulatorSpec (RoSpec hs C)) α) :
    NoCall (HiddenFree prims D parts) (counted oa) := by
  rw [noCall_iff]
  induction oa using OracleComp.inductionOn with
  | pure a => simp [counted]
  | query_bind t k ih =>
    have e : counted (liftM (OracleSpec.query t) >>= k) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inl t)) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u => counted (k u) := by
      unfold counted
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    have ht : ¬ HiddenFree prims D parts (.inl t) := by
      rintro ⟨q, e, -⟩
      cases e
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht, fun u => by simpa [ht] using ih u⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_free_liftComp_hidden {α : Type} (X : OracleComp (RoSpec hs C) α)
    (h : NoCall (fun t : (RoSpec hs C).Domain => ∃ q, t = .inl q ∧ HiddenCell prims D parts q) X) :
    NoCall (HiddenFree prims D parts) (free (liftComp X (LocalSpec hs C))) := by
  rw [noCall_iff] at h ⊢
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ ∃ q, t = .inl q ∧ HiddenCell prims D parts q := h.1.resolve_right (by omega)
    have ht' : ¬ HiddenFree prims D parts (.inr (.inr t)) := by
      rintro ⟨q, e, hq⟩
      cases e
      exact ht ⟨q, rfl, hq⟩
    have e : free (liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inr t))) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u =>
          free (liftComp (k u) (LocalSpec hs C)) := by
      rw [liftComp_bind, ThresholdLeanXmss.Dkg.free_bind]
      rfl
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht', fun u => by simpa [ht'] using ih u (by simpa [ht] using h.2 u)⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_free_liftComp_prob {α : Type} (X : ProbComp α) :
    NoCall (HiddenFree prims D parts) (free (liftComp X (LocalSpec hs C))) := by
  rw [noCall_iff]
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have ht' : ¬ HiddenFree prims D parts (.inr (.inl t)) := by
      rintro ⟨q, e, -⟩
      cases e
    have e : free (liftComp (liftM (OracleSpec.query t) >>= k) (LocalSpec hs C)) =
        (liftM ((WorldSpec (RoSpec hs C)).query (.inr (.inl t))) : OracleComp (WorldSpec
            (RoSpec hs C)) _) >>= fun u =>
          free (liftComp (k u) (LocalSpec hs C)) := by
      rw [liftComp_bind, ThresholdLeanXmss.Dkg.free_bind]
      rfl
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl ht', fun u => by simpa [ht'] using ih u⟩

end Hidden

/-! ## The list program with the commit cells as a parameter -/

section At

variable (prims : Primitives hs C) (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)

/-- `listPre` with the commit cells `commitAt` of the honest operators. -/
def listPreAt (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (commitAt : C.Party → C.Party → SetupQuery C) : OracleComp
        (WorldSpec (RoSpec hs C)) (ListMid hs C E net.State) :=
  commitDrawsAt prims D commitAt >>= fun commitments =>
  observe (net.round state (commitMail D commitments)) >>= fun r =>
  programBlock prims D (early ++ r.2) r.1.2 publicParam dealt parts >>= fun _ =>
  if ∀ i, i ∉ D.1 → revealReady (commitInbox D commitments r.1.2) i = none then pure
      (commitments, r, none) else
  counted (ofLocal (net.round r.1.1 (levelMail D (revealReady (commitInbox D commitments r.1.2))
    (fun i _ => revealOutbox .seedGen i (parts i))))) >>= fun r2 => pure (commitments, r, some r2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem listPre_eq_at (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) :
    listPre prims D net state early publicParam dealt parts = listPreAt prims D net state early
        publicParam dealt parts (commitAddress parts) :=
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On the parts with the term parts of a hidden term shifted, `listPre` is `listPreAt` on the
unshifted parts with the commit cells of the shifted parts. -/
theorem listPre_shift (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (T : C.Term) (c : C.Party → Seed) (hT : ¬ KnownTo D.1 T) :
    listPre prims D net state early publicParam dealt (shiftAll T c parts) =
      listPreAt prims D net state early publicParam dealt parts (commitAddress
          (shiftAll T c parts)) := by
  have hblock : ∀ (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E)),
      programBlock prims D log sent publicParam dealt (shiftAll T c parts) =
        programBlock prims D log sent publicParam dealt parts := by
    intro log sent
    rw [programBlock_eq_view, programBlock_eq_view]
    refine programBlockView_congr prims D publicParam dealt _ _ (fun i j => ?_) (fun i j m => ?_)
        (fun i j T' hT' => ?_)
    · split_ifs <;> rfl
    · split_ifs
      · rfl
      · exact shiftAll_pair T c parts j m
    · split_ifs
      · rfl
      · exact SeedNormal.shiftAll_term_ne T T' c parts j (known_ne D T T' hT hT')
  have hmail : ∀ d : C.Party → Option Unit, levelMail D d (fun i _ => revealOutbox
      (E := E) .seedGen i (shiftAll T c parts i)) =
      levelMail D d (fun i _ => revealOutbox .seedGen i (parts i)) := by
    intro d
    funext c' i
    unfold levelMail
    split_ifs with h
    · rcases d i with _ | x
      · rfl
      · dsimp only
        unfold revealOutbox
        split_ifs
        · rfl
        · rw [revealTo_shiftAll T c parts i c' fun hc => hT ⟨c', h.1, hc⟩]
    · rfl
  unfold listPre listPreAt
  rw [show commitDraws prims D (shiftAll T c parts) = commitDrawsAt prims D (commitAddress
      (shiftAll T c parts)) from rfl]
  refine bind_congr fun commitments => bind_congr fun r => ?_
  rw [hblock, hmail]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem noCall_listPreAt (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C)
    (parts parts' : C.Party → Parts C) (commitAt : C.Party → C.Party → SetupQuery C)
    (h : ∀ i j, ¬ HiddenCell prims D parts' (prims.setupCell (commitAt i j))) :
    NoCall (HiddenFree prims D parts') (listPreAt prims D net state early publicParam dealt parts
        commitAt) := by
  unfold listPreAt
  refine noCall_bind _ ?_ fun commitments => noCall_bind _ ?_ fun r => noCall_bind _ ?_ fun _ => ?_
  · unfold commitDrawsAt
    refine noCall_sequenceFin _ _ fun i => ?_
    split_ifs
    · exact noCall_pure _ _
    · rw [← liftComp_mapM]
      refine noCall_free_liftComp_hidden prims D parts' _ (noCall_mapM _ _ _ fun j => ?_)
      unfold roSetup
      refine noCall_map _ _ (noCall_query _ _ ?_)
      rintro ⟨q, e, hq⟩
      cases e
      exact h i j hq
  · rw [observe_eq]
    exact noCall_counted_hidden prims D parts' _
  · rw [programBlock_eq_view]
    unfold programBlockView
    refine noCall_bind _ (noCall_free_liftComp_prob prims D parts' _) fun high =>
      noCall_bind _ (noCall_counted_hidden prims D parts' _) fun _ => noCall_bind _ ?_ fun _ =>
          noCall_bind _ ?_ fun _ =>
        noCall_pure _ _
    · refine noCall_mapM _ _ _ fun T => ?_
      split
      · exact noCall_counted_hidden prims D parts' _
      · exact noCall_pure _ _
    · refine noCall_mapM _ _ _ fun j => noCall_mapM _ _ _ fun i => ?_
      split_ifs
      · exact noCall_counted_hidden prims D parts' _
      · exact noCall_pure _ _
  · split_ifs
    · exact noCall_pure _ _
    · exact noCall_bind _ (noCall_counted_hidden prims D parts' _) fun _ => noCall_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_commitAddress (parts parts' : C.Party → Parts C) (i j : C.Party) :
    ¬ HiddenCell prims D parts' (prims.setupCell (commitAddress parts i j)) :=
  not_hiddenCell_commit prims D parts' _ _ _

/-- `compWorld` runs `listPreAt` with commit cells as `loggedWorld` does. -/
theorem compWorld_listPreAt (seed : C.Term → Seed) (state : net.State) (early : CallLog hs)
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
        (parts parts' commitParts : C.Party → Parts C) :
    simulateQ (compWorld prims D parts' seed) (listPreAt prims D net state early publicParam dealt
        parts (commitAddress commitParts)) =
      simulateQ (loggedWorld prims D) (listPreAt prims D net state early publicParam dealt parts
          (commitAddress commitParts)) :=
  simulateQ_congr_of_noCall (HiddenFree prims D parts') _ _ (compWorld_of_not_hiddenFree prims D
      parts' seed) _
    (noCall_listPreAt prims D net state early publicParam dealt parts parts' _
      (not_hiddenCell_commitAddress prims D commitParts parts'))

end At

/-! ## The statement and the glue -/

section Glue

variable (prims : Primitives hs C)

/-- Take two families of commit cells that agree for each corrupt receiver and that are commit
cells of the seed generation for each honest pair. From each state, they give one law of the
round-2 mail of `listPreAt` in `loggedWorld`. -/
def MidCommitLaw : Prop :=
  ∀ (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
      (early : CallLog hs)
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C)
    (commitAt commitAt' : C.Party → C.Party → SetupQuery C) (s : LogState hs C),
    (∀ i j, i ∉ D.1 → j ∈ D.1 → commitAt i j = commitAt' i j) →
    (∀ i j, i ∉ D.1 → j ∉ D.1 → ∃ r r', commitAt i j = .commit .seedGen i j r ∧ commitAt' i j =
        .commit .seedGen i j r') →
    (fun z : ListMid hs C E net.State × LogState hs C => z.1.2.2.map Prod.snd) <$>
        (simulateQ (loggedWorld prims D) (listPreAt prims D net state early publicParam dealt parts
            commitAt)).run s =ᵈ
      (fun z : ListMid hs C E net.State × LogState hs C => z.1.2.2.map Prod.snd) <$>
        (simulateQ (loggedWorld prims D) (listPreAt prims D net state early publicParam dealt parts
            commitAt')).run s

theorem shiftAll_shiftAll (T : C.Term) (c : C.Party → Seed) (parts : C.Party → Parts C) :
    shiftAll T c (shiftAll T c parts) = parts := by
  funext k
  simp only [shiftAll, shiftParts]
  congr 1
  · funext T'
    split_ifs <;> simp [seedXor_seedXor]

/-- `MidCommitLaw` gives `MidShiftLaw`. -/
theorem midShiftLaw_of_commit (law : MidCommitLaw (C := C) (E := E) prims) : MidShiftLaw (C := C)
    (E := E) prims := by
  intro D A T hT c
  unfold listMidRun
  rw [prefix_run]
  simp only [bind_assoc, pure_bind, map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b => ?_
  have hu := (evalDist_shiftAll T c).symm.bind_left (fun parts =>
    $ᵗ (C.Term → Seed) >>= fun seed =>
      (simulateQ (compWorld prims D parts seed)
        (listPre prims D A.net a.1.1 a.1.2 b.1 b.2.2 parts)).run a.2 >>= fun m =>
          (pure (m.1.2.2.map Prod.snd, shiftAll T c parts) :
            ProbComp (Option (C.Party → C.Party → Option (Msg E)) × (C.Party → Parts C))))
  rw [bind_map_left] at hu
  refine hu.trans (EvalDistEq.bind_right _ fun parts => EvalDistEq.bind_right _ fun seed => ?_)
  simp only [shiftAll_shiftAll]
  rw [listPre_shift prims D A.net a.1.1 a.1.2 b.1 b.2.2 parts T c hT, listPre_eq_at,
    compWorld_listPreAt, compWorld_listPreAt]
  have h := (law D A.net a.1.1 a.1.2 b.1 b.2.2 parts (commitAddress (shiftAll T c parts))
      (commitAddress parts) a.2
    (fun i j _ hj => by
      unfold commitAddress
      rw [revealTo_shiftAll T c parts i j fun hh => hT ⟨j, hj, hh⟩])
    (fun i j _ _ => ⟨_, _, rfl, rfl⟩)).map fun o => (o, parts)
  simp only [Functor.map_map] at h
  simpa [map_eq_bind_pure_comp, midMail] using h

end Glue

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
