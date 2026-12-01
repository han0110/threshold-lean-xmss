module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStepCommitShift

/-!
# The pad of the honest pair cells does not change the suffix

`suffixAt_padCells` states that the pad `padCells (pairFamily D commitAt) π` does not change
`suffixAt x commitAt termAt`.
An honest receiver opens an honest commitment at the same cell, so its test compares two padded
answers. The mail to a corrupt receiver has no pad, and the rest asks no commit cell.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type}

/-! ## The pad on the local oracles -/

section Local

variable (prims : Primitives hs C) {κ : Type} (cell : κ → SetupQuery C) (π : κ → Seed)

/-- The seed of a setup call at `q` with the pad of its cell. -/
def padAdjF (q : SetupQuery C) (a : Seed) : Seed :=
  if h : ∃ p, cell p = q then seedXor a (π h.choose) else a

/-- The local oracles with the pad. -/
def localPadF : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C)) := fun t =>
  match t with
  | .inr (.inl c) => padAns prims cell π c <$>
      (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl c))) : OracleComp (LocalSpec hs C) _)
  | t => liftM (OracleSpec.query t)

/-- The random oracles with the pad. -/
def roPadF : QueryImpl (RoSpec hs C) (OracleComp (RoSpec hs C)) := fun t =>
  match t with
  | .inl c => padAns prims cell π c <$>
      (liftM (OracleSpec.query (spec := RoSpec hs C) (.inl c)) : OracleComp (RoSpec hs C) _)
  | t => liftM (OracleSpec.query t)

theorem padAdjF_of_not {q : SetupQuery C} (hq : ¬ ∃ p, cell p = q) : padAdjF cell π q = fun a => a := by
  funext a
  simp [padAdjF, hq]

theorem padAdjF_inj (q : SetupQuery C) (a b : Seed) : padAdjF cell π q a = padAdjF cell π q b ↔ a = b := by
  unfold padAdjF
  split_ifs with hf
  · constructor
    · intro h
      have := congrArg (seedXor · (π hf.choose)) h
      simpa [seedXor_seedXor] using this
    · rintro rfl
      rfl
  · exact Iff.rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem setupEquiv_padAns (hcell : Function.Injective cell) (q : SetupQuery C)
    (a : hs.Range (prims.setupCell q)) :
    prims.setupEquiv q (padAns prims cell π (prims.setupCell q) a) =
      padAdjF cell π q (prims.setupEquiv q a) := by
  unfold padAdjF
  split
  · rename_i h
    have hq := h.choose_spec
    generalize h.choose = p at hq ⊢
    subst hq
    rw [padAns_cell prims cell hcell]
    simp
  · rename_i h
    rw [padAns_of_not prims cell π (fun ⟨p, hp⟩ => h ⟨p, prims.setupCell_injective hp⟩)]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem roPadF_roSetup (hcell : Function.Injective cell) (q : SetupQuery C) :
    simulateQ (roPadF prims cell π) (roSetup prims q) = padAdjF cell π q <$> roSetup prims q := by
  rw [roSetup, simulateQ_map, simulateQ_HasQuery_query]
  change _ <$> (padAns prims cell π (prims.setupCell q) <$> _) = _
  rw [Functor.map_map, Functor.map_map]
  simp only [setupEquiv_padAns prims cell π hcell]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem padCells_counted {α : Type} (oa : OracleComp (SimulatorSpec (RoSpec hs C)) α) :
    simulateQ (padCells prims cell π) (counted oa) = counted oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by simp [padCells]) oa

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem padCells_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    simulateQ (padCells prims cell π) (free oa) = free (simulateQ (localPadF prims cell π) oa) := by
  unfold free
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | c | x
  · simp [padCells, localPadF]
  · simp [padCells, localPadF]
  · simp [padCells, localPadF]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localPadF_liftComp {α : Type} (oa : OracleComp (RoSpec hs C) α) :
    simulateQ (localPadF prims cell π) (liftComp oa (LocalSpec hs C)) =
      liftComp (simulateQ (roPadF prims cell π) oa) (LocalSpec hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, simulateQ_bind, liftComp_bind]
    simp only [ih]
    congr 1
    rcases t with c | x
    · change simulateQ (localPadF prims cell π) (query (spec := LocalSpec hs C) (.inr (.inl c))) = _
      rw [simulateQ_HasQuery_query, simulateQ_spec_query]
      simp [localPadF, roPadF]
      rfl
    · change simulateQ (localPadF prims cell π) (query (spec := LocalSpec hs C) (.inr (.inr x))) = _
      rw [simulateQ_HasQuery_query]
      rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localPadF_liftComp_prob {α : Type} (oa : ProbComp α) :
    simulateQ (localPadF prims cell π) (liftComp oa (LocalSpec hs C)) = liftComp oa (LocalSpec hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind]
    simp only [ih]
    congr 1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localPadF_roSetup (hcell : Function.Injective cell) (q : SetupQuery C) :
    simulateQ (localPadF prims cell π) (liftComp (roSetup prims q) (LocalSpec hs C)) =
      padAdjF cell π q <$> liftComp (roSetup prims q) (LocalSpec hs C) := by
  rw [localPadF_liftComp, roPadF_roSetup prims cell π hcell, liftComp_map]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localPadF_roSetup_of_not (hcell : Function.Injective cell) (q : SetupQuery C)
    (hq : ¬ ∃ p, cell p = q) :
    simulateQ (localPadF prims cell π) (liftComp (roSetup prims q) (LocalSpec hs C)) =
      liftComp (roSetup prims q) (LocalSpec hs C) := by
  rw [localPadF_roSetup prims cell π hcell, padAdjF_of_not cell π hq, id_map']

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localPadF_mapM (hcell : Function.Injective cell) {α : Type} (l : List α) (addr : α → SetupQuery C) :
    simulateQ (localPadF prims cell π) (l.mapM fun x => liftComp (roSetup prims (addr x)) (LocalSpec hs C)) =
      (fun r => List.zipWith (fun x a => padAdjF cell π (addr x) a) l r) <$>
        l.mapM fun x => liftComp (roSetup prims (addr x)) (LocalSpec hs C) := by
  rw [simulateQ_list_mapM]
  simp only [localPadF_roSetup prims cell π hcell]
  exact mapM_map_zipWith _ _ l

end Local

/-! ## The walk through the suffix -/

section Walk

variable (prims : Primitives hs C) (D : C.Coalition) (commitAt : C.Party → C.Party → SetupQuery C)
  (π : PairIndex C D → Seed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem levelRound_padCells (net : NetAdversary (RoSpec hs C) C E) {X Y β : Type} (fuel : ℕ)
    (state : net.State) (d : C.Party → Option X) (out : C.Party → X → Mail C E)
    (next : C.Party → X → Mail C E → OracleComp (LocalSpec hs C) (Option Y))
    (cont : ℕ → net.State → (C.Party → Option Y) →
      OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option β))) :
    simulateQ (padCells prims (pairFamily D commitAt) π) (levelRound D net fuel state d out next cont) =
      levelRound D net fuel state d out
        (fun j x inbox => simulateQ (localPadF prims (pairFamily D commitAt) π) (next j x inbox))
        (fun f s d' => simulateQ (padCells prims (pairFamily D commitAt) π) (cont f s d')) := by
  cases fuel with
  | zero => simp [levelRound]
  | succ fuel =>
    rw [levelRound, levelRound]
    by_cases hall : ∀ i, i ∉ D.1 → d i = none
    · rw [ite_eq_left hall, ite_eq_left hall, simulateQ_pure]
    rw [ite_eq_right hall, ite_eq_right hall, simulateQ_bind, padCells_counted]
    refine bind_congr fun r => ?_
    by_cases hpart : ∃ i, i ∉ D.1 ∧ d i = none
    · rw [ite_eq_left hpart, ite_eq_left hpart, simulateQ_pure]
    rw [ite_eq_right hpart, ite_eq_right hpart, simulateQ_bind, simulateQ_sequenceFin]
    congr 1
    congr 1
    funext j
    by_cases hj : j ∈ D.1
    · simp [hj]
    · simp only [hj, ite_false]
      rcases d j with _ | x
      · simp
      · dsimp only
        split_ifs
        · simp
        · rw [padCells_free]

/-- The commitments with the pad of their cells. -/
def padCF (c : C.Party → List Seed) : C.Party → List Seed :=
  fun i => List.zipWith (fun j a => padAdjF (pairFamily D commitAt) π (commitAt i j) a) C.parties (c i)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem commitDrawsAt_padCells (hshape : CommitShape commitAt) :
    simulateQ (padCells prims (pairFamily D commitAt) π) (commitDrawsAt prims D commitAt) =
      padCF D commitAt π <$> commitDrawsAt prims D commitAt := by
  unfold commitDrawsAt
  rw [simulateQ_sequenceFin, map_eq_bind_pure_comp,
    show (pure ∘ padCF D commitAt π : (C.Party → List Seed) → OracleComp (WorldSpec (RoSpec hs C)) _) =
      fun rs => pure fun i => (fun i r => List.zipWith (fun j a =>
        padAdjF (pairFamily D commitAt) π (commitAt i j) a) C.parties r) i (rs i) from rfl,
    ← sequenceFin_bind_pure]
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false, padCells_free,
      localPadF_mapM prims _ π (pairFamily_injective D hshape)]
    unfold free
    rw [simulateQ_map, map_eq_bind_pure_comp]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem length_commitDrawsAt (c : C.Party → List Seed) (hc : c ∈ support (commitDrawsAt prims D commitAt))
    (i : C.Party) (hi : i ∉ D.1) : (c i).length = C.parties.length := by
  have h := mem_support_sequenceFin_oc _ c hc i
  simp only [hi, ite_false] at h
  exact length_of_mem_support_mapM _ _ _ (support_simulateQ_subset _ _ h)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_family_corrupt (hshape : CommitShape commitAt) {q : SetupQuery C}
    (hq : ∃ p, pairFamily D commitAt p = q) {i j : C.Party} {r : List Seed}
    (e : q = .commit .seedGen i j r) : i ∉ D.1 ∧ j ∉ D.1 := by
  obtain ⟨⟨⟨i', j', b⟩, hi, hj⟩, rfl⟩ := hq
  obtain ⟨r', -, hc⟩ := hshape i' j'
  cases b <;> simp only [pairFamily, Bool.false_eq_true, ite_false, ite_true, hc, SetupQuery.commit.injEq,
    true_and] at e <;> obtain ⟨rfl, rfl, -⟩ := e <;> exact ⟨hi, hj⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_pairFamily (hshape : CommitShape commitAt) {q : SetupQuery C}
    (hq : ∀ i j r, q ≠ .commit .seedGen i j r) : ¬ ∃ p, pairFamily D commitAt p = q := by
  rintro ⟨⟨⟨i, j, _ | _⟩, _, _⟩, e⟩
  · obtain ⟨r, -, hc⟩ := hshape i j
    exact hq i j r (by rw [← e]; simp [pairFamily, hc])
  · exact hq i j [] (by rw [← e]; simp [pairFamily])

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem deriveAt_localPadF (hshape : CommitShape commitAt) (parts : C.Party → Parts C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hterm : ∀ i inbox T, ¬ ∃ p, pairFamily D commitAt p = termAt i inbox T) (i : C.Party) (inbox : Mail C E) :
    simulateQ (localPadF prims (pairFamily D commitAt) π) (deriveAt prims D parts termAt i inbox) =
      deriveAt prims D parts termAt i inbox := by
  have hcell := pairFamily_injective D hshape
  have hd : ∀ kind l, ¬ ∃ p, pairFamily D commitAt p = SetupQuery.derive .seedGen kind l := fun kind l =>
    not_pairFamily D commitAt hshape fun _ _ _ h => by cases h
  unfold deriveAt
  simp only [simulateQ_bind, simulateQ_pure, localPadF_roSetup_of_not prims _ π hcell _ (hd _ _),
    simulateQ_list_mapM, apply_ite (simulateQ (localPadF prims (pairFamily D commitAt) π)),
    apply_dite (simulateQ (localPadF prims (pairFamily D commitAt) π)),
    localPadF_roSetup_of_not prims _ π hcell _ (hterm _ _ _)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem revealNextAt_padCells (hshape : CommitShape commitAt) (parts : C.Party → Parts C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hterm : ∀ i inbox T, ¬ ∃ p, pairFamily D commitAt p = termAt i inbox T)
    (c : C.Party → List Seed) (hc : ∀ k, k ∉ D.1 → (c k).length = C.parties.length)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) (inbox : Mail C E) :
    simulateQ (localPadF prims (pairFamily D commitAt) π)
        (revealNextAt prims D parts commitAt termAt (commitInbox D (padCF D commitAt π c) sent) j inbox) =
      revealNextAt prims D parts commitAt termAt (commitInbox D c sent) j inbox := by
  have hcell := pairFamily_injective D hshape
  unfold revealNextAt
  rw [simulateQ_bind, localPadF_mapM prims _ π hcell, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun opens hopens => ?_
  have hlen := length_of_mem_support_mapM _ _ _ hopens
  have hcheck : openCheck .seedGen j (parts j) (commitInbox D (padCF D commitAt π c) sent j)
      (normRevealed D parts j inbox)
      (List.zipWith (fun k a => padAdjF (pairFamily D commitAt) π
        (if k ∈ D.1 ∨ k = j then openAddress D parts j inbox k else commitAt k j) a) C.parties opens) ↔
      openCheck .seedGen j (parts j) (commitInbox D c sent j) (normRevealed D parts j inbox) opens := by
    unfold openCheck
    refine forall_congr' fun k => imp_congr_right fun hkj => and_congr_right fun _ => ?_
    rw [getD_zipWith_parties _ _ hlen]
    by_cases hk : k ∈ D.1
    · have hnf : ¬ ∃ p, pairFamily D commitAt p = openAddress D parts j inbox k := fun hf =>
        (not_family_corrupt D commitAt hshape hf (openAddress_corrupt D parts j k inbox hk)).1 hk
      simp only [hk, true_or, ite_true, padAdjF_of_not _ _ hnf, commitInbox]
    · have hck := hc k hk
      simp only [hk, false_or, Ne.symm hkj, ite_false, commitInbox, commitOutbox, hkj, Msg.hashesOf, padCF,
        getD_zipWith_parties _ _ hck, List.cons.injEq, and_true]
      exact padAdjF_inj _ _ _ _ _
  by_cases h : openCheck .seedGen j (parts j) (commitInbox D c sent j) (normRevealed D parts j inbox) opens
  · rw [ite_eq_left (hcheck.2 h), ite_eq_left h]
    have hsk : ∀ l, ¬ ∃ p, pairFamily D commitAt p = SetupQuery.sharedKeys .seedGen l := fun l =>
      not_pairFamily D commitAt hshape fun _ _ _ h => by cases h
    simp only [simulateQ_bind, simulateQ_pure,
      deriveAt_localPadF prims D commitAt π hshape parts termAt hterm, simulateQ_list_mapM, sharedAddress,
      localPadF_roSetup_of_not prims _ π hcell _ (hsk _)]
  · rw [ite_eq_right (fun h' => h (hcheck.1 h')), ite_eq_right h]
    simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem programBlock_padCells (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    simulateQ (padCells prims (pairFamily D commitAt) π) (programBlock prims D log sent publicParam dealt parts) =
      programBlock prims D log sent publicParam dealt parts := by
  have hprog : ∀ (q : SetupQuery C) (v : Seed),
      simulateQ (padCells prims (pairFamily D commitAt) π) (programSeed prims q v) = programSeed prims q v :=
    fun q v => padCells_counted prims _ π _
  rw [programBlock_eq_view]
  simp only [programBlockView, simulateQ_bind, simulateQ_pure, simulateQ_list_mapM, padCells_free,
    localPadF_liftComp_prob, hprog, apply_dite (simulateQ (padCells prims (pairFamily D commitAt) π))]
  refine bind_congr fun high => bind_congr fun _ => ?_
  congr 1
  congr 1
  funext T
  split <;> simp [hprog]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The pad of the honest pair cells does not change the seed generation with the commit cells
`commitAt`. -/
theorem seedGenAt_padCells (hshape : CommitShape commitAt) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hterm : ∀ i inbox T, ¬ ∃ p, pairFamily D commitAt p = termAt i inbox T) :
    simulateQ (padCells prims (pairFamily D commitAt) π)
        (seedGenAt prims D net state early publicParam dealt parts commitAt termAt) =
      seedGenAt prims D net state early publicParam dealt parts commitAt termAt := by
  unfold seedGenAt
  simp only [simulateQ_bind]
  rw [commitDrawsAt_padCells prims D commitAt π hshape, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun c hc => ?_
  have hlen := length_commitDrawsAt prims D commitAt c hc
  have hmail : commitMail (E := E) D (padCF D commitAt π c) = commitMail D c := by
    funext x i
    unfold commitMail
    split_ifs with h
    · have hxi : x ≠ i := fun e => h.2 (e ▸ h.1)
      obtain ⟨r, -, hcr⟩ := hshape i x
      have hnf : ¬ ∃ p, pairFamily D commitAt p = commitAt i x := fun hf =>
        (not_family_corrupt D commitAt hshape hf hcr).2 h.1
      simp only [commitOutbox, hxi, ite_false, padCF, getD_zipWith_parties _ _ (hlen i h.2),
        padAdjF_of_not _ _ hnf]
    · rfl
  have hready : ∀ sent : C.Party → C.Party → Option (Msg E),
      revealReady (commitInbox D (padCF D commitAt π c) sent) = revealReady (commitInbox D c sent) := by
    intro sent
    funext i
    have hk : ∀ k, Msg.isAbort (commitInbox D (padCF D commitAt π c) sent i k) =
        Msg.isAbort (commitInbox D c sent i k) := by
      intro k
      unfold commitInbox
      split_ifs
      · rfl
      · unfold commitOutbox
        split_ifs <;> rfl
    unfold revealReady anyAbort
    simp only [hk]
  rw [hmail, observe_eq, show simulateQ (padCells prims (pairFamily D commitAt) π)
      (worldRoles.adversary (logged (net.round state (commitMail D c)))) =
    worldRoles.adversary (logged (net.round state (commitMail D c))) from padCells_counted prims _ π _]
  refine bind_congr fun r => ?_
  rw [programBlock_padCells]
  refine bind_congr fun _ => ?_
  rw [levelRound_padCells, hready]
  refine (levelRound_congr_next D net _ _ _ _ _ _ _ fun sent j x hj _ _ _ =>
    revealNextAt_padCells prims D commitAt π hshape parts termAt hterm c hlen _ j _).trans ?_
  refine levelRound_congr D net _ _ _ _ _ _ _ fun f2 s2 d2 => ?_
  rw [levelRound_padCells]
  simp only [echoNext, simulateQ_pure]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem padCells_of_noCall (hshape : CommitShape commitAt) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (h : NoCall (SeedGenCell prims) oa) :
    simulateQ (padCells prims (pairFamily D commitAt) π) oa = oa := by
  rw [noCall_iff] at h
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨ht, hk⟩ := h
    have ht' : ¬ SeedGenCell prims t := by simpa using ht
    have e : padCells prims (pairFamily D commitAt) π t = liftM (OracleSpec.query t) := by
      rcases t with ((n | c | x) | p) | (n | c | x)
      all_goals try rfl
      have hq : ¬ InFamily prims (pairFamily D commitAt) c := fun ⟨p, hp⟩ => by
        obtain ⟨i, j, r, -, -, e⟩ := pairFamily_pairCell D prims commitAt hshape p
        exact ht' ⟨.commit .seedGen i j r, by rw [← hp, e], rfl⟩
      simp only [padCells, padAns_of_not prims _ π hq, id_map]
    simp only [simulateQ_bind, simulateQ_spec_query, e]
    refine bind_congr fun u => ih u ?_
    simpa [ht'] using hk u

end Walk

section Suffix

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The pad of the honest pair cells does not change the suffix with the commit cells `commitAt`. -/
theorem suffixAt_padCells (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (x : PrefixOut hs C A.net.State)
    (commitAt : C.Party → C.Party → SetupQuery C) (hshape : CommitShape commitAt)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hterm : ∀ i inbox T, ¬ ∃ p, pairFamily D commitAt p = termAt i inbox T) (π : PairIndex C D → Seed) :
    simulateQ (padCells prims (pairFamily D commitAt) π)
        (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x commitAt termAt) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x commitAt termAt := by
  unfold suffixAt
  simp only [simulateQ_bind]
  rw [seedGenAt_padCells prims D commitAt π hshape A.net _ _ _ _ _ termAt hterm]
  refine bind_congr fun y => ?_
  rcases y with ⟨state, emu⟩
  dsimp only
  rw [padCells_of_noCall prims D commitAt π hshape _ (noCall_secRest_seedGenCell prims K circuits settings
    runLimit D ⟨true, fun _ => 0⟩ (fun _ => rfl) A _ _ _ _ _)]
  simp

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The proof of `ShiftPad`. -/
theorem shiftPad : ShiftPad prims K circuits settings runLimit := by
  intro D A x T δ hT π
  exact suffixAt_padCells prims K circuits settings runLimit D A x _ (commitShape_commitAddress _) _
    (fun _ _ _ => not_pairFamily D _ (commitShape_commitAddress _) fun _ _ _ h => by cases h) π

omit [Fintype E] [DecidableEq E] in
/-- The proof of `PartsStep`. -/
theorem partsStep : PartsStep prims K circuits settings runLimit :=
  partsStep_of_sides prims K circuits settings runLimit
    (commitSide_of_shift prims K circuits settings runLimit
      (commitShift_of_pad prims K circuits settings runLimit (shiftPad prims K circuits settings runLimit)))
    (deriveSide prims K circuits settings runLimit)

end Suffix

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
