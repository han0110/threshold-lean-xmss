module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.PartsStep
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.ProgramBlock

/-!
# A rewrite of the cells of the free calls through `suffixAt`

`cellRw f` is the rewrite of a run where each free call of `H` at the cell of a setup query `q`
asks the cell of `f q`, with the answer carried over by the seed of the cell.
When `f` keeps the cells that the suffix reads as fixed, the rewrite of `suffixAt` with
`commitAt` and `termAt` is `suffixAt` with `f ∘ commitAt` and `f ∘ termAt`.
`markTo X` sends `markCell` to `X`, and it sends the suffix of `partsRef` to that of `pairRun`.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The rewrite on the three oracle sets -/

section Rewrite

variable (prims : Primitives hs C) (f : SetupQuery C → SetupQuery C)

/-- The call of `H` at the cell `c` after the rewrite. At the cell of a setup query `q` it asks the
cell of `f q` and carries the answer over by the seed. Each other cell is asked as it is. -/
def roCell (c : ι) : OracleComp (RoSpec hs C) (hs.Range c) :=
  if h : ∃ q, prims.setupCell q = c then
    h.choose_spec ▸ (reseed prims (f h.choose) h.choose <$>
      (query (spec := RoSpec hs C) (.inl (prims.setupCell (f h.choose))) :
        OracleComp (RoSpec hs C) _))
  else query (spec := RoSpec hs C) (.inl c)

/-- Each free call of `H` at a cell `c` is `roCell f c`. Each other call goes on as it is. -/
def cellRw : QueryImpl (WorldSpec (RoSpec hs C)) (OracleComp (WorldSpec (RoSpec hs C))) := fun t =>
  match t with
  | .inr (.inr (.inl c)) => free (liftComp (roCell prims f c) (LocalSpec hs C))
  | t => liftM (OracleSpec.query t)

/-- The rewrite on the local oracles. -/
def localRw : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C)) := fun t =>
  match t with
  | .inr (.inl c) => liftComp (roCell prims f c) (LocalSpec hs C)
  | t => liftM (OracleSpec.query t)

/-- The rewrite on the random oracles. -/
def roRw : QueryImpl (RoSpec hs C) (OracleComp (RoSpec hs C)) := fun t =>
  match t with
  | .inl c => roCell prims f c
  | t => liftM (OracleSpec.query t)

theorem roCell_setupCell (q : SetupQuery C) :
    roCell prims f (prims.setupCell q) = reseed prims (f q) q <$>
      (query (spec := RoSpec hs C) (.inl (prims.setupCell (f q))) : OracleComp (RoSpec hs C) _) := by
  have key : ∀ (q' : SetupQuery C) (e : prims.setupCell q' = prims.setupCell q),
      (e ▸ (reseed prims (f q') q' <$> (query (spec := RoSpec hs C)
        (.inl (prims.setupCell (f q'))) : OracleComp (RoSpec hs C) _)) :
          OracleComp (RoSpec hs C) (hs.Range (prims.setupCell q))) =
        reseed prims (f q) q <$> (query (spec := RoSpec hs C) (.inl (prims.setupCell (f q))) :
          OracleComp (RoSpec hs C) _) := by
    intro q' e
    obtain rfl := prims.setupCell_injective e
    rfl
  unfold roCell
  split
  · exact key _ _
  · rename_i hn
    exact absurd ⟨q, rfl⟩ hn

/-- A cell whose setup queries `f` keeps is asked as it is. -/
theorem roCell_of_keep (c : ι) (h : ∀ q, prims.setupCell q = c → f q = q) :
    roCell prims f c = query (spec := RoSpec hs C) (.inl c) := by
  have key : ∀ (q' : SetupQuery C) (e : prims.setupCell q' = c), f q' = q' →
      (e ▸ (reseed prims (f q') q' <$> (query (spec := RoSpec hs C)
        (.inl (prims.setupCell (f q'))) : OracleComp (RoSpec hs C) _)) :
          OracleComp (RoSpec hs C) (hs.Range c)) = query (spec := RoSpec hs C) (.inl c) := by
    intro q' e hq
    subst e
    generalize f q' = r at hq ⊢
    subst hq
    have hr : reseed prims r r = id := funext fun u => by simp [reseed]
    rw [hr, id_map]
  unfold roCell
  split
  · rename_i hc
    exact key _ hc.choose_spec (h _ hc.choose_spec)
  · rfl

theorem roRw_roSetup (q : SetupQuery C) :
    simulateQ (roRw prims f) (roSetup prims q) = roSetup prims (f q) := by
  rw [roSetup, roSetup, simulateQ_map, simulateQ_HasQuery_query]
  change _ <$> roCell prims f (prims.setupCell q) = _
  rw [roCell_setupCell, Functor.map_map]
  simp only [setupEquiv_reseed]

theorem cellRw_counted {α : Type} (oa : OracleComp (SimulatorSpec (RoSpec hs C)) α) :
    simulateQ (cellRw prims f) (counted oa) = counted oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by simp [cellRw]) oa

theorem cellRw_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    simulateQ (cellRw prims f) (free oa) = free (simulateQ (localRw prims f) oa) := by
  unfold free
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | c | x
  · simp [cellRw, localRw]
  · simp [cellRw, localRw, free]
  · simp [cellRw, localRw]

theorem localRw_liftComp {α : Type} (oa : OracleComp (RoSpec hs C) α) :
    simulateQ (localRw prims f) (liftComp oa (LocalSpec hs C)) =
      liftComp (simulateQ (roRw prims f) oa) (LocalSpec hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, simulateQ_bind, liftComp_bind]
    simp only [ih]
    congr 1
    rcases t with c | x
    · change simulateQ (localRw prims f) (query (spec := LocalSpec hs C) (.inr (.inl c))) = _
      rw [simulateQ_HasQuery_query, simulateQ_spec_query]
      rfl
    · change simulateQ (localRw prims f) (query (spec := LocalSpec hs C) (.inr (.inr x))) = _
      rw [simulateQ_HasQuery_query]
      rfl

theorem localRw_liftComp_prob {α : Type} (oa : ProbComp α) :
    simulateQ (localRw prims f) (liftComp oa (LocalSpec hs C)) = liftComp oa (LocalSpec hs C) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind]
    simp only [ih]
    congr 1

theorem localRw_roSetup (q : SetupQuery C) :
    simulateQ (localRw prims f) (liftComp (roSetup prims q) (LocalSpec hs C)) =
      liftComp (roSetup prims (f q)) (LocalSpec hs C) := by
  rw [localRw_liftComp, roRw_roSetup]

/-- The rewrite does not change a program with no free call in the class of the seed generation, when
`f` keeps each cell out of this class. -/
theorem cellRw_of_noCall (hrest : ∀ q, isSeedGenQuery q = false → f q = q) {α : Type}
    (oa : OracleComp (WorldSpec (RoSpec hs C)) α) (h : NoCall (SeedGenCell prims) oa) :
    simulateQ (cellRw prims f) oa = oa := by
  rw [noCall_iff] at h
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    obtain ⟨ht, hk⟩ := h
    have ht' : ¬ SeedGenCell prims t := by simpa using ht
    have e : cellRw prims f t = liftM (OracleSpec.query t) := by
      rcases t with ((n | c | x) | p) | (n | c | x)
      all_goals try rfl
      have hkeep : ∀ q, prims.setupCell q = c → f q = q := by
        intro q hq
        refine hrest q ?_
        cases hsq : isSeedGenQuery q
        · rfl
        · exact absurd ⟨q, by rw [hq], hsq⟩ ht'
      change free (liftComp (roCell prims f c) (LocalSpec hs C)) = _
      rw [roCell_of_keep prims f c hkeep]
      unfold free
      change simulateQ _ (query (spec := LocalSpec hs C) (.inr (.inl c)) :
        OracleComp (LocalSpec hs C) _) = _
      rw [simulateQ_HasQuery_query]
      rfl
    simp only [simulateQ_bind, simulateQ_spec_query, e]
    refine bind_congr fun u => ih u ?_
    simpa [ht'] using hk u

end Rewrite

/-! ## The rewrite through the seed generation -/

section Walk

variable (prims : Primitives hs C) (f : SetupQuery C → SetupQuery C) (D : C.Coalition)

theorem levelRound_cellRw (net : NetAdversary (RoSpec hs C) C E) {X Y β : Type} (fuel : ℕ)
    (state : net.State) (d : C.Party → Option X) (out : C.Party → X → Mail C E)
    (next : C.Party → X → Mail C E → OracleComp (LocalSpec hs C) (Option Y))
    (cont : ℕ → net.State → (C.Party → Option Y) →
      OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option β))) :
    simulateQ (cellRw prims f) (levelRound D net fuel state d out next cont) =
      levelRound D net fuel state d out
        (fun j x inbox => simulateQ (localRw prims f) (next j x inbox))
        (fun f' s d' => simulateQ (cellRw prims f) (cont f' s d')) := by
  cases fuel with
  | zero => simp [levelRound]
  | succ fuel =>
    rw [levelRound, levelRound]
    by_cases hall : ∀ i, i ∉ D.1 → d i = none
    · rw [ite_eq_left hall, ite_eq_left hall, simulateQ_pure]
    rw [ite_eq_right hall, ite_eq_right hall, simulateQ_bind, cellRw_counted]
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
        · rw [cellRw_free]

theorem commitDrawsAt_cellRw (commitAt : C.Party → C.Party → SetupQuery C) :
    simulateQ (cellRw prims f) (commitDrawsAt prims D commitAt) =
      commitDrawsAt prims D fun i j => f (commitAt i j) := by
  unfold commitDrawsAt
  rw [simulateQ_sequenceFin]
  congr 1
  funext i
  by_cases hi : i ∈ D.1
  · simp [hi]
  · simp only [hi, ite_false, cellRw_free, simulateQ_list_mapM, localRw_roSetup]

theorem programBlock_cellRw (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    simulateQ (cellRw prims f) (programBlock prims D log sent publicParam dealt parts) =
      programBlock prims D log sent publicParam dealt parts := by
  have hprog : ∀ (q : SetupQuery C) (v : Seed),
      simulateQ (cellRw prims f) (programSeed prims q v) = programSeed prims q v :=
    fun q v => cellRw_counted prims f _
  rw [programBlock_eq_view]
  simp only [programBlockView, simulateQ_bind, simulateQ_pure, simulateQ_list_mapM, cellRw_free,
    localRw_liftComp_prob, hprog, apply_dite (simulateQ (cellRw prims f))]
  refine bind_congr fun high => bind_congr fun _ => ?_
  congr 1
  congr 1
  funext T
  split <;> simp [hprog]

theorem deriveAt_localRw (parts : C.Party → Parts C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C) (i : C.Party) (inbox : Mail C E)
    (hparam : ∀ l, f (.derive .seedGen .parameter l) = .derive .seedGen .parameter l)
    (hpair : ∀ l, f (.derive .seedGen .pair l) = .derive .seedGen .pair l) :
    simulateQ (localRw prims f) (deriveAt prims D parts termAt i inbox) =
      deriveAt prims D parts (fun i inbox T => f (termAt i inbox T)) i inbox := by
  unfold deriveAt
  simp only [simulateQ_bind, simulateQ_pure, localRw_roSetup, hparam, simulateQ_list_mapM,
    apply_ite (simulateQ (localRw prims f)), apply_dite (simulateQ (localRw prims f)), hpair]

theorem revealNextAt_localRw (parts : C.Party → Parts C)
    (commitAt : C.Party → C.Party → SetupQuery C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C) (committed : C.Party → Mail C E)
    (i : C.Party) (inbox : Mail C E)
    (hopen : ∀ k, k ∈ D.1 ∨ k = i → f (openAddress D parts i inbox k) = openAddress D parts i inbox k)
    (hparam : ∀ l, f (.derive .seedGen .parameter l) = .derive .seedGen .parameter l)
    (hpair : ∀ l, f (.derive .seedGen .pair l) = .derive .seedGen .pair l)
    (hshared : ∀ l, f (.sharedKeys .seedGen l) = .sharedKeys .seedGen l) :
    simulateQ (localRw prims f) (revealNextAt prims D parts commitAt termAt committed i inbox) =
      revealNextAt prims D parts (fun a b => f (commitAt a b)) (fun i inbox T => f (termAt i inbox T))
        committed i inbox := by
  have ho : ∀ k, f (if k ∈ D.1 ∨ k = i then openAddress D parts i inbox k else commitAt k i) =
      (if k ∈ D.1 ∨ k = i then openAddress D parts i inbox k else (fun a b => f (commitAt a b)) k i) := by
    intro k
    split_ifs with h
    · rw [hopen k h]
    · rfl
  unfold revealNextAt
  rw [simulateQ_bind, simulateQ_list_mapM]
  simp only [localRw_roSetup, ho]
  refine bind_congr fun opens => ?_
  split_ifs
  · simp only [simulateQ_bind, simulateQ_pure, deriveAt_localRw prims f D parts termAt i inbox hparam
      hpair, simulateQ_list_mapM, localRw_roSetup, sharedAddress, hshared]
  · simp

/-- The rewrite of the seed generation with the addresses `commitAt` and `termAt`. -/
theorem seedGenAt_cellRw (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (commitAt : C.Party → C.Party → SetupQuery C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hopen : ∀ i inbox k, k ∈ D.1 ∨ k = i →
      f (openAddress D parts i inbox k) = openAddress (E := E) D parts i inbox k)
    (hparam : ∀ l, f (.derive .seedGen .parameter l) = .derive .seedGen .parameter l)
    (hpair : ∀ l, f (.derive .seedGen .pair l) = .derive .seedGen .pair l)
    (hshared : ∀ l, f (.sharedKeys .seedGen l) = .sharedKeys .seedGen l) :
    simulateQ (cellRw prims f) (seedGenAt prims D net state early publicParam dealt parts commitAt
        termAt) =
      seedGenAt prims D net state early publicParam dealt parts (fun a b => f (commitAt a b))
        (fun i inbox T => f (termAt i inbox T)) := by
  unfold seedGenAt
  simp only [simulateQ_bind]
  rw [commitDrawsAt_cellRw]
  refine bind_congr fun c => ?_
  rw [observe_eq, show simulateQ (cellRw prims f) (worldRoles.adversary (logged (net.round state
    (commitMail D c)))) = worldRoles.adversary (logged (net.round state (commitMail D c))) from
      cellRw_counted prims f _]
  refine bind_congr fun r => ?_
  rw [programBlock_cellRw]
  refine bind_congr fun _ => ?_
  rw [levelRound_cellRw]
  have hnext : (fun j (_ : Unit) inbox => simulateQ (localRw prims f)
      (revealNextAt prims D parts commitAt termAt (commitInbox D c r.1.2) j inbox)) =
      fun j _ inbox => revealNextAt prims D parts (fun a b => f (commitAt a b))
        (fun i inbox T => f (termAt i inbox T)) (commitInbox D c r.1.2) j inbox := by
    funext j u inbox
    exact revealNextAt_localRw prims f D parts commitAt termAt _ j inbox (hopen j inbox) hparam
      hpair hshared
  rw [hnext]
  refine levelRound_congr D net _ _ _ _ _ _ _ fun f2 s2 d2 => ?_
  rw [levelRound_cellRw]
  simp only [echoNext, simulateQ_pure]
  rfl

end Walk

/-! ## The rewrite through the suffix -/

section Suffix

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (f : SetupQuery C → SetupQuery C)

omit [Fintype E] [DecidableEq E] in
/-- The rewrite of `suffixAt` with the addresses `commitAt` and `termAt`. -/
theorem suffixAt_cellRw (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (x : PrefixOut hs C A.net.State) (commitAt : C.Party → C.Party → SetupQuery C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C)
    (hopen : ∀ i inbox k, k ∈ D.1 ∨ k = i →
      f (openAddress D x.2.2 i inbox k) = openAddress (E := E) D x.2.2 i inbox k)
    (hparam : ∀ l, f (.derive .seedGen .parameter l) = .derive .seedGen .parameter l)
    (hpair : ∀ l, f (.derive .seedGen .pair l) = .derive .seedGen .pair l)
    (hshared : ∀ l, f (.sharedKeys .seedGen l) = .sharedKeys .seedGen l)
    (hrest : ∀ q, isSeedGenQuery q = false → f q = q) :
    simulateQ (cellRw prims f) (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
        commitAt termAt) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x
        (fun a b => f (commitAt a b)) (fun i inbox T => f (termAt i inbox T)) := by
  unfold suffixAt
  simp only [simulateQ_bind]
  rw [seedGenAt_cellRw prims f D A.net _ _ _ _ _ _ _ hopen hparam hpair hshared]
  refine bind_congr fun y => ?_
  rcases y with ⟨state, emu⟩
  dsimp only
  rw [cellRw_of_noCall prims f hrest _ (noCall_secRest_seedGenCell prims K circuits settings
    runLimit D ⟨true, fun _ => 0⟩ (fun _ => rfl) A _ _ _ _ _)]
  simp

/-- The cell `X` in the place of `markCell`. -/
def markTo (X : SetupQuery C) (q : SetupQuery C) : SetupQuery C := if q = markCell then X else q

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem termAddress_ne_markCell (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party)
    (inbox : Mail C E) (T : C.Term) : termAddress D parts i inbox T ≠ markCell := by
  intro h
  simp only [termAddress, markCell, SetupQuery.derive.injEq, true_and, List.map_eq_nil_iff] at h
  exact holdersList_ne_nil T h

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The derive addresses of the shifted parts are `termMark` with `markCell` sent to the shifted
hidden cell. -/
theorem termAddress_shift_eq (D : C.Coalition) (parts : C.Party → Parts C) (T : C.Term)
    (δ : {k // k ∈ C.holders T} → Seed) (hT : ¬ KnownTo D.1 T) :
    termAddress (E := E) D (shiftBy T δ parts) =
      fun i inbox T' => markTo (hiddenInput (shiftBy T δ parts) T) (termMark D parts T i inbox T') := by
  funext i inbox T'
  unfold termMark markTo
  by_cases hT' : T' = T
  · subst hT'
    simp only [ite_true]
    exact termAddress_hidden D _ i inbox T' hT
  · simp only [hT', ite_false, termAddress_ne_markCell]
    exact termAddress_congr D _ _ i inbox T' fun k _ _ => shiftAll_term_ne T T' _ parts k hT'

omit [Fintype E] [DecidableEq E] in
/-- The rewrite by `markTo` of the shifted hidden cell sends the suffix of `partsRef` to the suffix of
`pairRun`. -/
theorem suffixAt_markTo (D : C.Coalition) (A : Adversary (RoSpec hs C) C E)
    (x : PrefixOut hs C A.net.State) (T : C.Term) (δ : {k // k ∈ C.holders T} → Seed)
    (hT : ¬ KnownTo D.1 T) :
    simulateQ (cellRw prims (markTo (hiddenInput (shiftBy T δ x.2.2) T)))
      (suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x (commitAddress x.2.2)
        (termMark D x.2.2 T)) =
      suffixAt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A x (commitAddress x.2.2)
        (termAddress D (shiftBy T δ x.2.2)) := by
  rw [suffixAt_cellRw prims K circuits settings runLimit _ D A x _ _ (fun i inbox k _ => ?_)
    (fun l => ?_) (fun l => ?_) (fun l => ?_) (fun q hq => ?_), termAddress_shift_eq D x.2.2 T δ hT]
  · congr 1
    funext a b
    simp [markTo, commitAddress, markCell]
  · simp [markTo, openAddress, markCell]
  · simp [markTo, markCell]
  · simp [markTo, markCell]
  · simp [markTo, markCell]
  · have hne : q ≠ markCell := fun e => by subst e; simp [markCell, isSeedGenQuery] at hq
    simp [markTo, hne]

end Suffix

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
