module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.CompHit
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.RestEmu
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.EchoBound

/-!
# The common shift of the hidden seeds in the list program

`listShift` proves `ListShift`. In the list program the only free calls of `H` at a hidden cell
are derive calls of held terms. So `shiftFreeHidden` shifts only the seed of each held term with
a hidden derive address, which is `shiftKeysHidden`. `localShiftP` and `roShiftP` shift the
answers of `H` on a set of cells.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type}

/-! ## A change of the calls outside a program -/

/-- A change of the calls in the set `P` does not change a program with no call in `P`. -/
theorem simulateQ_eq_self_of_noCall {κ : Type} {spec : OracleSpec κ} (P : κ → Prop)
    (impl : QueryImpl spec (OracleComp spec)) (himpl : ∀ t, ¬ P t → impl t = liftM
        (OracleSpec.query t))
    {α : Type} (X : OracleComp spec α) (h : NoCall P X) : simulateQ impl X = X := by
  rw [noCall_iff] at h
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have ht : ¬ P t := h.1.resolve_right (by omega)
    rw [simulateQ_bind, simulateQ_spec_query, himpl t ht]
    exact bind_congr fun u => ih u (by simpa [ht] using h.2 u)

/-! ## The shift on a set of cells -/

section Local

variable (prims : Primitives hs C) (P : ι → Prop) (δ : Seed)

/-- The local oracles with the seed of the answer of each call of `H` at a cell in `P` shifted by
`δ`. -/
def localShiftP : QueryImpl (LocalSpec hs C) (OracleComp (LocalSpec hs C)) := fun t =>
  match t with
  | .inr (.inl q') =>
      if P q' then
        shiftAt prims δ q' <$> (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q'))) :
          OracleComp (LocalSpec hs C) (hs.Range q'))
      else liftM (OracleSpec.query (spec := LocalSpec hs C) (.inr (.inl q')))
  | t => liftM (OracleSpec.query t)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem localShiftP_liftComp_prob {α : Type} (oa : ProbComp α) :
    simulateQ (localShiftP prims P δ) (liftComp oa (LocalSpec hs C)) = liftComp oa
        (LocalSpec hs C) := by
  rw [liftComp_def]
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa
  change simulateQ (localShiftP prims P δ)
    (liftM (OracleSpec.query (spec := LocalSpec hs C) (.inl t))) = _
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map, localShiftP]
  rfl

omit [DecidableEq ι] in
theorem localShiftP_roSetup_ne (q : SetupQuery C) (h : ¬ P (prims.setupCell q)) :
    simulateQ (localShiftP prims P δ) (liftComp (roSetup prims q) (LocalSpec hs C)) =
      liftComp (roSetup prims q) (LocalSpec hs C) := by
  rw [liftComp_roSetup, simulateQ_map, simulateQ_spec_query]
  simp only [localShiftP, h, ↓reduceIte]

omit [DecidableEq ι] in
theorem localShiftP_roSetup_eq (q : SetupQuery C) (h : P (prims.setupCell q)) :
    simulateQ (localShiftP prims P δ) (liftComp (roSetup prims q) (LocalSpec hs C)) =
      (fun a => seedXor a δ) <$> liftComp (roSetup prims q) (LocalSpec hs C) := by
  rw [liftComp_roSetup, simulateQ_map, simulateQ_spec_query]
  simp only [localShiftP, h, ↓reduceIte, Functor.map_map, shiftAt_setupCell, Equiv.apply_symm_apply]

omit [DecidableEq ι] in
theorem localShiftP_mapM_ne {α : Type} (l : List α) (addr : α → SetupQuery C)
    (h : ∀ x, ¬ P (prims.setupCell (addr x))) :
    simulateQ (localShiftP prims P δ) (l.mapM fun x => liftComp (roSetup prims (addr x))
        (LocalSpec hs C)) =
      l.mapM fun x => liftComp (roSetup prims (addr x)) (LocalSpec hs C) := by
  rw [simulateQ_list_mapM]
  congr 1
  funext x
  exact localShiftP_roSetup_ne prims P δ (addr x) (h x)

end Local

/-! ## The world shift on the copies -/

section World

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C) (δ : Seed)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem hiddenCell_derive {q : ι} (h : HiddenCell prims D parts q) :
    ∃ L, q = prims.setupCell (.derive .seedGen .term L) := by
  obtain ⟨T, -, rfl⟩ := h
  exact ⟨_, rfl⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_commit (k i : C.Party) (L : List Seed) :
    ¬ HiddenCell prims D parts (prims.setupCell (.commit .seedGen k i L)) :=
  fun h => by
    obtain ⟨_, e⟩ := hiddenCell_derive prims D parts h
    have := prims.setupCell_injective e
    cases this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_shared (L : List Seed) :
    ¬ HiddenCell prims D parts (prims.setupCell (.sharedKeys .seedGen L)) :=
  fun h => by
    obtain ⟨_, e⟩ := hiddenCell_derive prims D parts h
    have := prims.setupCell_injective e
    cases this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_parameter (L : List Seed) :
    ¬ HiddenCell prims D parts (prims.setupCell (.derive .seedGen .parameter L)) :=
  fun h => by
    obtain ⟨_, e⟩ := hiddenCell_derive prims D parts h
    have := prims.setupCell_injective e
    cases this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_hiddenCell_pair (L : List Seed) :
    ¬ HiddenCell prims D parts (prims.setupCell (.derive .seedGen .pair L)) :=
  fun h => by
    obtain ⟨_, e⟩ := hiddenCell_derive prims D parts h
    have := prims.setupCell_injective e
    cases this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftFreeHidden_counted {α : Type} (oa : OracleComp (SimulatorSpec (RoSpec hs C)) α) :
    simulateQ (shiftFreeHidden prims D parts δ) (counted oa) = counted oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by simp [shiftFreeHidden]) oa

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftFreeHidden_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    simulateQ (shiftFreeHidden prims D parts δ) (free oa) = free (simulateQ (localShiftP prims
        (HiddenCell prims D parts) δ) oa) := by
  unfold free
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with n | q' | x
  · simp [shiftFreeHidden, localShiftP]
  · by_cases h : HiddenCell prims D parts q' <;> simp [shiftFreeHidden, localShiftP, h]
  · simp [shiftFreeHidden, localShiftP]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem shiftFreeHidden_observe {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    simulateQ (shiftFreeHidden prims D parts δ) (observe oa) = observe oa := by
  rw [observe_eq]
  exact shiftFreeHidden_counted prims D parts δ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `shiftFreeHidden` changes only free calls at a cell of the seed generation. -/
theorem shiftFreeHidden_of_not_seedGenCell (t : (WorldSpec (RoSpec hs C)).Domain)
    (ht : ¬ SeedGenCell prims t) :
    shiftFreeHidden prims D parts δ t = liftM (OracleSpec.query t) := by
  rcases t with ((n | q | x) | p) | (n | q | x)
  rotate_left 5
  · have hq : ¬ HiddenCell prims D parts q := fun h => by
      obtain ⟨L, rfl⟩ := hiddenCell_derive prims D parts h
      exact ht ⟨_, rfl, rfl⟩
    simp only [shiftFreeHidden, hq, ↓reduceIte]
  all_goals rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem levelRound_shiftFreeHidden (net : NetAdversary (RoSpec hs C) C E) {X Y β : Type}
    (fuel : ℕ) (state : net.State) (d : C.Party → Option X)
    (out : C.Party → X → Mail C E) (next : C.Party → X → Mail C E → OracleComp (LocalSpec hs C)
        (Option Y))
    (cont : ℕ → net.State → (C.Party → Option Y) → OracleComp (WorldSpec (RoSpec hs C))
        (net.State × (C.Party → Option β))) :
    simulateQ (shiftFreeHidden prims D parts δ) (levelRound D net fuel state d out next cont) =
      levelRound D net fuel state d out (fun j x inbox => simulateQ (localShiftP prims
          (HiddenCell prims D parts) δ) (next j x inbox))
        (fun f s d' => simulateQ (shiftFreeHidden prims D parts δ) (cont f s d')) := by
  cases fuel with
  | zero => simp [levelRound]
  | succ fuel =>
    rw [levelRound, levelRound]
    by_cases hall : ∀ i, i ∉ D.1 → d i = none
    · rw [ite_eq_left hall, ite_eq_left hall, simulateQ_pure]
    rw [ite_eq_right hall, ite_eq_right hall, simulateQ_bind, shiftFreeHidden_counted]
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
        · rw [shiftFreeHidden_free]

omit [DecidableEq ι] in
theorem commitDraws_shiftFreeHidden (parts' : C.Party → Parts C) :
    simulateQ (shiftFreeHidden prims D parts δ) (commitDraws prims D parts') = commitDraws prims D
        parts' := by
  unfold commitDraws
  rw [simulateQ_sequenceFin]
  congr 1
  funext i
  split_ifs
  · simp
  · rw [shiftFreeHidden_free, localShiftP_mapM_ne _ _ _ _ (fun j => commitAddress parts' i j)
      fun j => not_hiddenCell_commit prims D parts _ _ _]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem programBlock_shiftFreeHidden (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts' : C.Party → Parts C) :
    simulateQ (shiftFreeHidden prims D parts δ) (programBlock prims D log sent publicParam dealt
        parts') =
      programBlock prims D log sent publicParam dealt parts' := by
  have hprog : ∀ (q' : SetupQuery C) (v : Seed),
      simulateQ (shiftFreeHidden prims D parts δ) (programSeed prims q' v) = programSeed prims q'
          v :=
    fun _ _ => shiftFreeHidden_counted prims D parts δ _
  rw [programBlock_eq_view prims]
  simp only [programBlockView, simulateQ_bind, simulateQ_pure, simulateQ_list_mapM,
      shiftFreeHidden_free,
    localShiftP_liftComp_prob, hprog, apply_dite (simulateQ (shiftFreeHidden prims D parts δ))]
  refine bind_congr fun high => bind_congr fun _ => ?_
  congr 1
  congr 1
  funext T
  split <;> simp [hprog]

end World

/-! ## The derive calls and the local steps -/

section Steps

variable (prims : Primitives hs C) (D : C.Coalition) (parts : C.Party → Parts C) (δ : Seed)

omit [DecidableEq ι] in
/-- The derive calls of operator `i` under the shift of the hidden cells give the keys with the seed
of each held term whose derive address is a hidden cell shifted. -/
theorem deriveKeys_localShiftHidden (i : C.Party) (inbox : Mail C E) :
    simulateQ (localShiftP prims (HiddenCell prims D parts) δ)
      (deriveKeys prims.hash .seedGen i (normView D parts i inbox)) =
      shiftKeysHidden prims D parts δ i inbox <$>
        deriveKeys prims.hash .seedGen i (normView D parts i inbox) := by
  set P : ι → Prop := HiddenCell prims D parts
  let adj : C.Term → Seed → Seed := fun T a =>
    if i ∈ C.holders T ∧ P (prims.setupCell (termAddress D parts i inbox T)) then seedXor a δ else a
  let g : C.Term → OracleComp (LocalSpec hs C) Seed := fun T =>
    if i ∈ C.holders T then liftComp (roSetup prims (termAddress D parts i inbox T))
        (LocalSpec hs C)
    else pure zeroSeed
  have hterm : (fun T => simulateQ (localShiftP prims P δ) (g T)) = fun T => adj T <$> g T := by
    funext T
    by_cases hiT : i ∈ C.holders T
    · by_cases hq : P (prims.setupCell (termAddress D parts i inbox T))
      · simp only [g, adj, hiT, hq, ite_true, and_self]
        rw [localShiftP_roSetup_eq _ _ _ _ hq]
      · simp only [g, adj, hiT, hq, ite_true, and_false, ite_false, id_map']
        rw [localShiftP_roSetup_ne _ _ _ _ hq]
    · simp [g, adj, hiT]
  have hpar : simulateQ (localShiftP prims P δ) (liftComp (roSetup prims
      (.derive .seedGen .parameter
      (C.parties.map fun k => (normView D parts i inbox k).parameter))) (LocalSpec hs C)) =
      liftComp (roSetup prims (.derive .seedGen .parameter
        (C.parties.map fun k => (normView D parts i inbox k).parameter))) (LocalSpec hs C) :=
    localShiftP_roSetup_ne _ _ _ _ (not_hiddenCell_parameter prims D parts _)
  rw [deriveKeys_normView]
  simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [hpar]
  refine bind_congr fun parameter => ?_
  change simulateQ (localShiftP prims P δ) (C.terms.mapM g) >>= _ = C.terms.mapM g >>= _
  rw [simulateQ_list_mapM, hterm, mapM_map_zipWith, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun r hr => ?_
  have hlen := length_of_mem_support_mapM g C.terms r hr
  rw [simulateQ_list_mapM]
  have hpairs : (fun j => simulateQ (localShiftP prims P δ) (if h : j = i then
      (pure zeroSeed : OracleComp (LocalSpec hs C) Seed) else
      liftComp (roSetup prims (.derive .seedGen .pair
        [(normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j
            (Ne.symm h)).1.2,
          (normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.2).pair
            (C.pairOf i j (Ne.symm h)).1.1])) (LocalSpec hs C))) =
      fun j => if h : j = i then pure zeroSeed else
      liftComp (roSetup prims (.derive .seedGen .pair
        [(normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.1).pair (C.pairOf i j
            (Ne.symm h)).1.2,
          (normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.2).pair
            (C.pairOf i j (Ne.symm h)).1.1])) (LocalSpec hs C) := by
    funext j
    split_ifs with h
    · simp
    · exact localShiftP_roSetup_ne _ _ _ _ (not_hiddenCell_pair prims D parts _)
  rw [hpairs]
  refine bind_congr fun pair => ?_
  congr 1
  unfold shiftKeysHidden
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext T
  have hT : T ∈ C.terms := by simp [Committee.terms]
  exact getD_zipWith_idxOf adj C.terms r zeroSeed hlen T hT

omit [DecidableEq ι] in
/-- The local step after round 2 of the list program under the shift. -/
theorem revealNextList_shift (committed : C.Party → Mail C E) (i : C.Party) (inbox : Mail C E) :
    simulateQ (localShiftP prims (HiddenCell prims D parts) δ)
      (revealNextList prims D parts (fun _ _ keys => keys) committed i inbox) =
      revealNextList prims D parts (shiftKeysHidden prims D parts δ) committed i inbox := by
  unfold revealNextList
  rw [simulateQ_bind, localShiftP_mapM_ne _ _ _ _ _ fun k => by
    simp only [openAddress]; exact not_hiddenCell_commit prims D parts _ _ _]
  refine bind_congr fun opens => ?_
  split_ifs
  · simp only [simulateQ_bind, simulateQ_pure, deriveKeys_localShiftHidden]
    rw [bind_map_left]
    refine bind_congr fun keys => ?_
    have hs : simulateQ (localShiftP prims (HiddenCell prims D parts) δ) (C.parties.mapM fun j =>
        if SharesHidden D i j then (pure zeroSeed : OracleComp (LocalSpec hs C) Seed) else
          liftComp (roSetup prims (sharedAddress i j (shiftKeysHidden prims D parts δ i inbox
              keys).2.1))
            (LocalSpec hs C)) =
        C.parties.mapM fun j => if SharesHidden D i j then
          (pure zeroSeed : OracleComp (LocalSpec hs C) Seed) else
          liftComp (roSetup prims (sharedAddress i j (shiftKeysHidden prims D parts δ i inbox
              keys).2.1))
            (LocalSpec hs C) := by
      rw [simulateQ_list_mapM]
      congr 1
      funext j
      split_ifs
      · simp
      · exact localShiftP_roSetup_ne _ _ _ _ (not_hiddenCell_shared prims D parts _)
    rw [hs]
  · simp

end Steps

/-! ## The statement -/

section Statement

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ)

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
omit [DecidableEq ι] in
/-- The seed generation of the list program under the shift. -/
theorem seedGenList_shift (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
        (parts : C.Party → Parts C)
    (δ : Seed) :
    simulateQ (shiftFreeHidden prims D parts δ)
      (seedGenList prims D net state early publicParam dealt parts (fun _ _ keys => keys)) =
      seedGenList prims D net state early publicParam dealt parts
          (shiftKeysHidden prims D parts δ) := by
  unfold seedGenList
  simp only [simulateQ_bind]
  rw [commitDraws_shiftFreeHidden]
  refine bind_congr fun commitments => ?_
  rw [shiftFreeHidden_observe]
  refine bind_congr fun r => ?_
  rw [programBlock_shiftFreeHidden]
  refine bind_congr fun _ => ?_
  rw [levelRound_shiftFreeHidden]
  congr 1
  · funext j x inbox
    exact revealNextList_shift prims D parts δ _ j inbox
  · funext f2 s2 d2
    rw [levelRound_shiftFreeHidden]
    congr 1

omit [Fintype E] [DecidableEq E] in
omit [DecidableEq ι] in
/-- The proof of `ListShift`. -/
theorem listShift : ListShift prims K circuits settings runLimit := by
  intro D A x δ
  unfold listSuffix
  rw [simulateQ_bind, seedGenList_shift]
  refine bind_congr fun p => ?_
  rcases p with ⟨state, emu⟩
  dsimp only
  rw [simulateQ_bind, simulateQ_eq_self_of_noCall (SeedGenCell prims) _
    (shiftFreeHidden_of_not_seedGenCell prims D x.2.2 δ) _
    (noCall_secRest_seedGenCell prims K circuits settings runLimit D ⟨true, fun _ => 0⟩
        (fun _ => rfl) A
      _ _ _ _ _)]
  refine bind_congr fun win => ?_
  simp

end Statement

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedSteps
