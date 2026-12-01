module

public import ThresholdLeanXmssDkg.Proofs.Execution
public import ThresholdLeanXmssDkg.Proofs.Lemmas
public import ThresholdLeanXmssDkg.Proofs.SigningSide
public import VCVio.EvalDist.List

/-!
# The seed generation

This module holds the setup of a ceremony and the honest run of `seedGen`.
`SeedGenGames` holds the games of the security proof.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

section Setup

variable (hash : Hash C (OracleComp (unifSpec + hs)))

/-- The commitments of operator `i`. -/
def commitQueries (phase : Phase) (i : C.Party) (own : Parts C) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.commit phase i j (revealTo phase own i j)

/-- The commit message of operator `i`. -/
def commitOutbox (i : C.Party) (commitments : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.hashes [commitments.getD j.val zeroSeed])

/-- The reveal message of operator `i`. -/
def revealOutbox (phase : Phase) (i : C.Party) (own : Parts C) : Mail C E :=
  fun j => if j = i then none else some (.hashes (revealTo phase own i j))

/-- The commitments that operator `i` opens. -/
def openQueries (phase : Phase) (i : C.Party) (revealed : Mail C E) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.commit phase j i (Msg.hashesOf (revealed j))

/-- The first check of operator `i`. -/
def openCheck (phase : Phase) (i : C.Party) (own : Parts C) (committed revealed : Mail C E)
    (opens : List Seed) : Prop :=
  ∀ j, j ≠ i → (Msg.hashesOf (revealed j)).length = (revealTo phase own j i).length ∧
    [opens.getD j.val zeroSeed] = Msg.hashesOf (committed j)

/-- The view of operator `i`. -/
def setupView (phase : Phase) (i : C.Party) (own : Parts C) (revealed : Mail C E) :
    C.Party → Parts C :=
  fun j => if j = i then own else readReveal phase (Msg.hashesOf (revealed j)) i j

/-- The hashes of the shared keys of operator `i`. -/
def sharedQueries (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    OracleComp (unifSpec + hs) (List Seed) :=
  C.parties.mapM fun j => hash.sharedKeys phase ((sharedTerms i j).map keys.2.1)

/-- The echo of operator `i` to `j`. -/
def echoOf (phase : Phase) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (j : C.Party) : List Seed :=
  (if phase = .seedGen then [keys.1] else []) ++ [shared.getD j.val zeroSeed]

/-- The echo message of operator `i`. -/
def echoOutbox (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) : Mail C E :=
  fun j => if j = i then none else some (.hashes (echoOf phase keys shared j))

/-- The second check of operator `i`. -/
def echoCheck (phase : Phase) (i : C.Party) (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (received : Mail C E) : Prop :=
  ∀ j, j ≠ i → Msg.hashesOf (received j) = echoOf phase keys shared j

theorem commitRevealEcho_eq (phase : Phase) (i : C.Party) (own : Parts C) :
    (commitRevealEcho hash phase i own : PartyM hs C E G _) = (do
      let commitments ← localStep (commitQueries hash phase i own)
      let committed ← exchange (commitOutbox i commitments)
      let revealed ← exchange (revealOutbox phase i own)
      let opens ← localStep (openQueries hash phase i revealed)
      require (openCheck phase i own committed revealed opens)
      let keys ← localStep (deriveKeys hash phase i (setupView phase i own revealed))
      let shared ← localStep (sharedQueries hash phase i keys)
      let received ← exchange (echoOutbox phase i keys shared)
      require (echoCheck phase i keys shared received)
      pure keys) := rfl

/-- A setup after the reveal round. -/
def setupRest (phase : Phase) (i : C.Party) (own : Parts C) (committed revealed : Mail C E) :
    PartyM hs C E G (Seed × (C.Term → Seed) × (C.Party → Seed)) := do
  let opens ← localStep (openQueries hash phase i revealed)
  require (openCheck phase i own committed revealed opens)
  let keys ← localStep (deriveKeys hash phase i (setupView phase i own revealed))
  let shared ← localStep (sharedQueries hash phase i keys)
  let received ← exchange (echoOutbox phase i keys shared)
  require (echoCheck phase i keys shared received)
  pure keys

theorem advance_setup_start {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (f : Seed × (C.Term → Seed) × (C.Party → Seed) → PartyM hs C E G α) :
    advance (commitRevealEcho hash phase i own >>= f).run =
      commitQueries hash phase i own >>= fun commitments =>
        pure (.wait (commitOutbox i commitments) (exchangeResume fun committed =>
          exchange (revealOutbox phase i own) >>= fun revealed =>
            setupRest hash phase i own committed revealed >>= f)) := by
  rw [commitRevealEcho_eq]
  simp only [bind_assoc]
  rw [advance_localStep_bind]
  refine bind_congr fun commitments => ?_
  rw [advance_exchange_bind]
  simp only [setupRest, bind_assoc]

theorem advance_setup_reveal {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (g : Mail C E → PartyM hs C E G α) :
    advance (exchange (revealOutbox phase i own) >>= g).run =
      pure (.wait (revealOutbox phase i own) (exchangeResume g)) :=
  advance_exchange_bind _ g

theorem advance_setupRest {α : Type} (phase : Phase) (i : C.Party) (own : Parts C)
    (committed revealed : Mail C E)
    (f : Seed × (C.Term → Seed) × (C.Party → Seed) → PartyM hs C E G α) :
    advance (setupRest hash phase i own committed revealed >>= f).run =
      openQueries hash phase i revealed >>= fun opens =>
        if openCheck phase i own committed revealed opens then
          deriveKeys hash phase i (setupView phase i own revealed) >>= fun keys =>
            sharedQueries hash phase i keys >>= fun shared =>
              pure (.wait (echoOutbox phase i keys shared) (exchangeResume fun received =>
                require (echoCheck phase i keys shared received) >>= fun _ => f keys))
        else pure (.done none) := by
  simp only [setupRest, bind_assoc]
  rw [advance_localStep_bind]
  refine bind_congr fun opens => ?_
  rw [advance_require_bind]
  split_ifs
  · rw [advance_localStep_bind]
    refine bind_congr fun keys => ?_
    rw [advance_localStep_bind]
    refine bind_congr fun shared => ?_
    rw [advance_exchange_bind]
    simp only [pure_bind]
  · rfl

end Setup

/-! ## Local runs with a fixed `H` -/

section FixedSetup

variable (prims : Primitives hs C)

/-- The seed of a setup input with `H` fixed to `h`. -/
abbrev seedOf (h : (t : ι) → hs.Range t) (q : SetupQuery C) : Seed :=
  prims.setupEquiv q (h (prims.setupCell q))

/-- The oracles with `H` fixed to `h` and each coin fixed to zero. -/
def fixedLocalId (h : (t : ι) → hs.Range t) : QueryImpl (LocalSpec hs C) Id :=
  (fun n => (pure 0 : Id (Fin (n + 1)))) + fixedImpl prims h

/-- A local computation with `H` fixed to `h` and each coin fixed to zero. -/
def DL (h : (t : ι) → hs.Range t) {α : Type} (oa : OracleComp (LocalSpec hs C) α) : α :=
  Id.run (simulateQ (fixedLocalId prims h) oa)

/-- With `H` fixed to `h`, `oa` reads no coin: its run is the value `DL`. -/
abbrev Det (h : (t : ι) → hs.Range t) {α : Type} (oa : OracleComp (LocalSpec hs C) α) : Prop :=
  simulateQ (fixedLocal prims h) oa = pure (DL prims h oa)

variable {prims}

theorem DL_pure (h : (t : ι) → hs.Range t) {α : Type} (a : α) :
    DL prims h (pure a : OracleComp (LocalSpec hs C) α) = a := rfl

theorem DL_bind (h : (t : ι) → hs.Range t) {α β : Type} (oa : OracleComp (LocalSpec hs C) α)
    (f : α → OracleComp (LocalSpec hs C) β) :
    DL prims h (oa >>= f) = DL prims h (f (DL prims h oa)) := by
  simp [DL, simulateQ_bind]

theorem DL_mapM (h : (t : ι) → hs.Range t) {α β : Type}
    (f : α → OracleComp (LocalSpec hs C) β) :
    ∀ l : List α, DL prims h (l.mapM f) = l.map fun a => DL prims h (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, DL_bind, DL_bind, DL_mapM h f l, DL_pure, List.map_cons]

theorem DL_ite (h : (t : ι) → hs.Range t) {α : Type} (c : Prop) [Decidable c]
    (a b : OracleComp (LocalSpec hs C) α) :
    DL prims h (if c then a else b) = if c then DL prims h a else DL prims h b := by
  split_ifs <;> rfl

theorem Det.pure (h : (t : ι) → hs.Range t) {α : Type} (a : α) :
    Det prims h (pure a : OracleComp (LocalSpec hs C) α) := by
  simp [Det, DL_pure]

theorem Det.bind {h : (t : ι) → hs.Range t} {α β : Type} {oa : OracleComp (LocalSpec hs C) α}
    {f : α → OracleComp (LocalSpec hs C) β} (ha : Det prims h oa)
    (hf : Det prims h (f (DL prims h oa))) : Det prims h (oa >>= f) := by
  unfold Det at ha hf ⊢
  rw [simulateQ_bind, ha, pure_bind, hf, DL_bind]

theorem Det.mapM {h : (t : ι) → hs.Range t} {α β : Type} {f : α → OracleComp (LocalSpec hs C) β} :
    ∀ (l : List α), (∀ a ∈ l, Det prims h (f a)) → Det prims h (l.mapM f)
  | [], _ => Det.pure h []
  | a :: l, hl => by
    rw [List.mapM_cons]
    exact Det.bind (hl a (by simp)) (Det.bind (Det.mapM l fun b hb => hl b (by simp [hb]))
      (Det.pure h _))

/-- A lifted setup call of `real` is one query at its cell. -/
theorem Det.setup (h : (t : ι) → hs.Range t) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + hs) Seed) (hq : setupCall prims.real q = some oa) :
    Det prims h (liftStreams (C := C) oa) ∧ DL prims h (liftStreams (C := C) oa) = seedOf prims h q := by
  rw [prims.setup_eq q oa hq]
  constructor <;> simp [Det, DL, liftStreams, fixedLocal, fixedLocalId, fixedImpl] <;> rfl

theorem det_commit (h : (t : ι) → hs.Range t) (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    Det prims h (prims.hash.commit phase i j reveal) :=
  (Det.setup h (.commit phase i j reveal) _ rfl).1

theorem DL_commit (h : (t : ι) → hs.Range t) (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    DL prims h (prims.hash.commit phase i j reveal) = seedOf prims h (.commit phase i j reveal) :=
  (Det.setup h (.commit phase i j reveal) _ rfl).2

theorem det_derive (h : (t : ι) → hs.Range t) (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    Det prims h (prims.hash.derive phase kind parts) :=
  (Det.setup h (.derive phase kind parts) _ rfl).1

theorem DL_derive (h : (t : ι) → hs.Range t) (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    DL prims h (prims.hash.derive phase kind parts) = seedOf prims h (.derive phase kind parts) :=
  (Det.setup h (.derive phase kind parts) _ rfl).2

theorem det_sharedKeys (h : (t : ι) → hs.Range t) (phase : Phase) (keys : List Seed) :
    Det prims h (prims.hash.sharedKeys phase keys) :=
  (Det.setup h (.sharedKeys phase keys) _ rfl).1

theorem DL_sharedKeys (h : (t : ι) → hs.Range t) (phase : Phase) (keys : List Seed) :
    DL prims h (prims.hash.sharedKeys phase keys) = seedOf prims h (.sharedKeys phase keys) :=
  (Det.setup h (.sharedKeys phase keys) _ rfl).2

end FixedSetup

section HonestSetup

variable (prims : Primitives hs C)

theorem getD_terms_idxOf {β : Type} (g : C.Term → β) (d : β) (T : C.Term) :
    (C.terms.map g).getD (C.terms.idxOf T) d = g T := by
  have hT : T ∈ C.terms := Finset.mem_toList.mpr (Finset.mem_univ T)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hT)]
  simp [List.getElem_idxOf]

theorem getD_parties {β : Type} (g : C.Party → β) (d : β) (j : C.Party) :
    (C.parties.map g).getD j.val d = g j := by
  simp [Committee.parties, List.getD_eq_getElem?_getD]

theorem sharedTerms_comm (i j : C.Party) : sharedTerms i j = sharedTerms j i := by
  unfold sharedTerms
  congr 1
  funext T
  simp [and_comm]

/-- The reveals that operator `x` receives in an honest setup. -/
def honestReveals (phase : Phase) (parts : C.Party → Parts C) (x : C.Party) : Mail C E :=
  fun k => revealOutbox phase k (parts k) x

/-- The view of operator `x` in an honest setup. -/
def honestView (phase : Phase) (parts : C.Party → Parts C) (x : C.Party) : C.Party → Parts C :=
  setupView phase x (parts x) (honestReveals (E := E) phase parts x)

theorem hashesOf_honestReveals (phase : Phase) (parts : C.Party → Parts C) {x k : C.Party}
    (hk : k ≠ x) :
    Msg.hashesOf (honestReveals (E := E) phase parts x k) = revealTo phase (parts k) k x := by
  simp [honestReveals, revealOutbox, Ne.symm hk, Msg.hashesOf]

theorem honestView_ne (phase : Phase) (parts : C.Party → Parts C) {x k : C.Party} (hk : k ≠ x) :
    honestView (E := E) phase parts x k = readReveal phase (revealTo phase (parts k) k x) x k := by
  simp [honestView, setupView, hk, hashesOf_honestReveals phase parts hk]

theorem honestView_self (phase : Phase) (parts : C.Party → Parts C) (x : C.Party) :
    honestView (E := E) phase parts x x = parts x := by
  simp [honestView, setupView]

theorem honestView_parameter (parts : C.Party → Parts C) (x k : C.Party) :
    (honestView (E := E) .seedGen parts x k).parameter = (parts k).parameter := by
  by_cases hk : k = x
  · subst hk; rw [honestView_self]
  · rw [honestView_ne _ _ hk]
    simp [readReveal, revealTo]

theorem honestView_term (phase : Phase) (parts : C.Party → Parts C) {x k : C.Party} {T : C.Term}
    (hk : k ∈ C.holders T) (hx : x ∈ C.holders T) :
    (honestView (E := E) phase parts x k).term T = (parts k).term T := by
  by_cases hkx : k = x
  · subst hkx; rw [honestView_self]
  · rw [honestView_ne _ _ hkx]
    have hT : T ∈ sharedTerms k x := by simp [sharedTerms, hk, hx, Committee.terms]
    have hlt := List.idxOf_lt_length_of_mem hT
    cases phase <;>
      simp [readReveal, revealTo, List.getD_eq_getElem?_getD, List.getElem?_append_left,
        hlt, List.getElem_idxOf, Nat.add_comm 1]

theorem honestView_pair (phase : Phase) (parts : C.Party → Parts C) {x a b : C.Party}
    (h : a = x ∨ b = x) :
    (honestView (E := E) phase parts x a).pair b = (parts a).pair b := by
  by_cases hax : a = x
  · subst hax; rw [honestView_self]
  · have hb : b = x := h.resolve_left hax
    subst hb
    rw [honestView_ne _ _ hax]
    cases phase <;>
      simp [readReveal, revealTo, List.getD_eq_getElem?_getD, Nat.add_comm 1]

theorem pairOf_left_or_right (i j : C.Party) (h : i ≠ j) :
    (C.pairOf i j h).1.1 = i ∨ (C.pairOf i j h).1.2 = i := by
  unfold Committee.pairOf
  split_ifs <;> simp

theorem det_deriveKeys (h : (t : ι) → hs.Range t) (phase : Phase) (i : C.Party)
    (view : C.Party → Parts C) : Det prims h (deriveKeys prims.hash phase i view) := by
  unfold deriveKeys
  dsimp only
  split_ifs
  all_goals refine Det.bind (by first | exact det_derive h _ _ _ | exact Det.pure h _) ?_
  all_goals refine Det.bind (Det.mapM _ fun T _ => ?_) ?_
  all_goals first
    | (split_ifs
       · exact det_derive h _ _ _
       · exact Det.pure h _)
    | refine Det.bind (Det.mapM _ fun j _ => ?_) (Det.pure h _)
  all_goals split_ifs
  all_goals first | exact Det.pure h _ | exact det_derive h _ _ _

theorem DL_deriveKeys (h : (t : ι) → hs.Range t) (phase : Phase) (i : C.Party)
    (view : C.Party → Parts C) :
    DL prims h (deriveKeys prims.hash phase i view) =
      (if phase = .seedGen then
          seedOf prims h (.derive phase .parameter (C.parties.map fun j => (view j).parameter))
        else zeroSeed,
        fun T => if i ∈ C.holders T then
          seedOf prims h (.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map
            fun j => (view j).term T)) else zeroSeed,
        fun j => if hj : j = i then zeroSeed else
          seedOf prims h (.derive phase .pair [(view (C.pairOf i j (Ne.symm hj)).1.1).pair
              (C.pairOf i j (Ne.symm hj)).1.2,
            (view (C.pairOf i j (Ne.symm hj)).1.2).pair (C.pairOf i j (Ne.symm hj)).1.1])) := by
  unfold deriveKeys
  split_ifs with hp <;> simp only [DL_bind, DL_pure, DL_derive, DL_mapM, DL_ite] <;>
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext x
  all_goals simp only [getD_terms_idxOf, getD_parties]
  all_goals split_ifs <;> simp [DL_derive, DL_pure]

/-- The input of the derivation of `P` in an honest seed generation. -/
def parameterInput (parts : C.Party → Parts C) : SetupQuery C :=
  .derive .seedGen .parameter (C.parties.map fun j => (parts j).parameter)

/-- The input of the derivation of the key of term `T` in an honest setup. -/
def termInput (phase : Phase) (parts : C.Party → Parts C) (T : C.Term) : SetupQuery C :=
  .derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j => (parts j).term T)

/-- The input of the derivation of the key of pair `p` in an honest setup. -/
def pairInput (phase : Phase) (parts : C.Party → Parts C) (p : C.Pair) : SetupQuery C :=
  .derive phase .pair [(parts p.1.1).pair p.1.2, (parts p.1.2).pair p.1.1]

theorem DL_deriveKeys_honest (h : (t : ι) → hs.Range t) (phase : Phase)
    (parts : C.Party → Parts C) (i : C.Party) :
    DL prims h (deriveKeys prims.hash phase i (honestView (E := E) phase parts i)) =
      (if phase = .seedGen then seedOf prims h (parameterInput parts) else zeroSeed,
        fun T => if i ∈ C.holders T then seedOf prims h (termInput phase parts T) else zeroSeed,
        fun j => if hj : j = i then zeroSeed else
          seedOf prims h (pairInput phase parts (C.pairOf i j (Ne.symm hj)))) := by
  rw [DL_deriveKeys]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · split_ifs with hp
    · subst hp
      simp [parameterInput, honestView_parameter]
    · rfl
  · funext T
    simp only
    split_ifs with hi
    · unfold termInput
      refine congrArg (fun l => seedOf prims h (.derive phase .term l))
        (List.map_congr_left fun k hk => ?_)
      exact honestView_term phase parts (by simpa using List.of_mem_filter hk) hi
    · rfl
  · funext j
    simp only
    split_ifs with hj
    · rfl
    · have hp := pairOf_left_or_right i j (Ne.symm hj)
      unfold pairInput
      rw [honestView_pair phase parts hp, honestView_pair phase parts hp.symm]

theorem isAbort_commitOutbox (k : C.Party) (commitments : List Seed) (j : C.Party) :
    Msg.isAbort (commitOutbox (E := E) k commitments j) = false := by
  unfold commitOutbox; split_ifs <;> rfl

theorem isAbort_revealOutbox (phase : Phase) (k : C.Party) (own : Parts C) (j : C.Party) :
    Msg.isAbort (revealOutbox (E := E) phase k own j) = false := by
  unfold revealOutbox; split_ifs <;> rfl

theorem isAbort_echoOutbox (phase : Phase) (k : C.Party)
    (keys : Seed × (C.Term → Seed) × (C.Party → Seed))
    (shared : List Seed) (j : C.Party) :
    Msg.isAbort (echoOutbox (E := E) phase k keys shared j) = false := by
  unfold echoOutbox; split_ifs <;> rfl

theorem det_commitQueries (h : (t : ι) → hs.Range t) (phase : Phase) (k : C.Party)
    (own : Parts C) : Det prims h (commitQueries prims.hash phase k own) :=
  Det.mapM _ fun _ _ => det_commit h _ _ _ _

theorem det_openQueries (h : (t : ι) → hs.Range t) (phase : Phase) (i : C.Party)
    (revealed : Mail C E) : Det prims h (openQueries prims.hash phase i revealed) :=
  Det.mapM _ fun _ _ => det_commit h _ _ _ _

theorem det_sharedQueries (h : (t : ι) → hs.Range t) (phase : Phase) (i : C.Party)
    (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    Det prims h (sharedQueries prims.hash phase i keys) :=
  Det.mapM _ fun _ _ => det_sharedKeys h _ _

theorem DL_commitQueries (h : (t : ι) → hs.Range t) (phase : Phase) (k : C.Party)
    (own : Parts C) :
    DL prims h (commitQueries prims.hash phase k own) =
      C.parties.map fun j => seedOf prims h (.commit phase k j (revealTo phase own k j)) := by
  simp [commitQueries, DL_mapM, DL_commit]

theorem openCheck_honest (h : (t : ι) → hs.Range t) (phase : Phase) (parts : C.Party → Parts C)
    (i : C.Party) :
    openCheck phase i (parts i)
      (fun k => commitOutbox (E := E) k (DL prims h (commitQueries prims.hash phase k (parts k))) i)
      (honestReveals phase parts i)
      (DL prims h (openQueries prims.hash phase i (honestReveals (E := E) phase parts i))) := by
  intro j hj
  rw [hashesOf_honestReveals phase parts hj]
  refine ⟨by cases phase <;> simp [revealTo], ?_⟩
  simp only [openQueries, DL_mapM, DL_commit, getD_parties]
  rw [hashesOf_honestReveals phase parts hj]
  simp only [commitOutbox, Ne.symm hj, ite_false, Msg.hashesOf, DL_commitQueries, getD_parties]

theorem echoCheck_honest (h : (t : ι) → hs.Range t) (phase : Phase) (parts : C.Party → Parts C)
    (i : C.Party) :
    let keys := fun x => DL prims h (deriveKeys prims.hash phase x (honestView (E := E) phase parts x))
    let shared := fun x => DL prims h (sharedQueries prims.hash phase x (keys x))
    echoCheck phase i (keys i) (shared i)
      (fun k => echoOutbox (E := E) phase k (keys k) (shared k) i) := by
  intro keys shared j hj
  simp only [echoOutbox, Ne.symm hj, ite_false, Msg.hashesOf]
  have hshared : ∀ x y, (shared x).getD y.val zeroSeed =
      seedOf prims h (.sharedKeys phase ((sharedTerms x y).map fun T =>
        if x ∈ C.holders T then seedOf prims h (termInput phase parts T) else zeroSeed)) := by
    intro x y
    simp only [shared, keys, sharedQueries, DL_mapM, DL_sharedKeys, getD_parties,
      DL_deriveKeys_honest]
  unfold echoOf
  rw [hshared, hshared, sharedTerms_comm j i]
  have hmap : ((sharedTerms i j).map fun T =>
        if j ∈ C.holders T then seedOf prims h (termInput phase parts T) else zeroSeed) =
      ((sharedTerms i j).map fun T =>
        if i ∈ C.holders T then seedOf prims h (termInput phase parts T) else zeroSeed) := by
    refine List.map_congr_left fun T hT => ?_
    simp only [sharedTerms, List.mem_filter, decide_eq_true_eq] at hT
    simp [hT.2.1, hT.2.2]
  rw [hmap]
  simp only [keys, DL_deriveKeys_honest]

end HonestSetup

section SeedGenRun

variable (prims : Primitives hs C)

/-- The keys of an operator from the keys that its seed generation derives. -/
def keysOf (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) : Tsig.Keys C :=
  ⟨halfOf 0 keys.1, keys.2.1, keys.2.2⟩

/-- A setup of `phase` of operator `i` from its parts, with the keys of the carrier. -/
def setupWith (phase : Phase) (i : C.Party) (own : Parts C) :
    PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C) :=
  commitRevealEcho prims.hash phase i own >>= fun keys => pure (keysOf keys)

/-- A setup of `phase` of operator `i`. -/
def setupKeys (phase : Phase) (i : C.Party) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C) :=
  localStep (liftComp sampleParts _) >>= fun own => setupWith prims phase i own

/-- A setup of `phase` after the commit round. -/
def setupRound1 (phase : Phase) (i : C.Party) (own : Parts C) :
    Mail C E → PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C) :=
  fun committed => exchange (revealOutbox phase i own) >>= fun revealed =>
    setupRest prims.hash phase i own committed revealed >>= fun keys => pure (keysOf keys)

/-- The step of operator `i` after the start of its setup. -/
def setupStart (phase : Phase) (i : C.Party) (own : Parts C) (commitments : List Seed) :
    Step (RoSpec hs C) C E RealSpec (Tsig.Keys C) :=
  .wait (commitOutbox i commitments) (exchangeResume (setupRound1 prims phase i own))

theorem advance_setupWith (phase : Phase) (i : C.Party) (parts : Parts C) :
    advance (setupWith (E := E) prims phase i parts).run =
      commitQueries prims.hash phase i parts >>= fun commitments =>
        pure (setupStart prims phase i parts commitments) := by
  unfold setupWith
  rw [advance_setup_start]
  rfl

theorem advance_seedGen (i : C.Party) :
    advance (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)).run =
      liftComp sampleParts (LocalSpec hs C) >>= fun own =>
        commitQueries prims.hash .seedGen i own >>= fun commitments =>
          pure (setupStart prims .seedGen i own commitments) := by
  have : (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)) =
      localStep (liftComp sampleParts _) >>= fun own =>
        commitRevealEcho prims.hash .seedGen i own >>= fun keys => pure (keysOf keys) := rfl
  rw [this, advance_localStep_bind]
  refine bind_congr fun own => ?_
  rw [advance_setup_start]
  rfl

/-- The seed generation after the parts, from the commitments on. -/
def seedGenRest (parts : C.Party → Parts C) :
    OracleComp (LocalSpec hs C) (C.Party → Option (Tsig.Keys C)) := do
  let commitments ← OverPermutation.sequenceFin fun j =>
    commitQueries prims.hash .seedGen j (parts j)
  honestRounds setupRounds fun j => setupStart (E := E) prims .seedGen j (parts j) (commitments j)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest seed generation samples all parts first. -/
theorem sameRun_seedGen :
    SameRun prims (honestStart (fun i =>
        (seedGen prims.hash i : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) >>=
        honestRounds setupRounds)
      (OverPermutation.sequenceFin (fun _ => liftComp sampleParts (LocalSpec hs C)) >>=
        seedGenRest (E := E) prims) := by
  unfold honestStart seedGenRest
  simp only [advance_seedGen]
  refine (sameRun_sequenceFin_dep prims _ _ (fun j own commitments =>
    setupStart (E := E) prims .seedGen j own commitments)).bind
    (fun steps => SameRun.refl prims _) |>.trans ?_
  simp only [bind_assoc, pure_bind]
  exact SameRun.refl prims _

/-- The keys of operator `i` in an honest seed generation with `H` fixed to `h`. -/
def honestKeys (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C) (i : C.Party) :
    Tsig.Keys C :=
  ⟨halfOf 0 (seedOf prims h (parameterInput parts)),
    fun T => if i ∈ C.holders T then seedOf prims h (termInput .seedGen parts T) else zeroSeed,
    fun j => if hj : j = i then zeroSeed else
      seedOf prims h (pairInput .seedGen parts (C.pairOf i j (Ne.symm hj)))⟩

theorem honestRounds_wait {α : Type} (fuel : ℕ)
    (outbox : C.Party → Mail C E) (f : C.Party → Mail C E → PartyM hs C E RealSpec α) :
    honestRounds (fuel + 1) (fun i => .wait (outbox i) (exchangeResume (f i))) =
      OverPermutation.sequenceFin (fun j => advance (exchangeResume (f j) fun k => outbox k j)) >>=
        honestRounds fuel := by
  rw [honestRounds_succ, honestStep_exchange]
  exact fun h => by
    have := h ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩
    simp [Step.isDone] at this

theorem keysOf_honest (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C) (i : C.Party) :
    keysOf (DL prims h (deriveKeys prims.hash .seedGen i (honestView (E := E) .seedGen parts i))) =
      honestKeys prims h parts i := by
  rw [DL_deriveKeys_honest]
  rfl

/-- The seed generation with `H` fixed gives the honest keys to every operator. -/
theorem simulateQ_fixedLocal_seedGenRest (h : (t : ι) → hs.Range t)
    (parts : C.Party → Parts C) :
    simulateQ (fixedLocal prims h) (seedGenRest (E := E) prims parts) =
      pure fun i => some (honestKeys prims h parts i) := by
  set keys := fun x => DL prims h (deriveKeys prims.hash .seedGen x
    (honestView (E := E) .seedGen parts x)) with hk
  set shared := fun x => DL prims h (sharedQueries prims.hash .seedGen x (keys x)) with hsh
  have h1 : ∀ j, advance (exchangeResume (setupRound1 (E := E) prims .seedGen j (parts j))
      fun k => commitOutbox k (DL prims h (commitQueries prims.hash .seedGen k (parts k))) j) =
      pure (.wait (revealOutbox .seedGen j (parts j)) (exchangeResume fun revealed =>
        setupRest prims.hash .seedGen j (parts j) (fun k => commitOutbox k
          (DL prims h (commitQueries prims.hash .seedGen k (parts k))) j) revealed >>=
          fun keys => pure (keysOf keys))) := by
    intro j
    rw [exchangeResume_of_no_abort _ _ fun k => isAbort_commitOutbox k _ j]
    exact advance_setup_reveal _ _ _ _
  have h2 : ∀ j, simulateQ (fixedLocal prims h) (advance (exchangeResume (fun revealed =>
        setupRest (G := RealSpec) prims.hash .seedGen j (parts j) (fun k => commitOutbox (E := E) k
          (DL prims h (commitQueries prims.hash .seedGen k (parts k))) j) revealed >>=
          fun keys => pure (keysOf keys)) fun k => revealOutbox .seedGen k (parts k) j)) =
      pure (Step.wait (G := RealSpec) (echoOutbox .seedGen j (keys j) (shared j))
        (exchangeResume fun received =>
          require (echoCheck .seedGen j (keys j) (shared j) received) >>= fun _ =>
            pure (keysOf (keys j)))) := by
    intro j
    rw [exchangeResume_of_no_abort _ _ fun k => isAbort_revealOutbox _ k _ j, advance_setupRest,
      simulateQ_bind, det_openQueries, pure_bind]
    split_ifs with hcheck
    · rw [simulateQ_bind, det_deriveKeys, pure_bind,
        simulateQ_bind, det_sharedQueries, pure_bind, simulateQ_pure]
      rfl
    · exact absurd (openCheck_honest prims h .seedGen parts j) hcheck
  have h3 : ∀ j, simulateQ (fixedLocal prims h) (advance (exchangeResume (fun received =>
        require (echoCheck .seedGen j (keys j) (shared j) received) >>= fun _ =>
          pure (keysOf (keys j)))
          fun k => echoOutbox (E := E) .seedGen k (keys k) (shared k) j)) =
      pure (Step.done (G := RealSpec) (some (honestKeys prims h parts j))) := by
    intro j
    rw [exchangeResume_of_no_abort _ _ fun k => isAbort_echoOutbox _ k _ _ j, advance_require_bind]
    split_ifs with hcheck
    · rw [advance_run_pure, simulateQ_pure, hk, keysOf_honest]
    · exact absurd (echoCheck_honest prims h .seedGen parts j) hcheck
  unfold seedGenRest
  rw [simulateQ_bind, simulateQ_sequenceFin]
  simp only [det_commitQueries]
  rw [sequenceFin_pure, pure_bind]
  show simulateQ _ (honestRounds (2 + 1) _) = _
  unfold setupStart
  rw [honestRounds_wait]
  simp only [h1]
  rw [sequenceFin_pure, pure_bind, honestRounds_wait, simulateQ_bind, simulateQ_sequenceFin]
  simp only [h2]
  rw [sequenceFin_pure, pure_bind, honestRounds_wait, simulateQ_bind, simulateQ_sequenceFin]
  simp only [h3]
  rw [sequenceFin_pure, pure_bind]
  rfl

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- A computation in front of another one, whose result is dropped, keeps the output of the other
one (lazy sampling). -/
theorem evalDist_run'_prepend {α β : Type} (W : OracleComp (LocalSpec hs C) β)
    (X : OracleComp (LocalSpec hs C) α) (s : hs.QueryCache) :
    (simulateQ (prims.localAnswer) (W >>= fun _ => X)).run' s =ᵈ
      (simulateQ (prims.localAnswer) X).run' s := by
  have hswap := sameRun_swap prims W X (fun _ x => pure x) s
  simp only [bind_pure] at hswap
  rw [StateT.run'_eq, StateT.run'_eq]
  refine (hswap.map _).trans ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [← StateT.run'_eq, StateT.run'_eq, map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun p _ => ?_
  exact evalDist_eq_pure_of_support _ _ fun y hy => by
    simp at hy
    exact hy.2.symm

/-- The bind of local computations from a cache, with continuations of the same output on every
reachable result and cache. -/
theorem evalDist_run'_bind_congr {α β : Type} (m : OracleComp (LocalSpec hs C) β)
    (f g : β → OracleComp (LocalSpec hs C) α) (s : hs.QueryCache)
    (h : ∀ p ∈ support ((simulateQ (prims.localAnswer) m).run s),
      (simulateQ (prims.localAnswer) (f p.1)).run' p.2 =ᵈ
        (simulateQ (prims.localAnswer) (g p.1)).run' p.2) :
    (simulateQ (prims.localAnswer) (m >>= f)).run' s =ᵈ
      (simulateQ (prims.localAnswer) (m >>= g)).run' s := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun p hp => by
    simpa [StateT.run'_eq] using h p hp

/-- All pairs, in one fixed order. -/
def pairList (C : Committee) : List C.Pair := (Finset.univ : Finset C.Pair).toList

/-- The derivations of an honest seed generation, namely `P`, the key of each term and the key of
each pair. -/
def seedGenInputs (parts : C.Party → Parts C) : List (SetupQuery C) :=
  parameterInput parts ::
    (C.terms.map (termInput .seedGen parts) ++ (pairList C).map (pairInput .seedGen parts))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The derivations of an honest seed generation, queried in a fixed order. -/
def seedGenDerivations (parts : C.Party → Parts C) : OracleComp (LocalSpec hs C) (List Seed) :=
  (seedGenInputs parts).mapM fun q => liftStreams (C := C)
    (prims.setupEquiv q <$> prims.setupQuery q)

/-- The keys of operator `i` from the values of the derivations. -/
def keysFromValues (values : List Seed) (i : C.Party) : Tsig.Keys C :=
  ⟨halfOf 0 (values.getD 0 zeroSeed),
    fun T => if i ∈ C.holders T then values.getD (1 + C.terms.idxOf T) zeroSeed else zeroSeed,
    fun j => if hj : j = i then zeroSeed else
      values.getD (1 + C.terms.length + (pairList C).idxOf (C.pairOf i j (Ne.symm hj))) zeroSeed⟩

theorem getD_pairList_idxOf {β : Type} (g : C.Pair → β) (d : β) (p : C.Pair) :
    ((pairList C).map g).getD ((pairList C).idxOf p) d = g p := by
  have hp : p ∈ pairList C := Finset.mem_toList.mpr (Finset.mem_univ p)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hp)]
  simp [List.getElem_idxOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem keysFromValues_map (h : (t : ι) → hs.Range t) (parts : C.Party → Parts C) (i : C.Party) :
    keysFromValues ((seedGenInputs parts).map (seedOf prims h)) i = honestKeys prims h parts i := by
  have hT : ∀ T, (C.terms.map (seedOf prims h ∘ termInput .seedGen parts) ++
      (pairList C).map (seedOf prims h ∘ pairInput .seedGen parts)).getD
      (C.terms.idxOf T) zeroSeed = seedOf prims h (termInput .seedGen parts T) := by
    intro T
    have hT : T ∈ C.terms := Finset.mem_toList.mpr (Finset.mem_univ T)
    have hlt := List.idxOf_lt_length_of_mem hT
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hlt),
      ← List.getD_eq_getElem?_getD]
    exact getD_terms_idxOf (seedOf prims h ∘ termInput .seedGen parts) zeroSeed T
  have hp : ∀ p, (C.terms.map (seedOf prims h ∘ termInput .seedGen parts) ++
      (pairList C).map (seedOf prims h ∘ pairInput .seedGen parts)).getD
      (C.terms.length + (pairList C).idxOf p) zeroSeed =
        seedOf prims h (pairInput .seedGen parts p) := by
    intro p
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    rw [← List.getD_eq_getElem?_getD]
    exact getD_pairList_idxOf (seedOf prims h ∘ pairInput .seedGen parts) zeroSeed p
  unfold keysFromValues honestKeys seedGenInputs
  simp only [List.map_cons, List.map_append, List.map_map]
  congr 1
  · funext T
    split_ifs
    · rw [Nat.add_comm, List.getD_cons_succ, hT]
    · rfl
  · funext j
    split_ifs
    · rfl
    · rw [Nat.add_assoc, Nat.add_comm, List.getD_cons_succ, hp]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem simulateQ_fixedLocal_seedGenDerivations (h : (t : ι) → hs.Range t)
    (parts : C.Party → Parts C) :
    simulateQ (fixedLocal prims h) (seedGenDerivations prims parts) =
      pure ((seedGenInputs parts).map (seedOf prims h)) := by
  have hq : ∀ q, Det prims h (liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q)) ∧
      DL prims h (liftStreams (C := C) (prims.setupEquiv q <$> prims.setupQuery q)) =
        seedOf prims h q := fun q => by
    constructor <;> simp [Det, DL, liftStreams, fixedLocal, fixedLocalId, fixedImpl] <;> rfl
  rw [seedGenDerivations, Det.mapM _ fun q _ => (hq q).1, DL_mapM]
  exact congrArg pure (List.map_congr_left fun q _ => (hq q).2)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftComp_sequenceFin {α : Type} {n : ℕ} (f : Fin n → ProbComp α) :
    liftComp (OverPermutation.sequenceFin f) (LocalSpec hs C) =
      OverPermutation.sequenceFin fun i => liftComp (f i) (LocalSpec hs C) :=
  simulateQ_sequenceFin _ f

theorem run'_localAnswer_liftComp_bind {α β : Type} (p : ProbComp α)
    (k : α → OracleComp (LocalSpec hs C) β) (s : hs.QueryCache) :
    (simulateQ (prims.localAnswer) (liftComp p (LocalSpec hs C) >>= k)).run' s =
      p >>= fun a => (simulateQ (prims.localAnswer) (k a)).run' s := by
  have hl : simulateQ (prims.localAnswer) (liftComp p (LocalSpec hs C)) =
      simulateQ (unifFwdImpl hs) p :=
    QueryImpl.simulateQ_add_liftComp_left (unifFwdImpl hs) _ p
  rw [simulateQ_bind, hl]
  rw [StateT.run'_eq, StateT.run_bind, unifFwdImpl.simulateQ_run, bind_map_left, map_bind]
  rfl

end SeedGenRun

section Uniform

/-- A computation whose outputs all have one probability is uniform. -/
theorem evalDist_eq_uniform_of_probOutput_eq {β : Type} [Fintype β] [SampleableType β]
    (mx : ProbComp β) (h : ∀ x y, Pr{let z ← mx}[z = x] = Pr{let z ← mx}[z = y]) : mx =ᵈ $ᵗ β := by
  refine OracleComp.evalDistEq_of_forall_prEvent_eq_output fun x => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  have hsum := OracleComp.tsum_prEvent_eq_one mx
  rw [tsum_fintype, Finset.sum_congr rfl (fun y _ => h y x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

theorem xor_bijective {n : ℕ} (c : BitVec n) : Function.Bijective fun y : BitVec n => y ^^^ c :=
  Function.Involutive.bijective (fun y => by simp)

/-- The lanewise sum of two seeds. -/
def seedXor (a b : Seed) : Seed := ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

theorem seedXor_seedXor (a c : Seed) : seedXor (seedXor a c) c = a := by
  cases a; simp [seedXor]

theorem seedXor_comm (a b : Seed) : seedXor a b = seedXor b a := by
  simp [seedXor, UInt64.xor_comm]

theorem seedXor_assoc (a b c : Seed) : seedXor (seedXor a b) c = seedXor a (seedXor b c) := by
  simp [seedXor, UInt64.xor_assoc]

theorem seedXor_eq_zero_iff (a b : Seed) : seedXor a b = zeroSeed ↔ a = b := by
  constructor
  · intro h
    have := seedXor_seedXor a b
    rw [h] at this
    rw [← this]
    cases b; simp [seedXor, zeroSeed]
  · rintro rfl
    simp [seedXor, zeroSeed]

theorem seedXor_bijective (c : Seed) : Function.Bijective fun y : Seed => seedXor y c :=
  Function.Involutive.bijective (fun y => seedXor_seedXor y c)

theorem lanes4_xor (x y : BitVec 256) :
    Tsig.lanes4 (x ^^^ y) = seedXor (Tsig.lanes4 x) (Tsig.lanes4 y) := by
  simp [Tsig.lanes4, seedXor, BitVec.extractLsb'_xor]

/-- Two 256-bit values with the same four lanes are equal. -/
theorem lanes4_injective : Function.Injective Tsig.lanes4 := by
  intro v w h
  simp only [Tsig.lanes4] at h
  injection h with h0 h1 h2 h3
  have k0 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h0)
  have k1 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h1)
  have k2 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h2)
  have k3 := fun j => congrArg (fun x => BitVec.getLsbD x j) (congrArg UInt64.toBitVec h3)
  simp only [BitVec.getLsbD_extractLsb'] at k0 k1 k2 k3
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ 192 ≤ i by omega)
    with h | h | h | h
  · simpa [h] using k0 i
  · have := k1 (i - 64)
    simp only [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, decide_true,
      Bool.true_and] at this
    exact this
  · have := k2 (i - 128)
    simp only [show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega, decide_true,
      Bool.true_and] at this
    exact this
  · have := k3 (i - 192)
    simp only [show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega, decide_true,
      Bool.true_and] at this
    exact this

theorem lanes4_bijective : Function.Bijective Tsig.lanes4 := by
  have h1 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨lanes4_injective,
    h1.trans (by convert card_seed.symm)⟩

/-- A list of uniform values, read as a function through an index, is a uniform function. -/
theorem evalDist_listFunction {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [SampleableType β] [SampleableType (α → β)]
    (L : List α) (idx : α → ℕ) (d : β) (hlen : L.length = Fintype.card α)
    (h1 : ∀ f : α → β, (fun a => (L.map f).getD (idx a) d) = f)
    (h2 : ∀ l : List β, l.length = L.length → L.map (fun a => l.getD (idx a) d) = l) :
    ((fun l a => l.getD (idx a) d) <$> L.mapM (fun _ => $ᵗ β)) =ᵈ $ᵗ (α → β) := by
  refine OracleComp.evalDistEq_of_forall_prEvent_eq_output fun f => ?_
  rw [prEvent_map, SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fun, ← hlen]
  have hlen' : ∀ l ∈ support (L.mapM fun _ => $ᵗ β), l.length = L.length :=
    List.length_of_mem_support_mapM _ L
  have hpoint : ∀ ys : List β, ys.length = L.length →
      Pr{let l ← L.mapM fun _ => $ᵗ β}[l = ys] = (Fintype.card β : ENNReal)⁻¹ ^ L.length := by
    clear hlen hlen' h1 h2
    induction L with
    | nil =>
      intro ys hys
      rw [List.length_nil, List.length_eq_zero_iff] at hys
      subst hys
      simp
    | cons a L ih =>
      intro ys hys
      rcases ys with _ | ⟨y, ys⟩
      · simp at hys
      rw [List.mapM_cons, OracleComp.prEvent_bind_eq_mul_of_unique _ _ y _ fun x' _ hx' => by
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
            exists_prop] at hx'
          obtain ⟨xs, -, hxs⟩ := hx'
          exact (List.cons.inj hxs).1.symm,
        SampleableType.prEvent_uniformSample_eq_singleton, bind_pure_comp,
        prEvent_map_injective _ (List.cons_injective) ys, ih ys (by simpa using hys),
        List.length_cons, pow_succ, mul_comm]
  rw [prEvent_congr_of_support _ _ (fun l => l = L.map f) fun l hl => ⟨fun e => by
        rw [← h2 l (hlen' l hl), e], fun e => by rw [e, h1]⟩, hpoint _ (by simp)]
  rw [Nat.cast_pow, ENNReal.inv_pow]

end Uniform

section Collision

open scoped ENNReal

theorem evalDist_sequenceFin_congr {α : Type} :
    ∀ {n : ℕ} (f g : Fin n → ProbComp α), (∀ i, f i =ᵈ g i) →
      OverPermutation.sequenceFin f =ᵈ OverPermutation.sequenceFin g
  | 0, f, g, _ => by simp only [OverPermutation.sequenceFin, EvalDistEq.refl]
  | n + 1, f, g, h => by
    simp only [OverPermutation.sequenceFin]
    exact (h 0).bind fun a => (evalDist_sequenceFin_congr _ _ fun i => h i.succ).bind_left _

/-- The parts of one operator with one coordinate shifted. -/
def shiftParts (own : Parts C) (term : Option C.Term) (pair : Option C.Party) (c : Seed) :
    Parts C :=
  ⟨own.parameter, fun T => if term = some T then seedXor (own.term T) c else own.term T,
    fun j => if pair = some j then seedXor (own.pair j) c else own.pair j⟩

theorem evalDist_shift_sampleParts (term : Option C.Term) (pair : Option C.Party) (c : Seed) :
    ((fun own => shiftParts own term pair c) <$> sampleParts (C := C)) =ᵈ sampleParts (C := C) := by
  obtain ⟨c', hc⟩ := lanes4_bijective.2 c
  have hterm : ((fun t (T : C.Term) => if term = some T then t T ^^^ c' else t T) <$>
      ($ᵗ (C.Term → BitVec 256))) =ᵈ $ᵗ (C.Term → BitVec 256) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (Function.Involutive.bijective fun t => by
      funext T; by_cases hT : term = some T <;> simp [hT])
  have hpair : ((fun p (j : C.Party) => if pair = some j then p j ^^^ c' else p j) <$>
      ($ᵗ (C.Party → BitVec 256))) =ᵈ $ᵗ (C.Party → BitVec 256) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (Function.Involutive.bijective fun p => by
      funext j; by_cases hj : pair = some j <;> simp [hj])
  have e : (fun own => shiftParts own term pair c) <$> sampleParts (C := C) = (do
      let parameter ← $ᵗ BitVec 256
      let t ← (fun t (T : C.Term) => if term = some T then t T ^^^ c' else t T) <$>
        ($ᵗ (C.Term → BitVec 256))
      let q ← (fun p (j : C.Party) => if pair = some j then p j ^^^ c' else p j) <$>
        ($ᵗ (C.Party → BitVec 256))
      pure (⟨Tsig.lanes4 parameter, fun T => Tsig.lanes4 (t T), fun j => Tsig.lanes4 (q j)⟩ :
        Parts C)) := by
    simp only [sampleParts, map_bind, map_pure, bind_map_left]
    refine bind_congr fun p => bind_congr fun t => bind_congr fun q => ?_
    congr 1
    simp only [shiftParts, Parts.mk.injEq, true_and]
    refine ⟨funext fun T => ?_, funext fun j => ?_⟩ <;> split_ifs <;> simp [lanes4_xor, hc]
  rw [e]
  unfold sampleParts
  exact EvalDistEq.bind_right _ fun parameter => hterm.bind fun t => hpair.bind_left _

/-- The parts of all operators with one coordinate of operator `a` shifted. -/
def shiftAt (a : C.Party) (term : Option C.Term) (pair : Option C.Party) (c : Seed)
    (parts : C.Party → Parts C) : C.Party → Parts C :=
  fun i => if i = a then shiftParts (parts i) term pair c else parts i

theorem evalDist_shiftAt (a : C.Party) (term : Option C.Term) (pair : Option C.Party) (c : Seed) :
    (shiftAt a term pair c <$> OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))) =ᵈ
      OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) := by
  have h := sequenceFin_bind_pure (m := ProbComp) (fun _ : C.Party => sampleParts (C := C))
    (fun i own => if i = a then shiftParts own term pair c else own)
  rw [map_eq_bind_pure_comp]
  have : (pure ∘ shiftAt a term pair c : (C.Party → Parts C) → ProbComp (C.Party → Parts C)) =
      fun rs => pure fun i => if i = a then shiftParts (rs i) term pair c else rs i := rfl
  rw [this, ← h]
  refine evalDist_sequenceFin_congr _ _ fun i => ?_
  by_cases hi : i = a
  · simp only [hi, ite_true]
    rw [bind_pure_comp]
    exact evalDist_shift_sampleParts _ _ _
  · simp only [hi, ite_false, bind_pure, EvalDistEq.refl]

/-- Two different coordinates of the parts collide with probability `2^-256`. -/
theorem probEvent_parts_collision (X Y : (C.Party → Parts C) → Seed) (a : C.Party)
    (term : Option C.Term) (pair : Option C.Party)
    (hX : ∀ c parts, X (shiftAt a term pair c parts) = seedXor (X parts) c)
    (hY : ∀ c parts, Y (shiftAt a term pair c parts) = Y parts) :
    Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
      X parts = Y parts] = (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  have huniform : ((fun parts => seedXor (X parts) (Y parts)) <$>
      OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))) =ᵈ $ᵗ Seed := by
    refine evalDist_eq_uniform_of_probOutput_eq _ fun u v => ?_
    have hshift : ((fun parts => seedXor (X parts) (Y parts)) <$>
          OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))) =ᵈ
        ((fun d => seedXor d (seedXor u v)) <$> ((fun parts => seedXor (X parts) (Y parts)) <$>
          OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)))) :=
      calc ((fun parts => seedXor (X parts) (Y parts)) <$>
            OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)) : ProbComp Seed)
          =ᵈ ((fun parts => seedXor (X parts) (Y parts)) <$> (shiftAt a term pair (seedXor u v) <$>
              OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))) :
                ProbComp Seed) :=
            ((evalDist_shiftAt a term pair (seedXor u v)).map _).symm
        _ = _ := by
            rw [Functor.map_map, Functor.map_map]
            congr 2
            funext parts
            simp only [hX, hY, seedXor_assoc, seedXor_comm (seedXor u v) (Y parts)]
    have hu : u = seedXor v (seedXor u v) := by
      rw [seedXor_comm v, seedXor_assoc, seedXor_comm v, ← seedXor_assoc, seedXor_seedXor]
    have key := prEvent_map_injective ((fun parts => seedXor (X parts) (Y parts)) <$>
      OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C)))
        (seedXor_bijective (seedXor u v)).1 v
    rw [← hu] at key
    exact (hshift.prEvent_eq _).trans key
  have : Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
        X parts = Y parts] =
      Pr{let z ← (fun parts => seedXor (X parts) (Y parts)) <$>
        OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[z = zeroSeed] := by
    rw [prEvent_map]
    exact prEvent_congr _ _ _ fun parts => (seedXor_eq_zero_iff _ _).symm
  rw [this, huniform.prEvent_eq, SampleableType.prEvent_uniformSample_eq_singleton]

theorem nodup_seedGenInputs (parts : C.Party → Parts C)
    (hT : ∀ T T', termInput .seedGen parts T = termInput .seedGen parts T' → T = T')
    (hp : ∀ p p', pairInput .seedGen parts p = pairInput .seedGen parts p' → p = p') :
    (seedGenInputs parts).Nodup := by
  unfold seedGenInputs
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, (Finset.nodup_toList _).map hT, (Finset.nodup_toList _).map hp, ?_⟩
  · simp [parameterInput, termInput, pairInput]
  · intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨T, -, rfl⟩ := ha
    obtain ⟨p, -, rfl⟩ := hb
    simp [termInput, pairInput] at e

theorem exists_first_holder (T : C.Term) :
    ∃ a rest, C.parties.filter (· ∈ C.holders T) = a :: rest := by
  have hcard : 0 < (C.holders T).card := by
    rw [Committee.holders, Finset.card_compl, Fintype.card_fin, T.2]
    unfold Committee.n
    have := C.one_le_t
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  rcases h : C.parties.filter (· ∈ C.holders T) with _ | ⟨a, rest⟩
  · have : j ∈ C.parties.filter (· ∈ C.holders T) := by simp [Committee.parties, hj]
    rw [h] at this
    cases this
  · exact ⟨a, rest, rfl⟩

theorem probEvent_termInput_eq (T T' : C.Term) :
    Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
      T ≠ T' ∧ termInput .seedGen parts T = termInput .seedGen parts T'] ≤
        (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  by_cases hTT : T = T'
  · refine le_of_eq_of_le ?_ zero_le
    simp only [hTT, ne_eq, not_true_eq_false, false_and]
    exact prEvent_false _
  obtain ⟨a, rest, ha⟩ := exists_first_holder T
  obtain ⟨b, rest', hb⟩ := exists_first_holder T'
  calc _ ≤ Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
        (parts a).term T = (parts b).term T'] := by
        refine prEvent_mono _ _ _ fun parts h => ?_
        have := h.2
        simp only [termInput, ha, hb, List.map_cons, SetupQuery.derive.injEq, true_and,
          List.cons.injEq] at this
        exact this.1
    _ = _ := probEvent_parts_collision (fun parts => (parts a).term T)
        (fun parts => (parts b).term T') a (some T)
        none (fun c parts => by simp [shiftAt, shiftParts]) (fun c parts => by
          by_cases hba : b = a <;> simp [shiftAt, shiftParts, hba, hTT])

theorem probEvent_pairInput_eq (p p' : C.Pair) :
    Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
      p ≠ p' ∧ pairInput .seedGen parts p = pairInput .seedGen parts p'] ≤
        (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  by_cases hpp : p = p'
  · refine le_of_eq_of_le ?_ zero_le
    simp only [hpp, ne_eq, not_true_eq_false, false_and]
    exact prEvent_false _
  calc _ ≤ Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
        (parts p.1.1).pair p.1.2 = (parts p'.1.1).pair p'.1.2] := by
        refine prEvent_mono _ _ _ fun parts h => ?_
        have := h.2
        simp only [pairInput, SetupQuery.derive.injEq, true_and, List.cons.injEq] at this
        exact this.1
    _ = _ := probEvent_parts_collision (fun parts => (parts p.1.1).pair p.1.2)
        (fun parts => (parts p'.1.1).pair p'.1.2) p.1.1 none (some p.1.2)
        (fun c parts => by simp [shiftAt, shiftParts]) (fun c parts => by
          have hne : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := fun ⟨h1, h2⟩ =>
            hpp (Subtype.ext (Prod.ext h1.symm h2.symm))
          by_cases h1 : p'.1.1 = p.1.1
          · have h2 : p'.1.2 ≠ p.1.2 := fun h2 => hne ⟨h1, h2⟩
            simp [shiftAt, shiftParts, h1, Ne.symm h2]
          · simp [shiftAt, h1])

/-- Two derivations of one kind collide with probability at most `derivedKeyCollision`. -/
theorem probEvent_seedGen_collision :
    Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
      ¬ (seedGenInputs parts).Nodup] ≤
      ((Fintype.card C.Term ^ 2 + Fintype.card C.Pair ^ 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  calc _ ≤ Pr{let parts ← OverPermutation.sequenceFin (fun _ : C.Party => sampleParts (C := C))}[
        (∃ T ∈ Finset.univ, ∃ T' ∈ Finset.univ,
          T ≠ T' ∧ termInput .seedGen parts T = termInput .seedGen parts T') ∨
        (∃ p ∈ Finset.univ, ∃ p' ∈ Finset.univ,
          p ≠ p' ∧ pairInput .seedGen parts p = pairInput .seedGen parts p')] := by
        refine prEvent_mono _ _ _ fun parts hbad => ?_
        by_contra hgood
        push Not at hgood
        exact hbad (nodup_seedGenInputs parts (fun T T' h => by_contra fun hne =>
          hgood.1 T (by simp) T' (by simp) hne h)
          fun p p' h => by_contra fun hne => hgood.2 p (by simp) p' (by simp) hne h)
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ (∑ T : C.Term, ∑ T' : C.Term, (Fintype.card Seed : ℝ≥0∞)⁻¹) +
        ∑ p : C.Pair, ∑ p' : C.Pair, (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
        gcongr
        · refine (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun T _ => ?_)
          exact (prEvent_exists_finset_le _ _ _).trans
            (Finset.sum_le_sum fun T' _ => probEvent_termInput_eq T T')
        · refine (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          exact (prEvent_exists_finset_le _ _ _).trans
            (Finset.sum_le_sum fun p' _ => probEvent_pairInput_eq p p')
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end Collision

section SeedGenCompleteness

open scoped ENNReal

theorem map_getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (L : List α) (hL : L.Nodup)
    (l : List Seed) (hl : l.length = L.length) :
    L.map (fun a => l.getD (L.idxOf a) zeroSeed) = l := by
  refine List.ext_getElem (by simp [hl]) fun k hk _ => ?_
  simp only [List.getElem_map, hL.idxOf_getElem k (by simpa using hk), List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa [hl] using hk)]
  rfl

theorem extractLsb_xor_setWidth (y : BitVec 256) (c : BitVec 128) :
    (y ^^^ c.setWidth 256).extractLsb' 0 128 = y.extractLsb' 0 128 ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  simp [hi, show i < 256 by omega]

/-- The low 128 bits of a uniform 256-bit value are uniform. -/
theorem evalDist_extractLsb :
    ((fun y : BitVec 256 => y.extractLsb' 0 128) <$> ($ᵗ BitVec 256) : ProbComp (BitVec 128)) =ᵈ
      $ᵗ BitVec 128 := by
  refine evalDist_eq_uniform_of_probOutput_eq _ fun x y => ?_
  have hU : ((fun z => z ^^^ (x ^^^ y).setWidth 256) <$> ($ᵗ BitVec 256)) =ᵈ $ᵗ BitVec 256 :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (xor_bijective _)
  have hshift : ((fun y : BitVec 256 => y.extractLsb' 0 128) <$> ($ᵗ BitVec 256) :
        ProbComp (BitVec 128)) =ᵈ
      ((fun d => d ^^^ (x ^^^ y)) <$> ((fun y : BitVec 256 => y.extractLsb' 0 128) <$>
        ($ᵗ BitVec 256) : ProbComp (BitVec 128))) :=
    calc ((fun y : BitVec 256 => y.extractLsb' 0 128) <$> ($ᵗ BitVec 256) : ProbComp (BitVec 128))
        =ᵈ ((fun y : BitVec 256 => y.extractLsb' 0 128) <$>
            ((fun z => z ^^^ (x ^^^ y).setWidth 256) <$> ($ᵗ BitVec 256)) : ProbComp (BitVec 128)) :=
          (hU.map _).symm
      _ = _ := by
          rw [Functor.map_map, Functor.map_map]
          congr 2
          funext z
          exact extractLsb_xor_setWidth z _
  have hx : x = y ^^^ (x ^^^ y) := by
    rw [BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have key := prEvent_map_injective ((fun y : BitVec 256 => y.extractLsb' 0 128) <$>
    ($ᵗ BitVec 256) : ProbComp (BitVec 128)) (xor_bijective (x ^^^ y)).1 y
  rw [← hx] at key
  exact (hshift.prEvent_eq _).trans key

/-- The first half of a uniform seed is a uniform `P`. -/
theorem evalDist_halfOf :
    (halfOf 0 <$> ($ᵗ Seed) : ProbComp PublicParam) =ᵈ (Tsig.lanes2 <$> ($ᵗ BitVec 128)) := by
  have hS : (Tsig.lanes4 <$> ($ᵗ BitVec 256)) =ᵈ ($ᵗ Seed) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective lanes4_bijective
  have hhalf : ∀ v : BitVec 256, halfOf 0 (Tsig.lanes4 v) = Tsig.lanes2 (v.extractLsb' 0 128) := by
    intro v
    simp [halfOf, Tsig.lanes4, Tsig.lanes2, BitVec.extractLsb'_extractLsb'_of_le]
  calc (halfOf 0 <$> ($ᵗ Seed) : ProbComp PublicParam)
      =ᵈ halfOf 0 <$> (Tsig.lanes4 <$> ($ᵗ BitVec 256)) := (hS.map _).symm
    _ = Tsig.lanes2 <$> ((fun y : BitVec 256 => y.extractLsb' 0 128) <$> ($ᵗ BitVec 256)) := by
        rw [Functor.map_map, Functor.map_map]
        congr 2
        funext v
        exact hhalf v
    _ =ᵈ _ := evalDist_extractLsb.map _

/-- The keys of operator `i` from `P`, the seeds and the pair keys. -/
def dealtKeys (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (i : C.Party) : Tsig.Keys C :=
  ⟨publicParam, fun T => if i ∈ C.holders T then seeds T else zeroSeed,
    fun j => if h : j = i then zeroSeed else pairKeys (C.pairOf i j (Ne.symm h))⟩

/-- Uniform values of the derivations give the keys of the trusted dealer. -/
theorem evalDist_keysFromValues (parts : C.Party → Parts C) :
    ((fun values (i : C.Party) => some (keysFromValues values i)) <$>
        (seedGenInputs parts).mapM (fun _ => $ᵗ Seed)) =ᵈ
      (do
        let publicParam ← $ᵗ BitVec 128
        let seeds ← $ᵗ (C.Term → BitVec 256)
        let pairKeys ← $ᵗ (C.Pair → BitVec 256)
        pure fun i => some (dealtKeys (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
          (fun p => Tsig.lanes4 (pairKeys p)) i) : ProbComp (C.Party → Option (Tsig.Keys C))) := by
  have hterms : ((fun (l : List Seed) (T : C.Term) => l.getD (C.terms.idxOf T) zeroSeed) <$>
      C.terms.mapM (fun _ => $ᵗ Seed)) =ᵈ $ᵗ (C.Term → Seed) :=
    evalDist_listFunction C.terms (C.terms.idxOf ·) zeroSeed (by simp [Committee.terms])
      (fun f => funext fun T => getD_terms_idxOf f zeroSeed T)
      (map_getD_idxOf C.terms (Finset.nodup_toList _))
  have hpairs : ((fun (l : List Seed) (p : C.Pair) => l.getD ((pairList C).idxOf p) zeroSeed) <$>
      (pairList C).mapM (fun _ => $ᵗ Seed)) =ᵈ $ᵗ (C.Pair → Seed) :=
    evalDist_listFunction (pairList C) ((pairList C).idxOf ·) zeroSeed (by simp [pairList])
      (fun f => funext fun p => getD_pairList_idxOf f zeroSeed p)
      (map_getD_idxOf (pairList C) (Finset.nodup_toList _))
  have hbij : ∀ (α : Type), Function.Bijective fun (f : α → BitVec 256) a => Tsig.lanes4 (f a) :=
    fun α => ⟨fun f g e => funext fun a => lanes4_injective (congrFun e a),
      fun g => ⟨fun a => (lanes4_bijective.2 (g a)).choose,
        funext fun a => (lanes4_bijective.2 (g a)).choose_spec⟩⟩
  have hcompT : ((fun (f : C.Term → BitVec 256) a => Tsig.lanes4 (f a)) <$>
      ($ᵗ (C.Term → BitVec 256))) =ᵈ $ᵗ (C.Term → Seed) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij C.Term)
  have hcompP : ((fun (f : C.Pair → BitVec 256) a => Tsig.lanes4 (f a)) <$>
      ($ᵗ (C.Pair → BitVec 256))) =ᵈ $ᵗ (C.Pair → Seed) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (hbij C.Pair)
  have hlen1 : ∀ l ∈ support (C.terms.mapM fun _ => $ᵗ Seed), l.length = C.terms.length :=
    List.length_of_mem_support_mapM _ _
  have hmapM : (seedGenInputs parts).mapM (fun _ => $ᵗ Seed) = (do
      let a ← $ᵗ Seed
      let l₁ ← C.terms.mapM (fun _ => $ᵗ Seed)
      let l₂ ← (pairList C).mapM (fun _ => $ᵗ Seed)
      pure (a :: (l₁ ++ l₂))) := by
    simp only [seedGenInputs, List.mapM_cons, List.mapM_append, List.mapM_map, bind_assoc, pure_bind]
    rfl
  have hkeys : ∀ a (l₁ l₂ : List Seed), l₁.length = C.terms.length → ∀ i,
      keysFromValues (a :: (l₁ ++ l₂)) i =
        dealtKeys (halfOf 0 a) (fun T => l₁.getD (C.terms.idxOf T) zeroSeed)
          (fun p => l₂.getD ((pairList C).idxOf p) zeroSeed) i := by
    intro a l₁ l₂ hl i
    have hT : ∀ T : C.Term, C.terms.idxOf T < l₁.length := fun T => hl ▸
      List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ T))
    unfold keysFromValues dealtKeys
    congr 1
    · funext T
      split_ifs
      · rw [Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hT T), ← List.getD_eq_getElem?_getD]
      · rfl
    · funext j
      split_ifs
      · rfl
      · rw [Nat.add_assoc, Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), ← hl, Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD]
  rw [hmapM]
  simp only [map_bind, map_pure]
  calc _ =ᵈ (do
        let a ← $ᵗ Seed
        let l₁ ← C.terms.mapM (fun _ => $ᵗ Seed)
        let l₂ ← (pairList C).mapM (fun _ => $ᵗ Seed)
        pure fun i => some (dealtKeys (halfOf 0 a) (fun T => l₁.getD (C.terms.idxOf T) zeroSeed)
          (fun p => l₂.getD ((pairList C).idxOf p) zeroSeed) i) :
            ProbComp (C.Party → Option (Tsig.Keys C))) := by
        refine EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_congr_of_support _
          fun l₁ hl₁ => EvalDistEq.bind_right _ fun l₂ => ?_
        simp only [hkeys a l₁ l₂ (hlen1 l₁ hl₁), EvalDistEq.refl]
    _ = (do
        let parameter ← (halfOf 0 <$> ($ᵗ Seed) : ProbComp PublicParam)
        let seeds ← (fun (l : List Seed) (T : C.Term) => l.getD (C.terms.idxOf T) zeroSeed) <$>
          C.terms.mapM (fun _ => $ᵗ Seed)
        let pairKeys ← (fun (l : List Seed) (p : C.Pair) => l.getD ((pairList C).idxOf p) zeroSeed)
          <$> (pairList C).mapM (fun _ => $ᵗ Seed)
        pure fun i => some (dealtKeys parameter seeds pairKeys i)) := by
        simp only [bind_map_left]
    _ =ᵈ (do
        let parameter ← (Tsig.lanes2 <$> ($ᵗ BitVec 128) : ProbComp PublicParam)
        let seeds ← (fun (f : C.Term → BitVec 256) T => Tsig.lanes4 (f T)) <$>
          ($ᵗ (C.Term → BitVec 256))
        let pairKeys ← (fun (f : C.Pair → BitVec 256) p => Tsig.lanes4 (f p)) <$>
          ($ᵗ (C.Pair → BitVec 256))
        pure fun i => some (dealtKeys parameter seeds pairKeys i)) := by
        refine evalDist_halfOf.bind fun _ => ?_
        refine (hterms.trans hcompT.symm).bind fun _ => ?_
        exact (hpairs.trans hcompP.symm).bind_left _
    _ = _ := by
        simp only [bind_map_left]

end SeedGenCompleteness

section Tail

variable (prims : Primitives hs C)

theorem costLe_simulateQ_leak [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {σ L R : Type}
    (impl : QueryImpl (LocalSpec hs C + (L →ₒ R))
      (StateT σ (OracleComp (WorldSpec (RoSpec hs C))))) (l : L) (st : σ) {n : ℕ}
    (h : CostLe prims ((impl (.inr l)).run st) n) :
    CostLe prims ((simulateQ impl (leak (hs := RoSpec hs C) (R := R) l)).run st) n := by
  unfold leak
  erw [simulateQ_query]
  simpa using h

/-- Marginalization remains valid for a randomized continuation, not just a deterministic map. -/
theorem seedGenUniform_update_bind {Ω α : Type} [Finite Ω] [DecidableEq Ω]
    [SampleableType (Ω → Seed)] (q : Ω) (k : (Ω → Seed) → ProbComp α) :
    (do let y ← $ᵗ Seed; let h ← $ᵗ (Ω → Seed); k (Function.update h q y)) =ᵈ
      (do let h ← $ᵗ (Ω → Seed); k h) := by
  exact evalDistEq_uniformSample_bind_update (R := Seed) q k

end Tail

end ThresholdLeanXmssSecurity
