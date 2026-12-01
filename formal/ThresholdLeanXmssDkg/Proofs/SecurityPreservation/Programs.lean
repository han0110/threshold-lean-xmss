module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.ReductionCost
public import ThresholdLeanXmssDkg.Proofs.Dealer

/-!
# The forwarded calls of an emulated operator

An emulated honest operator forwards the calls of a class `p` of its local calls.
`HashCost p hash` says that each setup hash and each stream is no call of `p`, and that a call of
`lanes` or of the PRF is at most one.
Then a ceremony forwards two calls for each term and each point of its jobs, and the program of
one operator in one run of a tree forwards at most `operatorCalls C tree` calls.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open PFunctor.FreeM (costWith cost costWith_mono costWith_le_cost_add)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {ι : Type} {hs : OracleSpec ι}

/-! ## The forwarded calls of the programs -/

section Programs

variable {E : Type} (p : (unifSpec + hs).Domain → Prop) [DecidablePred p]

/-- The charge of the local calls of the class `p`. -/
abbrev indicator (t : (unifSpec + hs).Domain) : ℕ := if p t then 1 else 0

/-- A local computation forwards at most the calls of `p` as a computation of an operator. -/
theorem cost_liftComp_party {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    cost (partyCharge (E := E) (C := C) (indicator p)) (liftComp oa (PartySpec hs C E RealSpec)) ≤
      cost (fun t => (indicator p t : ℕ∞)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind t k ih =>
    have e : liftComp (liftM (OracleSpec.query t) >>= k) (PartySpec hs C E RealSpec) =
        (liftM ((PartySpec hs C E RealSpec).query (.inl (.inl t))) :
          OracleComp (PartySpec hs C E RealSpec) _) >>=
          fun u => liftComp (k u) (PartySpec hs C E RealSpec) := by
      rw [liftComp_bind]
      rcases t with _ | _ <;> rfl
    rw [e, cost, cost, costWith_query_bind, costWith_query_bind]
    exact add_le_add le_rfl (iSup_mono ih)

/-- An operator program forwards at most `n` calls on each path. -/
def PartyCost {α : Type} (x : PartyM hs C E RealSpec α) (n : ℕ∞) : Prop :=
  cost (partyCharge (indicator p)) x.run ≤ n

/-- A program on a state forwards at most `n` calls from each state. -/
def StateCost {σ α : Type} (x : StateT σ (PartyM hs C E RealSpec) α) (n : ℕ∞) : Prop :=
  ∀ s, PartyCost p (x.run s) n

namespace PartyCost

variable {p} {α β : Type}

theorem mono {x : PartyM hs C E RealSpec α} {n m : ℕ∞} (h : PartyCost p x n) (hnm : n ≤ m) :
    PartyCost p x m :=
  le_trans h hnm

theorem pure (a : α) (n : ℕ∞) : PartyCost p (Pure.pure a : PartyM hs C E RealSpec α) n :=
  cost_pure_le _ _ _

theorem failure (n : ℕ∞) : PartyCost p (failure : PartyM hs C E RealSpec α) n :=
  cost_pure_le _ _ _

theorem bind {x : PartyM hs C E RealSpec α} {f : α → PartyM hs C E RealSpec β} {n m : ℕ∞}
    (h : PartyCost p x n) (hf : ∀ a, PartyCost p (f a) m) : PartyCost p (x >>= f) (n + m) := by
  unfold PartyCost
  rw [OptionT.run_bind]
  refine cost_bind_le_add h fun o => ?_
  cases o with
  | none => exact cost_pure_le _ _ _
  | some a => exact hf a

theorem bind_zero {x : PartyM hs C E RealSpec α} {f : α → PartyM hs C E RealSpec β} {m : ℕ∞}
    (h : PartyCost p x 0) (hf : ∀ a, PartyCost p (f a) m) : PartyCost p (x >>= f) m := by
  simpa using bind h hf

theorem localStep {oa : OracleComp (unifSpec + hs) α} {n : ℕ} (h : IsQueryBoundP oa p n) :
    PartyCost p (Dkg.localStep oa : PartyM hs C E RealSpec α) n := by
  unfold PartyCost Dkg.localStep
  change cost _ (liftComp oa (PartySpec hs C E RealSpec) >>= fun a => Pure.pure (some a)) ≤ (n : ℕ∞)
  exact (cost_bind_le_add (m := 0) ((cost_liftComp_party p oa).trans
    ((isQueryBoundP_iff_cost_le oa p n).1 h)) fun a => cost_pure_le _ (some a) 0).trans
    (le_of_eq (add_zero _))

theorem require (P : Prop) : PartyCost p (Dkg.require P : PartyM hs C E RealSpec Unit) 0 := by
  unfold Dkg.require
  split_ifs
  · exact pure _ _
  · exact failure _

theorem exchange (outbox : Mail C E) :
    PartyCost p (Dkg.exchange outbox : PartyM hs C E RealSpec _) 0 := by
  unfold Dkg.exchange PartyCost
  rw [OptionT.run_bind, OptionT.run_lift]
  refine (cost_bind_le_add (n := 0) (m := 0) ?_ fun o => ?_).trans (by simp)
  · refine (cost_bind_le_add (m := 0) (cost_query_le _) fun _ => cost_pure_le _ _ _).trans
      (by simp [partyCost])
  · rcases o with _ | inbox
    · exact cost_pure_le _ _ _
    · dsimp only [Option.elim]
      split_ifs <;> exact cost_pure_le _ _ _

theorem mapM (f : α → PartyM hs C E RealSpec β) (n : α → ℕ∞) (hf : ∀ a, PartyCost p (f a) (n a)) :
    ∀ xs : List α, PartyCost p (xs.mapM f) (xs.map n).sum
  | [] => pure _ _
  | a :: xs => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact (bind (hf a) fun b => (bind (mapM f n hf xs) fun bs => pure (b :: bs) 0)).mono
      (by simp)

theorem map {x : PartyM hs C E RealSpec α} (f : α → β) {n : ℕ∞} (h : PartyCost p x n) :
    PartyCost p (f <$> x) n := by
  unfold PartyCost at h ⊢
  rw [OptionT.run_map]
  exact cost_map_le _ h

end PartyCost

namespace StateCost

variable {p} {σ α β : Type}

theorem mono {x : StateT σ (PartyM hs C E RealSpec) α} {n m : ℕ∞} (h : StateCost p x n)
    (hnm : n ≤ m) : StateCost p x m := fun s => (h s).mono hnm

theorem pure (a : α) (n : ℕ∞) : StateCost p (Pure.pure a : StateT σ (PartyM hs C E RealSpec) α) n :=
  fun _ => PartyCost.pure _ _

theorem bind {x : StateT σ (PartyM hs C E RealSpec) α} {f : α → StateT σ (PartyM hs C E RealSpec) β}
    {n m : ℕ∞} (h : StateCost p x n) (hf : ∀ a, StateCost p (f a) m) :
    StateCost p (x >>= f) (n + m) := fun s =>
  PartyCost.bind (h s) fun a => hf a.1 a.2

theorem bind_zero {x : StateT σ (PartyM hs C E RealSpec) α}
    {f : α → StateT σ (PartyM hs C E RealSpec) β} {m : ℕ∞}
    (h : StateCost p x 0) (hf : ∀ a, StateCost p (f a) m) : StateCost p (x >>= f) m := by
  simpa using bind h hf

theorem bind_zero' {x : StateT σ (PartyM hs C E RealSpec) α}
    {f : α → StateT σ (PartyM hs C E RealSpec) β} {n : ℕ∞}
    (h : StateCost p x n) (hf : ∀ a, StateCost p (f a) 0) : StateCost p (x >>= f) n := by
  simpa using bind h hf

theorem lift {x : PartyM hs C E RealSpec α} {n : ℕ∞} (h : PartyCost p x n) :
    StateCost p (StateT.lift x : StateT σ (PartyM hs C E RealSpec) α) n := fun s => by
  change PartyCost p (x >>= fun a => Pure.pure (a, s)) n
  simpa using PartyCost.bind h fun a => PartyCost.pure (a, s) 0

theorem get : StateCost p (MonadState.get : StateT σ (PartyM hs C E RealSpec) σ) 0 :=
  fun _ => PartyCost.pure _ _

theorem set (s : σ) : StateCost p (MonadState.set s : StateT σ (PartyM hs C E RealSpec) PUnit) 0 :=
  fun _ => PartyCost.pure _ _

theorem modify (f : σ → σ) : StateCost p (modify f : StateT σ (PartyM hs C E RealSpec) PUnit) 0 :=
  fun _ => PartyCost.pure _ _

theorem modifyGet (f : σ → α × σ) :
    StateCost p (MonadState.modifyGet f : StateT σ (PartyM hs C E RealSpec) α) 0 :=
  fun _ => PartyCost.pure _ _

theorem map {x : StateT σ (PartyM hs C E RealSpec) α} (f : α → β) {n : ℕ∞} (h : StateCost p x n) :
    StateCost p (f <$> x) n := by
  rw [map_eq_bind_pure_comp]
  exact bind_zero' h fun _ => pure _ _

theorem foldlM_zero {γ : Type} (f : α → γ → StateT σ (PartyM hs C E RealSpec) α)
    (hf : ∀ a g, StateCost p (f a g) 0) :
    ∀ (xs : List γ) (a : α), StateCost p (xs.foldlM f a) 0
  | [], a => pure _ _
  | g :: xs, a => by
    rw [List.foldlM_cons]
    exact bind_zero (hf a g) fun a' => foldlM_zero f hf xs a'

theorem mapM (f : α → StateT σ (PartyM hs C E RealSpec) β) (n : α → ℕ∞)
    (hf : ∀ a, StateCost p (f a) (n a)) :
    ∀ xs : List α, StateCost p (xs.mapM f) (xs.map n).sum
  | [] => pure _ _
  | a :: xs => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact (bind (hf a) fun b => (bind (mapM f n hf xs) fun bs => pure (b :: bs) 0)).mono (by simp)

end StateCost

end Programs

/-! ## Query bounds on lists -/

theorem isQueryBoundP_mapM {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop} [DecidablePred p]
    (f : α → OracleComp spec β) (n : α → ℕ) (hf : ∀ a, IsQueryBoundP (f a) p (n a)) :
    ∀ xs : List α, IsQueryBoundP (xs.mapM f) p (xs.map n).sum
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    exact isQueryBoundP_bind (hf a) fun _ _ => (isQueryBoundP_bind (isQueryBoundP_mapM f n hf xs)
      fun _ _ => isQueryBoundP_pure p _ 0).mono (by omega)

theorem isQueryBoundP_mapM_zero {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec β) (hf : ∀ a, IsQueryBoundP (f a) p 0)
    (xs : List α) : IsQueryBoundP (xs.mapM f) p 0 := by
  simpa using isQueryBoundP_mapM f (fun _ => 0) hf xs

theorem isQueryBoundP_flatMapM {κ α β : Type} {spec : OracleSpec κ} {p : κ → Prop}
    [DecidablePred p] (f : α → OracleComp spec (List β)) (n : ℕ)
    (hf : ∀ a, IsQueryBoundP (f a) p n) :
    ∀ xs : List α, IsQueryBoundP (xs.flatMapM f) p (xs.length * n)
  | [] => isQueryBoundP_pure _ _ _
  | a :: xs => by
    rw [List.flatMapM_cons]
    refine (isQueryBoundP_bind (hf a) fun _ _ => isQueryBoundP_bind
      (isQueryBoundP_flatMapM f n hf xs) fun _ _ => isQueryBoundP_pure p _ 0).mono ?_
    simp only [List.length_cons]
    ring_nf
    omega

/-! ## The hash calls of an emulated operator -/

/-- The hash calls of `hash` in the class `p`: no setup hash and no stream is in it, and a call of
`lanes` or of the PRF is at most one. -/
structure HashCost (p : (unifSpec + hs).Domain → Prop) [DecidablePred p]
    (hash : Hash C (OracleComp (unifSpec + hs))) : Prop where
  lanes : ∀ x, IsQueryBoundP (hash.lanes x) p 1
  prf : ∀ seed x, IsQueryBoundP (hash.prf seed x) p 1
  commit : ∀ phase i j reveal, IsQueryBoundP (hash.commit phase i j reveal) p 0
  derive : ∀ phase kind parts, IsQueryBoundP (hash.derive phase kind parts) p 0
  sharedKeys : ∀ phase keys, IsQueryBoundP (hash.sharedKeys phase keys) p 0
  copy : ∀ values, IsQueryBoundP (hash.copy values) p 0
  history : ∀ values, IsQueryBoundP (hash.history values) p 0
  digest : ∀ salt history, IsQueryBoundP (hash.digest salt history) p 0
  coinKey : ∀ tag label values, IsQueryBoundP (hash.coinKey tag label values) p 0
  expand : ∀ key index, IsQueryBoundP (hash.expand key index) p 0
  voteSeed : ∀ publicParam, IsQueryBoundP (hash.voteSeed publicParam) p 0
  voteTop : ∀ leaves root, IsQueryBoundP (hash.voteTop leaves root) p 0
  voteBottom : ∀ b tree, IsQueryBoundP (hash.voteBottom b tree) p 0
  stream : ∀ name key ρ idx position, IsQueryBoundP (hash.stream name key ρ idx position) p 0
  coin : ∀ n, ¬ p (.inl n)

/-! ## The setups and the building blocks forward no call -/

section Blocks

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

include hh

/-- A private sample forwards no call. -/
theorem isQueryBoundP_liftComp_prob {α : Type} (q : ProbComp α) :
    IsQueryBoundP (liftComp q (unifSpec + hs)) p 0 := by
  induction q using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [liftComp_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := unifSpec + hs) _ (.inl t) 0).2
      fun h => absurd h (hh.coin t)) fun u => ih u

theorem deriveKeys_cost (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    IsQueryBoundP (deriveKeys hash phase i view) p 0 := by
  unfold deriveKeys
  split_ifs <;> refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_bind_zero _ _
    (isQueryBoundP_mapM_zero (p := p) _ (fun T => ?_) _) fun _ => isQueryBoundP_bind_zero _ _
      (isQueryBoundP_mapM_zero (p := p) _ (fun j => ?_) _) fun _ => isQueryBoundP_pure _ _ _
  all_goals first
    | exact isQueryBoundP_pure _ _ _
    | exact hh.derive _ _ _
    | (split_ifs
       · exact hh.derive _ _ _
       · exact isQueryBoundP_pure _ _ _)
    | (split
       · exact isQueryBoundP_pure _ _ _
       · exact hh.derive _ _ _)

/-- A setup with commit, reveal and echo forwards no call. -/
theorem commitRevealEcho_cost (phase : Phase) (i : C.Party) (own : Parts C) :
    PartyCost (E := E) p (commitRevealEcho hash phase i own) 0 := by
  unfold commitRevealEcho
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.commit _ _ _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.commit _ _ _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.require _) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (deriveKeys_cost hh _ _ _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun j => hh.sharedKeys _ _) _)) fun _ => ?_
  refine PartyCost.bind_zero (PartyCost.exchange _) fun _ => ?_
  exact PartyCost.bind_zero (PartyCost.require _) fun _ => PartyCost.pure _ _

theorem seedGenWith_cost (i : C.Party) (parts : Parts C) :
    PartyCost (E := E) p (seedGenWith hash i parts) 0 := by
  unfold seedGenWith
  exact PartyCost.bind_zero (commitRevealEcho_cost hh _ _ _) fun _ => PartyCost.pure _ _

theorem prssSetup_cost (i : C.Party) : PartyCost (E := E) p (prssSetup hash i) 0 := by
  unfold prssSetup prssSetupWith
  exact PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_liftComp_prob hh _)) fun _ =>
    PartyCost.bind_zero (commitRevealEcho_cost hh _ _ _) fun _ => PartyCost.pure _ _

theorem prgBits_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP (prgBits hash name key ρ idx count) p 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_mapM_zero (p := p) _ (fun _ => hh.stream _ _ _ _ _) _)
    fun _ => isQueryBoundP_pure _ _ _

omit hh in
theorem prssRandomness_cost [Field E] [Algebra Bit E] (ctx : Context C) {R : Type} [Zero R]
    (codec : Codec hs C E R)
    (hdraw : ∀ name key ρ idx count, IsQueryBoundP (codec.draw name key ρ idx count) p 0)
    (idx count : ℕ) :
    StateCost p (prssRandomness ctx codec idx count : RunM hs C E RealSpec _) 0 := by
  unfold prssRandomness freshLabel
  refine StateCost.bind_zero (StateCost.modifyGet _) fun ρ => ?_
  refine StateCost.bind_zero (StateCost.lift (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p)
    _ (fun T => ?_) _))) fun _ => ?_
  · split_ifs
    · exact hdraw _ _ _ _ _
    · exact isQueryBoundP_pure _ _ _
  refine StateCost.bind_zero (StateCost.lift (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p)
    _ (fun j => ?_) _))) fun _ => StateCost.pure _ _
  split
  · exact isQueryBoundP_pure _ _ _
  · exact hdraw _ _ _ _ _

theorem bitCodec_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP ((bitCodec hash (E := E)).draw name key ρ idx count) p 0 :=
  prgBits_cost hh name key ρ idx count

variable [Field E] [Algebra Bit E] (K : Constants C E) (ctx : Context C)

theorem elementCodec_cost (name : KeyName C) (key : Seed) (ρ idx count : ℕ) :
    IsQueryBoundP ((elementCodec hash K).draw name key ρ idx count) p 0 :=
  isQueryBoundP_bind_zero _ _ (prgBits_cost hh _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

omit hh in
theorem reshare_cost {R : Type} [Field R] (codec : Codec hs C E R) (randomness : PrssOutput C R)
    (v : ℕ → R) (count : ℕ) :
    StateCost p (reshare K ctx codec randomness v count : RunM hs C E RealSpec _) 0 := by
  rcases randomness with ⟨r, Z⟩
  unfold reshare record
  exact StateCost.bind_zero (StateCost.lift (PartyCost.exchange _)) fun _ =>
    StateCost.bind_zero (StateCost.modify _) fun _ => StateCost.pure _ _

omit hh in
theorem reshareCollector_cost (randomness : PrssOutput C Bit) (v : ℕ → Bit) (count : ℕ) :
    StateCost p (reshareCollector hash K ctx randomness v count : RunM hs C E RealSpec _) 0 := by
  rcases randomness with ⟨r, Z⟩
  unfold reshareCollector record
  exact StateCost.bind_zero (StateCost.lift (PartyCost.exchange _)) fun _ =>
    StateCost.bind_zero (StateCost.lift (PartyCost.exchange _)) fun _ =>
      StateCost.bind_zero (StateCost.modify _) fun _ => StateCost.pure _ _

omit hh in
theorem openSh_cost (v : ℕ → E) (count : ℕ) :
    PartyCost p (openSh K ctx v count : PartyM hs C E RealSpec _) 0 :=
  PartyCost.bind_zero (PartyCost.exchange _) fun _ =>
    PartyCost.bind_zero (PartyCost.require _) fun _ => PartyCost.pure _ _

theorem findChallenge_cost (key : Seed) :
    ∀ tries index, IsQueryBoundP (findChallenge hash K key tries index) p 0 := by
  intro tries
  induction tries with
  | zero => intro index; exact isQueryBoundP_pure _ _ _
  | succ tries ih =>
    intro index
    unfold findChallenge
    refine isQueryBoundP_bind_zero _ _ (hh.expand _ _) fun r => ?_
    dsimp only
    generalize Classical.propDecidable (elementOfHash K r ≠ 0 ∧ elementOfHash K r ≠ 1) = d
    rcases d with ⟨_ | _, _⟩
    · exact ih _
    · exact isQueryBoundP_pure _ _ _

theorem coin_cost (count : ℕ) :
    StateCost p ((realCheckBuildingBlocks hash K ctx).coin count : RunM hs C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks coinWith
  exact StateCost.bind_zero (prssRandomness_cost ctx _ (elementCodec_cost hh K) _ _) fun _ =>
    StateCost.bind_zero (StateCost.lift (openSh_cost K ctx _ _)) fun _ => StateCost.pure _ _

theorem extendMult_cost (products : List (Product C E)) :
    StateCost p ((realCheckBuildingBlocks hash K ctx).extendMult products :
      RunM hs C E RealSpec _) 0 := by
  unfold realCheckBuildingBlocks
  exact StateCost.bind_zero (prssRandomness_cost ctx _ (elementCodec_cost hh K) _ _) fun _ =>
    reshare_cost K ctx _ _ _ _

theorem coinKey_cost :
    StateCost p (coinKey hash K (realCheckBuildingBlocks hash K ctx) :
      RunM hs C E RealSpec _) 0 := by
  unfold coinKey
  exact StateCost.bind_zero StateCost.get fun _ => StateCost.bind_zero (coin_cost hh K ctx 2)
    fun _ => StateCost.lift (PartyCost.localStep (hh.coinKey _ _ _))

theorem challenge_cost :
    StateCost p (challenge hash K (realCheckBuildingBlocks hash K ctx) :
      RunM hs C E RealSpec _) 0 := by
  unfold challenge
  refine StateCost.bind_zero (coinKey_cost hh K ctx) fun key => ?_
  refine StateCost.bind_zero (StateCost.lift (PartyCost.localStep
    (findChallenge_cost hh K key _ _))) fun r => ?_
  split
  · exact StateCost.pure _ _
  · exact StateCost.lift (PartyCost.failure _)

theorem expand_cost (key : Seed) (count : ℕ) :
    StateCost p (expand hash K key count : RunM hs C E RealSpec _) 0 := by
  unfold expand
  exact StateCost.lift (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun _ => (isQueryBoundP_map_iff _ _ _).2 (hh.expand _ _)) _))

omit [Field E] [Algebra Bit E] in
theorem compareDigests_cost (salts : Shares C Bit) :
    StateCost p (compareDigests hash ctx salts : RunM hs C E RealSpec Unit) 0 := by
  unfold compareDigests
  refine StateCost.bind_zero StateCost.get fun st => ?_
  refine StateCost.bind_zero (StateCost.lift (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p)
    _ (fun T => ?_) _))) fun _ => ?_
  · split_ifs
    · exact isQueryBoundP_bind_zero _ _ (hh.history _) fun _ => hh.digest _ _
    · exact isQueryBoundP_pure _ _ _
  · exact StateCost.bind_zero (StateCost.lift (PartyCost.exchange _)) fun _ =>
      StateCost.lift (PartyCost.require _)

theorem openRep_cost (v : Shares C Bit) (count : ℕ) :
    PartyCost p (openRep hash K ctx v count : PartyM hs C E RealSpec _) 0 := by
  unfold openRep
  exact PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
    (fun T => hh.copy _) _)) fun _ =>
    PartyCost.bind_zero (PartyCost.exchange _) fun _ =>
      PartyCost.bind_zero (PartyCost.localStep (isQueryBoundP_mapM_zero (p := p) _
        (fun T => hh.copy _) _)) fun _ =>
        PartyCost.bind_zero (PartyCost.require _) fun _ => PartyCost.pure _ _

/-- The real check forwards no call. -/
theorem check_cost (tuples : List (Tuple C)) :
    StateCost p (check hash K ctx (realCheckBuildingBlocks hash K ctx) tuples :
      RunM hs C E RealSpec Unit) 0 := by
  unfold check
  dsimp only
  split_ifs with hz
  · exact StateCost.pure _ _
  refine StateCost.bind_zero (coinKey_cost hh K ctx) fun key => ?_
  refine StateCost.bind_zero (expand_cost hh K key _) fun τ => ?_
  refine StateCost.bind_zero (StateCost.lift (PartyCost.require _)) fun _ => ?_
  refine StateCost.bind_zero (StateCost.foldlM_zero _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨xs, ys, D⟩
    exact StateCost.bind_zero (extendMult_cost hh K ctx _) fun _ =>
      StateCost.bind_zero (challenge_cost hh K ctx) fun _ => StateCost.pure _ _
  rcases v with ⟨xs, ys, D⟩
  refine StateCost.bind_zero (StateCost.foldlM_zero _ (fun v j => ?_) _ _) fun v => ?_
  · rcases v with ⟨A, B, D⟩
    exact StateCost.bind_zero (extendMult_cost hh K ctx _) fun _ =>
      StateCost.bind_zero (challenge_cost hh K ctx) fun _ => StateCost.pure _ _
  rcases v with ⟨A, B, D⟩
  refine StateCost.bind_zero (prssRandomness_cost ctx _ (elementCodec_cost hh K) _ _)
    fun w => ?_
  refine StateCost.bind_zero (extendMult_cost hh K ctx _) fun q => ?_
  refine StateCost.bind_zero (prssRandomness_cost ctx _ (bitCodec_cost hh) _ _) fun salts => ?_
  refine StateCost.bind_zero (compareDigests_cost hh ctx _) fun _ => ?_
  exact StateCost.bind_zero (challenge_cost hh K ctx) fun _ =>
    StateCost.bind_zero (StateCost.lift (openSh_cost K ctx _ _)) fun _ =>
      StateCost.lift (PartyCost.require _)

theorem mult_cost (mode : ReshareMode) (x y : Shares C Bit) (count : ℕ) :
    StateCost p ((realRunBuildingBlocks hash K ctx mode).mult x y count :
      RunM hs C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks reshareWith
  refine StateCost.bind_zero (prssRandomness_cost ctx _ (bitCodec_cost hh) _ _) fun r => ?_
  cases mode
  · exact reshare_cost K ctx _ _ _ _
  · exact reshareCollector_cost K ctx _ _ _

theorem rerand_cost (mode : ReshareMode) (v : Shares C Bit) (count : ℕ) :
    StateCost p ((realRunBuildingBlocks hash K ctx mode).rerand v count :
      RunM hs C E RealSpec _) 0 := by
  unfold realRunBuildingBlocks
  exact StateCost.bind_zero (prssRandomness_cost ctx _ (bitCodec_cost hh) _ _) fun _ =>
    reshare_cost K ctx _ _ _ _

end Blocks

/-! ## The forwarded calls of a ceremony -/

section Ceremony

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

theorem terms_length_eq : C.terms.length = termCount C := by
  simp [Committee.terms, termCount, Fintype.card_finset_len]

include hh

theorem F_cost (seeds : C.Term → Seed) (x : Tsig.Point) :
    IsQueryBoundP (Tsig.F hash.toHash seeds x) p C.terms.length := by
  unfold Tsig.F
  refine (isQueryBoundP_bind (isQueryBoundP_mapM (p := p) _ (fun _ => 1) (fun T => hh.prf _ _) _)
    fun _ _ => isQueryBoundP_pure p _ 0).mono (le_of_eq ?_)
  simp

theorem evalJob_cost (circuits : Circuits)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (job : Job) :
    IsQueryBoundP (evalJob hash circuits publicParam seeds job) p
      (job.points.length * C.terms.length) := by
  unfold evalJob
  refine (isQueryBoundP_bind (isQueryBoundP_mapM (p := p) _ (fun _ => C.terms.length)
    (fun x => F_cost hh seeds x) _) fun _ _ => isQueryBoundP_pure p _ 0).mono (le_of_eq ?_)
  simp

theorem inputShares_cost (ctx : Context C) (job : Job) :
    PartyCost (E := E) p (inputShares hash ctx job)
      ((job.points.length * C.terms.length : ℕ) : ℕ∞) := by
  unfold inputShares
  refine (PartyCost.bind (m := 0) (PartyCost.localStep ((isQueryBoundP_mapM (p := p) _
    (fun _ => job.points.length) (fun T => ?_) _).mono (le_of_eq ?_))) fun _ =>
      PartyCost.pure _ _).mono (le_of_eq (add_zero _))
  · split_ifs
    · exact (isQueryBoundP_flatMapM _ 1 (fun x => (isQueryBoundP_map_iff _ _ _).2
        (hh.prf _ _)) _).mono (le_of_eq (mul_one _))
    · exact isQueryBoundP_pure _ _ _
  · simp [mul_comm]

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition)

/-- A run of a batch with the shifted building blocks forwards the calls of its outputs in the
clear. -/
theorem runJobs_cost (publicParam : PublicParam) (seeds : C.Term → Seed)
    (openings : List (List (List Bit))) (ctx : Context C) (k : ℕ) (batch : List Job)
    (jobs : List Circuit) (inputs : List (C.Term → List Bit)) :
    StateCost p (runJobs K (shiftedBuildingBlocks hash K circuits settings D publicParam seeds
      openings ctx k batch) jobs inputs : RunM hs C E RealSpec _)
      (((batch.map fun job => job.points.length * C.terms.length).sum : ℕ) : ℕ∞) := by
  unfold runJobs shiftedBuildingBlocks
  refine StateCost.bind_zero (StateCost.foldlM_zero _ (fun v layer => ?_) _ _) fun v => ?_
  · rcases v with ⟨wires, tuples⟩
    exact StateCost.bind_zero (mult_cost hh K ctx settings.mode _ _ _) fun _ => StateCost.pure _ _
  rcases v with ⟨wires, tuples⟩
  dsimp only
  refine StateCost.bind_zero (rerand_cost hh K ctx _ _ _) fun v' => ?_
  refine StateCost.bind_zero (check_cost hh K ctx _) fun _ => ?_
  refine StateCost.bind_zero' ?_ fun _ => StateCost.pure _ _
  refine StateCost.bind_zero' (StateCost.lift (PartyCost.localStep
    (isQueryBoundP_mapM (p := p) _ _ (fun job => evalJob_cost hh circuits _ _ job) _))) fun _ => ?_
  exact StateCost.lift (openRep_cost hh K ctx _ _)

omit hh [Field E] [Algebra Bit E] in
/-- The forwarded calls of the jobs of a ceremony, two for each term and each point. -/
theorem jobs_sum (jobs : List Job) :
    (jobs.map fun job => job.points.length * C.terms.length +
      job.points.length * C.terms.length).sum =
      2 * termCount C * (jobs.map (·.points.length)).sum := by
  rw [← terms_length_eq]
  induction jobs with
  | nil => simp
  | cons job jobs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    ring

omit hh [Field E] [Algebra Bit E] in
theorem sum_chunks {α : Type} (f : α → ℕ) (hsize : 0 < settings.batchSize) (items : List α) :
    ((chunks settings.batchSize items).map fun batch => (batch.map f).sum).sum =
      (items.map f).sum := by
  have h : ∀ L : List (List α), (L.map fun batch => (batch.map f).sum).sum =
      (L.flatten.map f).sum := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih => simp [ih]
  rw [h, chunks_flatten _ hsize]

/-- A ceremony with the shifted building blocks forwards two calls for each term and each point. -/
theorem ceremonyRun_cost (hsize : 0 < settings.batchSize) (publicParam : PublicParam)
    (seeds : C.Term → Seed) (openings : List (List (List Bit))) (i : C.Party) (keys : Tsig.Keys C)
    (jobs : List Job) :
    StateCost p (ceremonyRun hash K circuits settings
      (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) i keys jobs)
      ((2 * termCount C * (jobs.map (·.points.length)).sum : ℕ) : ℕ∞) := by
  rw [← jobs_sum, ← sum_chunks settings _ hsize]
  unfold ceremonyRun batched
  refine StateCost.bind_zero (StateCost.lift (prssSetup_cost hh i)) fun prss => ?_
  refine StateCost.bind_zero' ?_ fun _ => StateCost.pure _ _
  refine (StateCost.mapM (p := p) _ (fun batch => (((batch.map fun job =>
      job.points.length * C.terms.length + job.points.length * C.terms.length).sum : ℕ) : ℕ∞))
    (fun batch => ?_) _).mono (le_of_eq ?_)
  rotate_left
  · rw [Nat.cast_list_sum, List.map_map]
    rfl
  refine StateCost.bind_zero StateCost.get fun lk => ?_
  rcases lk with ⟨label, k⟩
  dsimp only
  rw [List.sum_map_add, Nat.cast_add]
  refine StateCost.bind (StateCost.lift ((PartyCost.mapM _ _ (fun job => inputShares_cost hh _
    job) _).mono (le_of_eq (by rw [Nat.cast_list_sum, List.map_map]; rfl)))) fun inputs => ?_
  refine StateCost.bind_zero' (StateCost.lift (runJobs_cost hh K circuits settings D _ _ _ _ _ _ _
    _ _)) fun r => ?_
  rcases r with ⟨outputs, state⟩
  exact StateCost.bind_zero (StateCost.set _) fun _ => StateCost.pure _ _

end Ceremony

/-! ## The forwarded calls of a run of a tree -/

section Tree

variable {E : Type} {p : (unifSpec + hs).Domain → Prop} [DecidablePred p]
  {hash : Hash C (OracleComp (unifSpec + hs))} (hh : HashCost p hash)

/-- A local step of a ceremony. -/
abbrev ceremonyLift {β : Type} (x : OracleComp (unifSpec + hs) β) :
    StateT (ℕ × ℕ) (PartyM hs C E RealSpec) β :=
  StateT.lift (Dkg.localStep x)

theorem ceremonyLift_pure {β : Type} (b : β) :
    ceremonyLift (C := C) (E := E) (pure b : OracleComp (unifSpec + hs) β) = pure b :=
  StateT.ext fun s => by simp [ceremonyLift, Dkg.localStep]

theorem ceremonyLift_bind {β γ : Type} (x : OracleComp (unifSpec + hs) β)
    (f : β → OracleComp (unifSpec + hs) γ) :
    ceremonyLift (C := C) (E := E) (x >>= f) = ceremonyLift x >>= fun b => ceremonyLift (f b) :=
  StateT.ext fun s => by simp [ceremonyLift, Dkg.localStep]

theorem ceremonyHash_eq :
    ceremonyHash (E := E) (G := RealSpec) hash =
      Reduction.MapMonad.mapHash (fun x => ceremonyLift (C := C) (E := E) x) hash.toHash := rfl

theorem StateCost.ceremonyLift {β : Type} {x : OracleComp (unifSpec + hs) β} {n : ℕ}
    (h : IsQueryBoundP x p n) : StateCost p (ceremonyLift (C := C) (E := E) x) n :=
  StateCost.lift (PartyCost.localStep h)

theorem otsLeafHash_cost (H : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
    (hH : ∀ x, IsQueryBoundP (H x) p 1) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (ends : Vector Digest V) : IsQueryBoundP (otsLeafHash H publicParam layer e ends) p 1 :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 (isChargeBound_otsLeafHash (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x)) _ _ _ _)

theorem nodeHash_cost (H : Array UInt64 → OracleComp (unifSpec + hs) Lanes4)
    (hH : ∀ x, IsQueryBoundP (H x) p 1) (publicParam : PublicParam) (layer : Layer) (q a b) :
    IsQueryBoundP (nodeHash H publicParam layer q a b) p 1 :=
  (isQueryBoundP_iff_isChargeBound p _ _).2 (isChargeBound_nodeHash (w := fun _ => 1)
    (fun x => (isQueryBoundP_iff_isChargeBound p _ _).1 (hH x)) _ _ _ _ _)

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (hsize : 0 < settings.batchSize) (publicParam : PublicParam)
  (seeds : C.Term → Seed) (openings : List (List (List Bit)))

attribute [local irreducible] LAYER_HEIGHT in
include hh hsize in
/-- An emulated operator in a run of the top tree forwards at most `operatorCalls C .top` calls. -/
theorem topOutput_cost (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop) :
    StateCost p (ceremonyOutput (ceremonyHash hash) keys.publicParam
      (ceremonyRun hash K circuits settings
        (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) i keys)
      held .top) (operatorCalls C .top) := by
  unfold ceremonyOutput
  refine (StateCost.bind (m := ((2 * 2 ^ LAYER_HEIGHT - 1 : ℕ) : ℕ∞))
    (ceremonyRun_cost hh K circuits settings D hsize publicParam seeds openings i keys topJobs)
      fun out => ?_).mono ?_
  · rcases out with _ | outputs
    · exact StateCost.pure _ _
    · refine StateCost.map _ ?_
      rw [ceremonyHash_eq, ← topOutputOf_map_monad (fun x => ceremonyLift (C := C) (E := E) x)
        ceremonyLift_pure ceremonyLift_bind]
      exact StateCost.ceremonyLift (isQueryBoundP_topOutputOf hash.toHash hh.lanes _ _)
  · have h1 : 1 ≤ 2 ^ LAYER_HEIGHT := Nat.one_le_two_pow
    have key : 2 * termCount C * (topJobs.map (·.points.length)).sum + (2 * 2 ^ LAYER_HEIGHT - 1) ≤
        2 * termCount C * (topJobs.map (·.points.length)).sum + 2 ^ (LAYER_HEIGHT + 1) - 1 := by
      rw [pow_succ]
      omega
    simp only [operatorCalls, treePoints]
    exact_mod_cast key

theorem signJobs_points (b : Fin (2 ^ LAYER_HEIGHT)) (x : Vector (Fin CHAIN_LENGTH) V) :
    ((signJobs b x).map (·.points.length)).sum = V := by
  simp [signJobs, Function.comp_def]

attribute [local irreducible] LAYER_HEIGHT in
include hh hsize in
/-- An emulated operator in a run of bottom tree `b` forwards at most
`operatorCalls C (.bottom b)` calls. -/
theorem bottomOutput_cost (i : C.Party) (keys : Tsig.Keys C) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) (randomizer : Randomizer) :
    StateCost p (bottomOutputWith (ceremonyHash hash) keys.publicParam
      (ceremonyRun hash K circuits settings
        (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) i keys)
      held b randomizer) (operatorCalls C (.bottom b)) := by
  unfold bottomOutputWith
  have hrun := ceremonyRun_cost hh K circuits settings D hsize publicParam seeds openings i keys
  refine (StateCost.bind (m := ((2 ^ LAYER_HEIGHT * (1 + 1) - 1 : ℕ) : ℕ∞) + ((1 : ℕ) +
    (((2 * termCount C * V : ℕ) : ℕ∞) + (((2 ^ (0 + LAYER_HEIGHT) * (0 + 1) - 2 ^ 0 * (0 + 1) : ℕ)
      : ℕ∞) + ((86 : ℕ) : ℕ∞)))))
    (hrun (bottomJobs b)) fun out => ?_).mono ?_
  · rcases out with _ | outputs
    · exact StateCost.pure _ _
    dsimp only
    refine StateCost.bind ?_ fun root => ?_
    · rw [ceremonyHash_eq, ← Reduction.MapMonad.treeRoot_map_monad
        (fun x => ceremonyLift (C := C) (E := E) x) ceremonyLift_pure ceremonyLift_bind]
      exact StateCost.ceremonyLift (Merkle.isQueryBoundP_node
        (fun _ => otsLeafHash_cost _ hh.lanes _ _ _ _)
        (fun _ _ _ => nodeHash_cost _ hh.lanes _ _ _ _ _)
          ⟨LAYER_HEIGHT, b.val⟩)
    refine StateCost.bind ?_ fun digest => ?_
    · unfold messageDigest
      rw [show (ceremonyHash (E := E) (G := RealSpec) hash).lanes =
          fun x => ceremonyLift (C := C) (E := E) (hash.lanes x) from rfl,
        ← th_map_monad (fun x => ceremonyLift (C := C) (E := E) x) ceremonyLift_pure
          ceremonyLift_bind]
      exact StateCost.ceremonyLift (isQueryBoundP_th hh.lanes _ _ _)
    rcases codeword? digest with _ | x
    · exact StateCost.pure _ _
    dsimp only
    refine StateCost.bind ((hrun (signJobs b x)).mono (le_of_eq (by rw [signJobs_points])))
      fun values => ?_
    rcases values with _ | values
    · exact StateCost.pure _ _
    dsimp only
    refine StateCost.bind ?_ fun path => ?_
    · rw [ceremonyHash_eq, ← heldPath_map_monad (fun x => ceremonyLift (C := C) (E := E) x)
        ceremonyLift_pure ceremonyLift_bind]
      unfold heldPath Merkle.path
      exact StateCost.ceremonyLift (Merkle.isQueryBoundP_siblings
        (fun _ => isQueryBoundP_pure p _ 0) (fun _ _ _ => nodeHash_cost _ hh.lanes _ _ _ _ _)
          ⟨0, b.val⟩ LAYER_HEIGHT)
    refine StateCost.bind_zero' ?_ fun topRoot => ?_
    · rw [show (ceremonyHash (E := E) (G := RealSpec) hash).lanes =
          fun x => ceremonyLift (C := C) (E := E) (hash.lanes x) from rfl,
        ← layerRoot_map_monad (fun x => ceremonyLift (C := C) (E := E) x) ceremonyLift_pure
          ceremonyLift_bind]
      exact StateCost.ceremonyLift (isQueryBoundP_layerRoot hh.lanes _ _ _ _ _)
    split_ifs <;> exact StateCost.pure _ _
  · have h1 : 1 ≤ 2 ^ LAYER_HEIGHT := Nat.one_le_two_pow
    have key : 2 * termCount C * ((bottomJobs b).map (·.points.length)).sum +
        ((2 ^ LAYER_HEIGHT * (1 + 1) - 1) + (1 + (2 * termCount C * V +
          ((2 ^ (0 + LAYER_HEIGHT) * (0 + 1) - 2 ^ 0 * (0 + 1)) + 86)))) ≤
        2 * termCount C * (((bottomJobs b).map (·.points.length)).sum + V) +
          2 ^ (LAYER_HEIGHT + 2) + 3 * V := by
      simp only [zero_add, mul_one, pow_zero, pow_succ, mul_add]
      generalize ((bottomJobs b).map (·.points.length)).sum = S
      generalize 2 ^ LAYER_HEIGHT = P at h1 ⊢
      have hV : V = 58 := rfl
      omega
    simp only [operatorCalls, treePoints]
    exact_mod_cast key

include hh hsize in
/-- The program of an emulated operator in a run of `tree` forwards at most `operatorCalls C tree`
calls. -/
theorem emulatedProgram_cost (randomizer : Randomizer) (i : C.Party) (operator : OperatorState C)
    (tree : Tree) :
    PartyCost p (emulatedProgram hash K circuits settings
      (shiftedBuildingBlocks hash K circuits settings D publicParam seeds openings) randomizer i
        operator tree) (operatorCalls C tree) := by
  cases tree with
  | top =>
    simp only [emulatedProgram]
    split
    · unfold newTreeWith
      exact (PartyCost.bind (m := 0) (PartyCost.map _ (topOutput_cost hh K circuits settings D
        hsize publicParam seeds openings i _ _ (0, 0))) fun out => by
          rcases out with _ | out
          · exact PartyCost.failure _
          · exact PartyCost.pure _ _).mono (le_of_eq (add_zero _))
    · exact PartyCost.failure _
  | bottom b =>
    simp only [emulatedProgram]
    split
    · unfold newBottomWith
      exact (PartyCost.bind (m := 0) (PartyCost.map _ (bottomOutput_cost hh K circuits settings D
        hsize publicParam seeds openings i _ _ b randomizer (0, 0))) fun out => by
          rcases out with _ | out
          · exact PartyCost.failure _
          · exact PartyCost.pure _ _).mono (le_of_eq (add_zero _))
    · exact PartyCost.failure _

omit [Field E] [Algebra Bit E] in
include hh in
theorem treeVote_cost (tree : Tree) (output : TreeOutput)
    (vote : OracleComp (unifSpec + hs) Seed) (h : treeVote hash tree output = some vote) :
    cost (fun t => (indicator p t : ℕ∞)) vote ≤ 0 := by
  refine le_of_le_of_eq ((isQueryBoundP_iff_cost_le vote p 0).1 ?_) Nat.cast_zero
  cases tree <;> cases output <;> simp only [treeVote, reduceCtorEq, Option.some.injEq] at h
  · subst h
    exact hh.voteTop _ _
  · subst h
    exact hh.voteBottom _ _

include hh hsize in
/-- The emulated operators of a hash with `HashCost` have `ProgramCost`. -/
theorem programCost : ProgramCost (E := E) K circuits settings D hash (indicator p) :=
  ⟨fun i parts => seedGenWith_cost hh i parts,
    fun publicParam seeds openings randomizer i operator tree => emulatedProgram_cost hh K circuits
      settings D hsize publicParam seeds openings randomizer i operator tree,
    fun tree output vote h => treeVote_cost hh tree output vote h,
    fun publicParam => le_of_le_of_eq
      ((isQueryBoundP_iff_cost_le _ p 0).1 (hh.voteSeed publicParam))
      Nat.cast_zero⟩

end Tree

end ThresholdLeanXmssSecurity.DkgSecurityProof
