module

public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# Proofs: the request budget of the forger

The forger makes one corruption for each operator of the coalition and at most one operator
request for each operator request of the forger of the adversary, in each world.
Two exercises check the charges of a round-2 request and of a stream evaluation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Cryptography.Hash.Keccak (Lanes2 digestEquiv)
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## A count through a handler with two states -/

/-- A handler with two states uses at most one counted query for each query of the first class, at
most `c` for each query of the second class, and none for each other query.
Then a program with at most `n₁` and `n₂` queries of the two classes uses at most `n₁ + n₂ * c`
counted queries. -/
theorem isQueryBoundP_run_run_simulateQ {κ₀ κ₁ : Type} {sp₀ : OracleSpec κ₀} {sp₁ : OracleSpec κ₁}
    {σ τ α : Type}
    {p₁ p₂ : κ₀ → Prop} [DecidablePred p₁] [DecidablePred p₂] {q : κ₁ → Prop} [DecidablePred q]
    {impl : QueryImpl sp₀ (StateT σ (StateT τ (OracleComp sp₁)))} {oa : OracleComp sp₀ α}
        {n₁ n₂ c : ℕ}
    (h₁ : IsQueryBoundP oa p₁ n₁) (h₂ : IsQueryBoundP oa p₂ n₂) (hdisjoint : ∀ t, p₁ t → ¬ p₂ t)
    (step₁ : ∀ t, p₁ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q 1)
    (step₂ : ∀ t, p₂ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q c)
    (step₀ : ∀ t, ¬ p₁ t → ¬ p₂ t → ∀ s u, IsQueryBoundP (((impl t).run s).run u) q 0) (s : σ)
        (u : τ) :
    IsQueryBoundP (((simulateQ impl oa).run s).run u) q (n₁ + n₂ * c) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s u with
  | pure value => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    rw [simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    by_cases hp₁ : p₁ t
    · have hp₂ := hdisjoint t hp₁
      have hn : 0 < n₁ := h₁.1.resolve_left (not_not.mpr hp₁)
      have hbound := isQueryBoundP_bind (step₁ t hp₁ s u) (fun output _ =>
        ih output.1.1 (n₁ := n₁ - 1) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1.1)
          (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)
      have : 1 + (n₁ - 1 + n₂ * c) = n₁ + n₂ * c := by omega
      simpa only [this] using hbound
    · by_cases hp₂ : p₂ t
      · have hn : 0 < n₂ := h₂.1.resolve_left (not_not.mpr hp₂)
        have hbound := isQueryBoundP_bind (step₂ t hp₂ s u) (fun output _ =>
          ih output.1.1 (n₁ := n₁) (n₂ := n₂ - 1) (by simpa [hp₁] using h₁.2 output.1.1)
            (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)
        have : c + (n₁ + (n₂ - 1) * c) = n₁ + n₂ * c := by
          obtain ⟨k, rfl⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
          omega
        simpa only [this] using hbound
      · simpa using isQueryBoundP_bind (step₀ t hp₁ hp₂ s u) (fun output _ =>
          ih output.1.1 (n₁ := n₁) (n₂ := n₂) (by simpa [hp₁] using h₁.2 output.1.1)
            (by simpa [hp₂] using h₂.2 output.1.1) output.1.2 output.2)

/-- No program has a query of the empty class. -/
theorem isQueryBoundP_false {κ : Type} {sp : OracleSpec κ} {α : Type} (oa : OracleComp sp α) :
    IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih => exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl id, fun u =>
      by simp⟩

/-! ## The emulated setup makes no operator request -/

/-- A computation of the emulated setup makes no query to the operators. -/
theorem toForger_request {α : Type} (x : OracleComp SetupSpec α) :
    IsQueryBoundP (simulateQ (toForger (C := C)) x) (Tsig.IsAdversaryRequest HashSpec C) 0 :=
  IsQueryBoundP.simulateQ_of_step (isQueryBoundP_false x) (fun _ h => h.elim)
    fun t _ => (isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inl t) 0).2 fun h => h.elim

/-- A computation of the emulated setup makes its hash calls as the forger. -/
theorem toForger_hash {α : Type} (x : OracleComp SetupSpec α) (n : ℕ)
    (h : IsQueryBoundP x (fun t => t.isRight) n) :
    IsQueryBoundP (simulateQ (toForger (C := C)) x) (Tsig.IsAdversaryHash HashSpec C) n :=
  IsQueryBoundP.simulateQ_of_step h
    (fun t _ => (isQueryBoundP_query_iff (spec := ForgerSpec C) _
        (.inl t) 1).2 fun _ => Nat.one_pos)
    fun t ht => (isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inl t) 0).2 fun h => by
      rcases t with n | x
      · exact h.elim
      · exact absurd rfl ht

/-! ## The counts of the steps of the forger -/

/-- A step of the forger makes at most `n` queries of a class from each state. -/
def Bounded {σ α : Type} (q : (ForgerSpec C).Domain → Prop) [DecidablePred q] (n : ℕ)
    (x : RealM C σ (TableM C) α) : Prop :=
  ∀ s u, IsQueryBoundP ((x.run s).run u) q n

section Bounded

variable {σ α β : Type} {q : (ForgerSpec C).Domain → Prop} [DecidablePred q]

/-- A pure step makes no query. -/
theorem Bounded.pure (a : α) : Bounded q 0 (pure a : RealM C σ (TableM C) α) := fun _ _ => trivial

/-- A step with at most `n` queries has at most `n'` queries for `n ≤ n'`. -/
theorem Bounded.mono {n n' : ℕ} {x : RealM C σ (TableM C) α} (h : Bounded q n x)
    (hn : n ≤ n') : Bounded q n' x :=
  fun s u => (h s u).mono hn

/-- The queries of two steps in sequence add up. -/
theorem Bounded.bind {n n' : ℕ} {x : RealM C σ (TableM C) α} {f : α → RealM C σ (TableM C) β}
    (hx : Bounded q n x) (hf : ∀ a, Bounded q n' (f a)) : Bounded q (n + n')
        (x >>= f) := fun s u => by
  simp only [StateT.run_bind]
  exact isQueryBoundP_bind (hx s u) fun y _ => hf y.1.1 y.1.2 y.2

/-- Reading the state makes no query. -/
theorem Bounded.get : Bounded q 0 (get : RealM C σ (TableM C) (RealState C σ)) := fun _ _ => trivial

/-- A change of the state makes no query. -/
theorem Bounded.modify (f : RealState C σ → RealState C σ) :
    Bounded q 0 (modify f : RealM C σ (TableM C) PUnit) := fun _ _ => trivial

/-- A step of the emulated setup in the monad of the forger, from the count of its run. -/
theorem Bounded.liftSetup {n : ℕ} (x : SetupM C α)
    (h : ∀ u, IsQueryBoundP (simulateQ (toForger (C := C)) (x.run u)) q n) :
    Bounded q n (StateT.lift (liftSetup x) : RealM C σ (TableM C) α) := fun s u => by
  simp only [StateT.run_lift, StateT.run_bind, Dkg.liftSetup, StateT.run_mk, StateT.run_pure]
  simpa using h u

/-- A query to the operators is one query of a class with it, and none of a class without it. -/
theorem Bounded.operatorCall (request : Tsig.Request C) :
    Bounded q (if q (.inr request) then 1 else 0)
      (StateT.lift (operatorCall request) : RealM C σ (TableM C)
          (Tsig.OperatorSpec C request)) := fun s u => by
  simp only [StateT.run_lift, StateT.run_bind, Dkg.operatorCall, StateT.run_pure]
  have h : IsQueryBoundP (liftM ((ForgerSpec C).query (.inr request)) : OracleComp
      (ForgerSpec C) _) q
      (if q (.inr request) then 1 else 0) :=
    (isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inr request) _).2 fun hq => by simp [hq]
  simpa using h

end Bounded

/-- An emulated signing request is at most one query to the operators. -/
theorem emulatedSignRequest_request {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Bounded (Tsig.IsAdversaryRequest HashSpec C) 1
      (emulatedSignRequest i leafIndex request : RealM C σ (TableM C) _) := by
  unfold emulatedSignRequest
  refine Bounded.bind (n := 0) (n' := 1) (Bounded.modify _) fun _ =>
    Bounded.bind (n := 0) (n' := 1) Bounded.get fun s => ?_
  split
  · exact (Bounded.operatorCall request).mono (by split <;> omega)
  · exact (Bounded.pure _).mono (by omega)

/-- An emulated signing request is no hash call of the forger. -/
theorem emulatedSignRequest_hash {σ : Type} (i : C.Party) (leafIndex : LeafIndex)
    (request : Tsig.Request C) :
    Bounded (Tsig.IsAdversaryHash HashSpec C) 0
      (emulatedSignRequest i leafIndex request : RealM C σ (TableM C) _) := by
  unfold emulatedSignRequest
  refine Bounded.bind (n := 0) (n' := 0) (Bounded.modify _) fun _ =>
    Bounded.bind (n := 0) (n' := 0) Bounded.get fun s => ?_
  split
  · exact (Bounded.operatorCall request).mono (by simp [Tsig.IsAdversaryHash])
  · exact Bounded.pure _

variable (w : ForgerWorld hs C) (D : C.Coalition) [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- An emulated request of a tree is one query to the operators.
The emulated run makes none. -/
theorem emulatedTreeRequest_request (A : NetAdversary (StreamWorld hs C) C E) (b : Fin
    (2 ^ LAYER_HEIGHT)) :
    Bounded (Tsig.IsAdversaryRequest HashSpec C) 1 (emulatedTreeRequest w D K circuits settings
        runLimit A b) := by
  unfold emulatedTreeRequest
  refine Bounded.bind (n := 1) (n' := 0) ((Bounded.operatorCall _).mono
      (by split <;> omega)) fun dealt => ?_
  rcases dealt with _ | ⟨tree, ρ⟩
  · exact Bounded.bind (q := Tsig.IsAdversaryRequest HashSpec C) (n := 0)
      (n' := 0) Bounded.get fun s => by
      cases heldBottom D s.operators b <;> exact Bounded.pure _
  · exact Bounded.bind (q := Tsig.IsAdversaryRequest HashSpec C) (n := 0) (n' := 0)
      (fun s u => toForger_request _)
      fun _ => Bounded.bind (n := 0) (n' := 0) Bounded.get fun s => by
        cases heldBottom D s.operators b <;> exact Bounded.pure _

/-- The request count of the handler.
The forger makes at most one query to the operators for each query of the forger of the
adversary, in each world. -/
theorem forgeOracles_request (A : NetAdversary (StreamWorld hs C) C E) {α : Type}
    (oa : OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.State)) α) (r : ℕ)
    (hr : IsQueryBoundP oa (IsForgeRequest hs C A.State) r) (s : RealState C A.State)
        (u : TableState C) :
    IsQueryBoundP (((simulateQ (forgeOracles w D K circuits settings runLimit A) oa).run s).run u)
      (Tsig.IsAdversaryRequest HashSpec C) r := by
  have h := isQueryBoundP_run_run_simulateQ (impl := forgeOracles w D K circuits settings runLimit
      A) (c := 0)
    (p₁ := IsForgeRequest hs C A.State) (p₂ := fun _ => False)
        (q := Tsig.IsAdversaryRequest HashSpec C) hr
    (isQueryBoundP_false oa) (fun _ _ h => h) ?_ (fun _ h => h.elim) ?_ s u
  · simpa using h
  · rintro ((n | input) | (request | read | write)) ht
    · exact ht.elim
    · exact ht.elim
    · cases request with
      | corrupt i => exact (Bounded.pure _).mono (by omega)
      | tree b => exact emulatedTreeRequest_request w D K circuits settings runLimit A b
      | round1 i J leafIndex message => exact emulatedSignRequest_request i leafIndex _
      | round2 i J leafIndex message parts => exact emulatedSignRequest_request i leafIndex _
    · exact ht.elim
    · exact ht.elim
  · rintro ((n | input) | (request | read | write)) ht _
    · exact Bounded.liftSetup _ fun u => toForger_request _
    · exact Bounded.liftSetup _ fun u => toForger_request _
    · exact absurd trivial ht
    · exact fun _ _ => trivial
    · exact fun _ _ => trivial

/-! ## The request bound of the forger -/

/-- A list of steps of the forger makes at most the sum of the counts of its steps. -/
theorem isQueryBoundP_run_mapM {α β : Type} {q : (ForgerSpec C).Domain → Prop} [DecidablePred q]
    (f : α → TableM C β) (weight : α → ℕ) (hf : ∀ a u, IsQueryBoundP ((f a).run u) q (weight a))
        (l : List α)
    (u : TableState C) : IsQueryBoundP ((l.mapM f).run u) q (l.map weight).sum := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
      simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, List.map_cons, List.sum_cons]
      exact isQueryBoundP_bind (hf a u) fun y _ =>
        (isQueryBoundP_bind (ih y.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

open Classical in
/-- The corruption requests are one for each operator of the coalition. -/
theorem corruptPhase_request (u : TableState C) :
    IsQueryBoundP ((corruptPhase D).run u) (Tsig.IsAdversaryRequest HashSpec C) D.1.card := by
  simp only [corruptPhase, StateT.run_bind, StateT.run_pure]
  have hsum : (C.parties.map fun i => if i ∈ D.1 then 1 else 0).sum = D.1.card := by
    rw [Committee.parties, ← Fin.sum_univ_def]
    simp
  rw [← hsum]
  refine (isQueryBoundP_bind (isQueryBoundP_run_mapM _ (fun i => if i ∈ D.1 then 1 else 0)
      (fun i u => ?_) _ u)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceIte, operatorCall]
    exact (isQueryBoundP_bind (m := 0)
      ((isQueryBoundP_query_iff (spec := ForgerSpec C) _ (.inr
          (.corrupt i)) 1).2 fun _ => Nat.one_pos)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · simp only [hi, ↓reduceIte]
    exact isQueryBoundP_pure _ _ _

/-- The request bound of the forger in each world.
When the forger of `A` makes at most `r` queries to the operators, the forger makes at most `r +
|D|`. -/
theorem reductionIn_request (A : Adversary hs C E) (r : ℕ) (hr : RequestBounded A r)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
        (Tsig.IsAdversaryRequest HashSpec C)
      (r + D.1.card) := by
  simp only [reductionIn, StateT.run'_eq, StateT.run_bind, isQueryBoundP_map_iff]
  refine (isQueryBoundP_bind (corruptPhase_request D _) fun y _ => ?_).mono (n := D.1.card + r)
      (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := r) (toForger_request _) fun z _ => ?_).mono (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_map, isQueryBoundP_map_iff]
    exact forgeOracles_request w D K circuits settings runLimit A.liftStreams.net _ r (hr out) _ _

/-- The request clause of `SecurityPreservation` in each world: at most `r + (t - 1)`. -/
theorem reductionIn_request_le (A : Adversary hs C E) (r : ℕ) (hr : RequestBounded A r)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
        (Tsig.IsAdversaryRequest HashSpec C)
      (r + (C.t - 1)) :=
  (reductionIn_request w D K circuits settings runLimit A r hr out).mono (by have := D.2; omega)

/-- The request clause for the named forger `dkgReduction`. -/
theorem dkgReduction_request_le (aes : Aes) (A : Adversary HashSpec C E) (r : ℕ)
    (hr : RequestBounded A r)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((dkgReduction D K circuits settings runLimit aes A).main out)
        (Tsig.IsAdversaryRequest HashSpec C)
      (r + (C.t - 1)) :=
  reductionIn_request_le (byteWorld aes) D K circuits settings runLimit A r hr out

/-- The request clause for the forger of the typed step. -/
theorem typedReduction_request_le (aes : Aes) (A : Adversary (DkgSpec C) C E) (r : ℕ)
    (hr : RequestBounded A r)
    (out : Tsig.PublicOutput) :
    IsQueryBoundP ((typedReduction D K circuits settings runLimit aes A).main out)
        (Tsig.IsAdversaryRequest HashSpec C)
      (r + (C.t - 1)) :=
  reductionIn_request_le (typedWorld aes) D K circuits settings runLimit A r hr out

/-! ## The two disputed charges -/

/-- A forger that makes one request `count` times and no hash call. -/
def repeatRequest {σ : Type} (request : Tsig.Request C) :
    ℕ → OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)) Unit
  | 0 => Pure.pure ()
  | count + 1 =>
      liftM (((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)).query (.inr
          (.inl request))) >>=
      fun _ => repeatRequest request count

/-- `count` repeated signing requests make at most `count` requests of the forger. -/
theorem repeatRequest_request {σ : Type} (request : Tsig.Request C) (count : ℕ) :
    IsQueryBoundP (repeatRequest (hs := hs) (σ := σ) request count)
        (IsForgeRequest hs C σ) count := by
  induction count with
  | zero => trivial
  | succ count ih =>
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (Nat.succ_pos _), fun _ => ih⟩

/-- Repeated round-2 requests with no own hash call.
The translated forger makes no hash call and at most `count` queries to the operators, from each
state, for each count. -/
theorem repeatRound2_translated (A : NetAdversary (StreamWorld hs C) C E) (i : C.Party)
    (J : C.Quorum)
    (leafIndex : LeafIndex) (message : Message) (parts : C.Party → Digest) (count : ℕ)
    (s : RealState C A.State) (u : TableState C) :
    IsQueryBoundP (((simulateQ (forgeOracles w D K circuits settings runLimit A)
        (repeatRequest (.round2 i J leafIndex message parts) count)).run s).run u)
      (Tsig.IsAdversaryHash HashSpec C) 0 ∧
    IsQueryBoundP (((simulateQ (forgeOracles w D K circuits settings runLimit A)
        (repeatRequest (.round2 i J leafIndex message parts) count)).run s).run u)
      (Tsig.IsAdversaryRequest HashSpec C) count := by
  refine ⟨?_, forgeOracles_request w D K circuits settings runLimit A _ count
      (repeatRequest_request _ count) s u⟩
  induction count generalizing s u with
  | zero => trivial
  | succ count ih =>
      simp only [repeatRequest, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query,
        id_map, StateT.run_bind]
      exact isQueryBoundP_bind_zero _ _ (emulatedSignRequest_hash i leafIndex _ s u) fun y => ih
          y.1.2 y.2

/-- A forger that makes one byte query for the key of a stream and then evaluates AES-128 under that
key at `count` positions with no oracle call, as `(romHash C aes).stream` does. -/
def keyThenAes {σ : Type} (aes : Aes) (key : Seed) (ρ idx count : ℕ)
    (forge : List Bit → Tsig.Forgery) :
    OracleComp (SetupSpec + (Tsig.OperatorSpec C + StateSpec σ)) Tsig.Forgery :=
  liftM ((SetupSpec + (Tsig.OperatorSpec C + StateSpec σ)).query (.inl (.inr
      (streamKeyInput key).data.toList))) >>=
    fun y => Pure.pure (forge ((List.range count).map fun position =>
      aes.eval (keyOfDigest (Lanes2.read ⟨(digestEquiv y).toArray⟩ 0)) (ρ, idx, position)))

/-- The input of a stream key is the bytes of a setup input. -/
theorem exists_setupBytes_streamKeyInput (key : Seed) :
    ∃ q : SetupQuery C, setupBytes q = (streamKeyInput key).data.toList := ⟨.streamKey key, rfl⟩

/-- The AES exercise.
The translated forger makes no forwarded hash call at all, for each count of local AES
evaluations: the stream key has the setup tag, so its query goes to the own table. -/
theorem keyThenAes_translated (aes : Aes) (A : NetAdversary (StreamWorld HashSpec C) C E)
    (key : Seed)
    (ρ idx count : ℕ) (forge : List Bit → Tsig.Forgery) (s : RealState C A.State)
        (u : TableState C) :
    IsQueryBoundP (((simulateQ (forgeOracles (byteWorld aes) D K circuits settings runLimit A)
        (keyThenAes aes key ρ idx count forge)).run s).run u)
            (Tsig.IsAdversaryHash HashSpec C) 0 := by
  simp only [keyThenAes, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map,
    StateT.run_bind]
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => trivial
  refine Bounded.liftSetup _ (fun u => toForger_hash _ 0 ?_) s u
  simp only [byteWorld, byteCall, exists_setupBytes_streamKeyInput, ↓reduceIte, tableCall,
      StateT.run_bind,
    StateT.run_mk]
  refine isQueryBoundP_bind_zero _ _ ?_ fun y => ?_
  · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight _) fun _ => isQueryBoundP_pure _
      _ _
  · simp only [StateT.run_modify, pure_bind, StateT.run_pure]
    exact isQueryBoundP_pure _ _ _

end ThresholdLeanXmss.Dkg
