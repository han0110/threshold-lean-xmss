module

public import ThresholdLeanXmssDkg.Proofs.Trees.Tree
public import ThresholdLeanXmssDkg.Proofs.Trees.Batch

/-!
# The honest check of a tree ceremony

The coins, the challenges, the digests and the halving, slice and final steps of an honest real
check, with the bound of its aborts.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section TauKs

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        (prims : Primitives hs C)
  (K : Constants C E)

/-- The coins `τ` start with `m` nonzero values, except with probability `|Ks| / 2^256 + m / |E|`,
when the cache holds expansions only of the keys `Ks`. -/
theorem tauQuery_zero_le_Ks (tag ρ : ℕ) (v : List E) (count m : ℕ) (hm : m ≤ count)
    (Ks : Finset Seed)
    (L : ℕ) (hρ : L ≤ ρ) (s : hs.QueryCache) (hcs : CacheOK prims Ks L s) :
    Pr{let z ←
      (simulateQ (prims.localAnswer) (liftComp (tauQuery prims K tag ρ v count)
          (LocalSpec hs C))).run s}[¬ ∀ b < m, z.1.getD b 0 ≠ 0] ≤
      Ks.card / 2 ^ 256 + m / Fintype.card E := by
  rw [simulateQ_localAnswer_liftComp, tauQuery, simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z : Seed × hs.QueryCache => ¬ z.1 ∉ Ks) _
    fun z hz hkey => ?_).trans (add_le_add ?_ le_rfl)
  rotate_left
  · simp only [not_not]
    exact probEvent_hash_fresh_mem prims _ (coinKey_fresh prims hρ hcs tag _) Ks
  · rw [not_not] at hkey
    rw [List.range_eq_range']
    refine probEvent_expand_zero prims K z.1 count 0 m z.2 hm fun i _ => ?_
    by_contra hne
    rcases support_hashQuery_entries prims _ s z hz _ hne with h | h
    · exact hkey ((hcs _ h).1 _ i rfl)
    · cases prims.setupCell_injective h

omit [Fintype E] [DecidableEq E] in
/-- After the coins `τ`, the cache holds expansions of one more key. -/
theorem tauQuery_cache_Ks (tag ρ : ℕ) (v : List E) (count : ℕ) (Ks : Finset Seed) (L : ℕ)
    (hρ : L ≤ ρ)
    (s : hs.QueryCache) (hcs : CacheOK prims Ks L s) z
    (hz : z ∈ support ((simulateQ (prims.localAnswer) (liftComp (tauQuery prims K tag ρ v count)
        (LocalSpec hs C))).run s)) :
    ∃ k, CacheOK prims (insert k Ks) (ρ + 1) z.2 := by
  rw [simulateQ_localAnswer_liftComp, tauQuery, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hz
  obtain ⟨⟨key, s₁⟩, h₁, hz⟩ := hz
  have hs₁ := support_hashQuery_entries prims _ s _ h₁
  have hs₂ := support_expand_entries prims K key _ _ _ hz
  refine ⟨key, fun q hq' => ?_⟩
  rcases hs₂ q hq' with h | ⟨i, rfl⟩
  · rcases hs₁ q h with h | rfl
    · obtain ⟨h1, h2⟩ := hcs q h
      exact ⟨fun k idx hk => Finset.mem_insert_of_mem (h1 k idx hk), fun tag' ρ' v' hk => by
        have := h2 tag' ρ' v' hk; omega⟩
    · exact ⟨fun k idx hk => (by cases prims.setupCell_injective hk),
        fun tag' ρ' v' hk => by cases prims.setupCell_injective hk; omega⟩
  · exact ⟨fun k idx hk => by
      cases prims.setupCell_injective hk; exact Finset.mem_insert_self _ _,
      fun tag' ρ' v' hk => by cases prims.setupCell_injective hk⟩

end TauKs

section CoinSteps

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [Fintype E] [DecidableEq E] in
/-- The coin part of a challenge or of the coins `τ`, up to the common query of `H`. -/
theorem coinPart_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ) (lab : ℕ)
    (g : C.Party → List E → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (v : List E) (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' →
        (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i v) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => oracleStep (prssDraw (prssCtx keys kT kP i)
          (roElementDraw K) lab 1 2) >>= fun o =>
        openSh K (prssCtx keys kT kP i) (conv K (prssCtx keys kT kP i) o.1) 2 >>= fun opened =>
          g i (vector 2 opened)) >>= hybridHonestRounds F reply
              (fuel + 1))).run' s}[event z] ≤ ε := by
  have := ThresholdLeanXmssSecurity.charTwo (E := E)
  simp only [openSh_prssCtx]
  refine draw_step prims F reply (fuel + 1) _ (fun i => FrameR.prssDraw _ _
      (FrameR.elementDraw K) _ _ _) _ event s hn ε
    fun h₀ s' _ _ hn' hle hfr => ?_
  simp only [D_prssDraw, conv_prssCtx]
  set rr := fun T => D prims h₀ (roElementDraw K (.term T) (kT T) lab 1 2)
  refine openSh_step prims K F reply fuel (fun i => conv K (localContext i) (honestR rr i))
      (fun k => ∑ T, rr T k) 2
    (fun k _ => isShamir_honestR K rr k) _ event s' ε ?_
  have hvec : ∀ i, vector 2 (openValueN K i (conv K (localContext i) (honestR rr i))
      (fun k => openOut (E := E) k (conv K (localContext k) (honestR rr k)) 2 i)) = vector 2
          (fun k => ∑ T, rr T k) :=
    fun i => vector_congr' 2 _ _ ((openShN_honest K _ _ 2 (fun k _ => isShamir_honestR K rr k) i).2)
  simp only [hvec]
  exact h _ s' hn' hle hfr

/-- An honest real challenge fails with probability at most `|Ks| / 2^256 + (2 / |E|)^tries`, and
the bound charges it with the weight `δ`. A failed challenge makes every operator abort, so an
event that is false with no output takes `δ = 0`. -/
theorem challenge_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (st : C.Party → RunState C) (lab tg : ℕ) (hL : ∀ i, (st i).label = lab) (hT : ∀ i,
        (st i).tag = tg)
    (g : C.Party → E → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ) (hLk : Lk ≤ lab)
        (hcs : CacheOK prims Ks Lk s)
    (ε : ℝ≥0∞)
    (h : ∀ (r : E) (Ks' : Finset Seed) (s' : hs.QueryCache), Ks'.card ≤ Ks.card + 1 →
      CacheOK prims Ks' (lab + 1) s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i r (nextLabel (st i))) >>= hybridHonestRounds F reply fuel)).run'
            s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => (challenge prims.hash K (realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i))).run
              (st i) >>= fun p =>
        g i p.1 p.2) >>= hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + (2 / Fintype.card E) ^ challengeTries) + ε := by
  simp only [realChallenge_run, hL, hT, bind_assoc]
  refine coinPart_step prims K keys kT kP F reply fuel lab (fun i v => oracleStep
      (challengeQuery prims K tg lab v) >>=
    fun x => (match x
        with | some r => pure (r, nextLabel (st i)) | none => failure) >>= fun p => g i p.1 p.2)
    event s hn _ fun v s' hn' hle hfr => ?_
  have hcs' := cacheOK_of_frame hcs hfr
  by_cases hnone : event fun _ => none
  · refine (probEvent_honest_common prims F reply fuel (challengeQuery prims K tg lab v) _ event
      (fun z => z.1 = none) s' ε fun z hz hbad => ?_).trans
        (add_le_add ((challengeQuery_none_le prims K tg lab v Ks Lk hLk s' hcs').trans
          (le_mul_of_one_le_left' (hδ hnone))) le_rfl)
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hbad
    obtain ⟨k, hk⟩ := challengeQuery_cache prims K tg lab v Ks Lk hLk s' hcs' z hz
    obtain ⟨hle', hn'', -⟩ := localRun_D_one prims _ s' hn' z hz
    simp only [hr, pure_bind]
    exact h r (insert k Ks) z.2 (Finset.card_insert_le _ _) hk hn'' (hle.trans hle')
  · refine (probEvent_honest_common prims F reply fuel (challengeQuery prims K tg lab v) _ event
      (fun _ => False) s' ε fun z hz _ => ?_).trans (by simp)
    rcases hr : z.1 with _ | r
    · simp only [failure_bind]
      exact probEvent_failure_zero prims F reply fuel event hnone z.2 ε
    obtain ⟨k, hk⟩ := challengeQuery_cache prims K tg lab v Ks Lk hLk s' hcs' z hz
    obtain ⟨hle', hn'', -⟩ := localRun_D_one prims _ s' hn' z hz
    simp only [pure_bind]
    exact h r (insert k Ks) z.2 (Finset.card_insert_le _ _) hk hn'' (hle.trans hle')

/-- The honest real coins `τ`.
The first `sliceBits` are nonzero, except with probability at most `|Ks| / 2^256 + sliceBits /
|E|`, and the bound charges it with the weight `δ`.
With `δ < 1` the bound charges nothing and the continuation takes every `τ`. -/
theorem tau_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (d : ℕ)
    (hd : sliceBits ≤ d)
    (st : C.Party → RunState C) (lab tg : ℕ) (hL : ∀ i, (st i).label = lab) (hT : ∀ i,
        (st i).tag = tg)
    (g : C.Party → List E → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (_hδ : event (fun _ => none) → 1 ≤ δ)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ) (hLk : Lk ≤ lab)
        (hcs : CacheOK prims Ks Lk s)
    (ε : ℝ≥0∞)
    (h : ∀ (τ : List E), (1 ≤ δ → ∀ b < sliceBits, τ.getD b 0 ≠ 0) →
      ∀ (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ Ks.card + 1 → CacheOK prims Ks' (lab + 1) s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i τ (nextLabel (st i))) >>= hybridHonestRounds F reply fuel)).run'
            s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (coinKey prims.hash K (realCheckBuildingBlocks prims.hash K
          (prssCtx keys kT kP i)) >>= fun key =>
        expand prims.hash K key d).run (st i) >>= fun p => g i p.1 p.2) >>= hybridHonestRounds F reply
            (fuel + 1))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + sliceBits / Fintype.card E) + ε := by
  simp only [realTau_run, hL, hT, bind_assoc, pure_bind]
  refine coinPart_step prims K keys kT kP F reply fuel lab (fun i v => oracleStep
      (tauQuery prims K tg lab v d) >>=
    fun τ => g i τ (nextLabel (st i))) event s hn _ fun v s' hn' hle hfr => ?_
  have hcs' := cacheOK_of_frame hcs hfr
  by_cases hone : 1 ≤ δ
  · refine (probEvent_honest_common prims F reply fuel (tauQuery prims K tg lab v d) _ event
      (fun z => ¬ ∀ b < sliceBits, z.1.getD b 0 ≠ 0) s' ε fun z hz hbad => ?_).trans
        (add_le_add ((tauQuery_zero_le_Ks prims K tg lab v d sliceBits hd Ks Lk hLk s' hcs').trans
          (le_mul_of_one_le_left' hone)) le_rfl)
    rw [not_not] at hbad
    obtain ⟨k, hk⟩ := tauQuery_cache_Ks prims K tg lab v d Ks Lk hLk s' hcs' z hz
    obtain ⟨hle', hn'', -⟩ := localRun_D_one prims _ s' hn' z hz
    exact h z.1 (fun _ => hbad) (insert k Ks) z.2 (Finset.card_insert_le _ _) hk hn''
        (hle.trans hle')
  · refine (probEvent_honest_common prims F reply fuel (tauQuery prims K tg lab v d) _ event
      (fun _ => False) s' ε fun z hz _ => ?_).trans (by simp)
    obtain ⟨k, hk⟩ := tauQuery_cache_Ks prims K tg lab v d Ks Lk hLk s' hcs' z hz
    obtain ⟨hle', hn'', -⟩ := localRun_D_one prims _ s' hn' z hz
    exact h z.1 (fun h' => absurd h' hone) (insert k Ks) z.2 (Finset.card_insert_le _ _) hk hn''
      (hle.trans hle')

@[simp] theorem prssCtx_self (i : C.Party) : (prssCtx keys kT kP i).self = i := rfl

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem compareDigests_run {κ : Type} {G : OracleSpec κ} (ctx : Context C) (salts : Shares C Bit)
    (st : RunState C) :
    (compareDigests prims.hash (G := G) ctx salts).run st =
      oracleStep (digestQuery prims ctx.self salts st.history) >>= fun ds =>
        exchange (digestOutbox (E := E) ctx.self ds) >>= fun inbox =>
          require (DigestsAgree (E := E) ctx.self ds inbox) >>= fun _ => pure ((), st) := by
  simp only [compareDigests, StateT.run_bind, StateT.run_lift, StateT.run_get, bind_assoc,
      pure_bind]
  rw [← localStep_digests]
  rfl

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
/-- Honest digests, whose comparison passes. -/
theorem digest_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (st : C.Party → RunState C) (hh : HistAgree fun i => (st i).history)
    (salts : C.Party → Shares C Bit) (S : Shares C Bit) (hS : ∀ i T, i ∈ C.holders T → salts i T =
        S T)
    (g : C.Party → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ)
        (hcs : CacheOK prims Ks Lk s) (ε : ℝ≥0∞)
    (h : ∀ (s' : hs.QueryCache), CacheOK prims Ks Lk s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (st i)) >>= hybridHonestRounds F reply fuel)).run' s'}[event z]
            ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (compareDigests prims.hash (prssCtx keys kT kP i) (salts i)).run
          (st i) >>= fun p =>
        g i p.2) >>= hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε := by
  simp only [compareDigests_run, prssCtx_self, bind_assoc, pure_bind]
  refine probEvent_honest_local prims F reply (fuel + 1) (fun i => digestQuery prims i (salts i)
      (st i).history) _ event s ε
    fun z hz => ?_
  obtain ⟨hok, hlen, hag⟩ := digests_agree prims salts S hS _ hh Ks Lk s hcs z hz
  obtain ⟨hle, hn', -⟩ := localRun_D prims _ s hn z hz
  rw [honestRounds_exchange F reply fuel (fun i => digestOutbox (E := E) i (z.1 i)) _
    fun k j => by unfold digestOutbox; split_ifs <;> rfl]
  simp only [require_bind_of (digestsAgree_honest z.1 hlen hag _)]
  exact h z.2 hok hn' hle

end CoinSteps

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealFinal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
@[simp] theorem realCheckBuildingBlocks_randElements {κ : Type} {G : OracleSpec κ}
    (ctx : Context C) (c : ℕ) :
    (realCheckBuildingBlocks prims.hash (G := G) K ctx).randElements c = prssRandomness ctx
        (elementCodec prims.hash K) 1 c := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
@[simp] theorem realCheckBuildingBlocks_randBits {κ : Type} {G : OracleSpec κ} (ctx : Context C)
    (c : ℕ) :
    (realCheckBuildingBlocks prims.hash (G := G) K ctx).randBits c =
      prssRandomness ctx (bitCodec prims.hash) 2 c := rfl

omit [Fintype E] [DecidableEq E] in
theorem rand_step' {R' : Type} [Field R'] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (codec : Codec (RoSpec hs C) C E R') (draw : RoDraw hs C R')
    (hlift : ∀ name key ρ idx count, codec.draw name key ρ idx count =
      liftComp (draw name key ρ idx count) (LocalSpec hs C))
    (hdraw : ∀ name key ρ idx count, FrameR prims (draw name key ρ idx count))
    (idx count : ℕ) (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i, (st i).label = lab)
    (g : C.Party → PrssOutput C R' × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (rr : C.Term → ℕ → R') (zz : C.Pair → ℕ → R') (s' : hs.QueryCache), NoMpc prims s' → s ≤
        s' →
      (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((honestR rr i, honestZ zz i), nextLabel (st i))) >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (prssRandomness (prssCtx keys kT kP i) codec idx count).run
          (st i) >>= g i) >>=
        hybridHonestRounds F reply fuel)).run' s}[event z] ≤ ε :=
  rand_step prims keys kT kP F reply fuel codec draw hlift hdraw idx count st lab hL (fun i a b => g i
      (a, b)) event s hn ε h

omit [Fintype E] [DecidableEq E] in
theorem extendMult_step' [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (products : C.Party → List (Product C E)) (n : ℕ) (hlen : ∀ i, (products i).length = n)
    (st : C.Party → RunState C) (lab : ℕ) (hL : ∀ i, (st i).label = lab)
    (g : C.Party → Shares C E × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (Z : Shares C E), (∀ k, ∑ T, Z T k = ∑ i, extendMultShare K i (products i) k) →
      ∀ (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((fun T k => if i ∈ C.holders T ∧ k < n then Z T k else 0),
          ⟨recordHistory prims K i (st i).history (fun T k => if i ∈ C.holders T ∧ k < n then Z T k else
              0) n,
            lab + 1, (st i).tag⟩)) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i)).extendMult
          (products i)).run (st i) >>=
        g i) >>= hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε :=
  extendMult_step prims K keys kT kP F reply fuel products n hlen st lab hL (fun i a b => g i
      (a, b)) event s hn ε h

theorem digest_step' {C : Committee} {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq
    E]
    {I O L R α : Type} (prims : Primitives hs C) (keys : C.Party → Tsig.Keys C)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) [Nonempty C.Party] (F : Functionality
        (RoSpec hs C) C I O L R) (reply : L → R) (fuel : ℕ)
    (st : C.Party → RunState C) (hh : HistAgree fun i => (st i).history)
    (salts : C.Party → Shares C Bit) (S : Shares C Bit) (hS : ∀ i T, i ∈ C.holders T → salts i T =
        S T)
    (g : C.Party → Unit × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ)
        (hcs : CacheOK prims Ks Lk s) (ε : ℝ≥0∞)
    (h : ∀ (s' : hs.QueryCache), CacheOK prims Ks Lk s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ((), st i)) >>= hybridHonestRounds F reply fuel)).run' s'}[event
            z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (compareDigests prims.hash (prssCtx keys kT kP i) (salts i)).run
          (st i) >>= g i) >>=
        hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤ ε :=
  digest_step prims keys kT kP F reply fuel st hh salts S hS (fun i b => g i
      ((), b)) event s hn Ks Lk hcs ε h

theorem challenge_step' [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (st : C.Party → RunState C) (lab tg : ℕ) (hL : ∀ i, (st i).label = lab) (hT : ∀ i,
        (st i).tag = tg)
    (g : C.Party → E × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ) (hLk : Lk ≤ lab)
        (hcs : CacheOK prims Ks Lk s)
    (ε : ℝ≥0∞)
    (h : ∀ (r : E) (Ks' : Finset Seed) (s' : hs.QueryCache), Ks'.card ≤ Ks.card + 1 →
      CacheOK prims Ks' (lab + 1) s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (r, nextLabel (st i))) >>= hybridHonestRounds F reply
            fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => (challenge prims.hash K (realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i))).run
              (st i) >>= g i) >>=
        hybridHonestRounds F reply (fuel + 1))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + (2 / Fintype.card E) ^ challengeTries) + ε :=
  challenge_step prims K keys kT kP F reply fuel st lab tg hL hT (fun i a b => g i
      (a, b)) event δ hδ s hn Ks Lk hLk
    hcs ε h

theorem tau_step' [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (d : ℕ)
    (hd : sliceBits ≤ d)
    (st : C.Party → RunState C) (lab tg : ℕ) (hL : ∀ i, (st i).label = lab) (hT : ∀ i,
        (st i).tag = tg)
    (g : C.Party → List E × RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ) (hLk : Lk ≤ lab)
        (hcs : CacheOK prims Ks Lk s)
    (ε : ℝ≥0∞)
    (h : ∀ (τ : List E), (1 ≤ δ → ∀ b < sliceBits, τ.getD b 0 ≠ 0) →
      ∀ (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ Ks.card + 1 → CacheOK prims Ks' (lab + 1) s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (τ, nextLabel (st i))) >>= hybridHonestRounds F reply
            fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => (coinKey prims.hash K (realCheckBuildingBlocks prims.hash K
          (prssCtx keys kT kP i)) >>= fun key =>
        expand prims.hash K key d).run (st i) >>= g i) >>= hybridHonestRounds F reply
            (fuel + 1))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + sliceBits / Fintype.card E) + ε :=
  tau_step prims K keys kT kP F reply fuel d hd st lab tg hL hT (fun i a b => g i
      (a, b)) event δ hδ s hn Ks Lk hLk
    hcs ε h

theorem real_final_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (A B : C.Party → ℕ → E) (D : C.Party → E) (a b : E)
    (hA : IsShamir K (fun i => A i 0) a) (hB : IsShamir K (fun i => B i 0) b) (hD : IsShamir K D
        (a * b))
    (hist : C.Party → C.Term → List Bit) (hh : HistAgree hist) (lab tg : ℕ)
    (g : C.Party → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (s : hs.QueryCache) (hn : NoMpc prims s) (Ks : Finset Seed) (Lk : ℕ) (hLk : Lk ≤ lab)
        (hcs : CacheOK prims Ks Lk s)
    (ε : ℝ≥0∞)
    (h : ∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ Ks.card + 1 → CacheOK prims Ks' (lab + 4) s' → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ⟨hist' i, lab + 4, tg⟩) >>= hybridHonestRounds F reply
            fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => (finalStep prims.hash K (prssCtx keys kT kP i) (realCheckBuildingBlocks prims.hash K
              (prssCtx keys kT kP i))
        (A i, B i, D i)).run ⟨hist i, lab, tg⟩ >>= fun p => g i p.2) >>= hybridHonestRounds F reply
            (fuel + 4))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + (2 / Fintype.card E) ^ challengeTries) + ε := by
  have := ThresholdLeanXmssSecurity.charTwo (E := E)
  simp only [finalStep, StateT.run_bind, bind_assoc, realCheckBuildingBlocks_randElements,
      realCheckBuildingBlocks_randBits]
  refine rand_step' prims keys kT kP F reply (fuel + 4) (elementCodec prims.hash K)
      (roElementDraw K) (elementDraw_prgHash prims K) (FrameR.elementDraw K) 1 2 _ lab
    (fun _ => rfl) _ event s hn _ fun r₁ zz₁ s₁ hn₁ hle₁ hfr₁ => ?_
  dsimp only [nextLabel]
  simp only [conv_prssCtx]
  set wa := fun i => conv K (localContext i) (honestR r₁ i) 0
  set wb := fun i => conv K (localContext i) (honestR r₁ i) 1
  refine extendMult_step' prims K keys kT kP F reply (fuel + 3) (fun i => [.shamir (fun _ => wa i)
      (fun _ => wb i) 1,
    .shamir (fun _ => wa i + A i 0) (fun _ => wb i + B i 0) 1]) 2 (fun _ => rfl) _ (lab + 1)
        (fun _ => rfl) _
    event s₁ hn₁ _ fun Z₂ hZ₂ s₂ hn₂ hle₂ hfr₂ => ?_
  dsimp only
  refine rand_step' prims keys kT kP F reply (fuel + 3) (bitCodec prims.hash) roPrgBits
    (bitDraw_prgHash prims) (ThresholdLeanXmssSecurity.FrameR.prgBits) 2 256 _
      (lab + 1 + 1)
    (fun _ => rfl) _ event s₂ hn₂ _ fun r₃ zz₃ s₃ hn₃ hle₃ hfr₃ => ?_
  dsimp only [nextLabel]
  have hs₃ : CacheOK prims Ks Lk s₃ := cacheOK_of_frame (cacheOK_of_frame
      (cacheOK_of_frame hcs hfr₁) hfr₂) hfr₃
  have hh₄ := histAgree_record prims K hist hh (fun i T g => if i ∈ C.holders T ∧ g < 2 then Z₂ T g else
      0) Z₂ 2
    (fun i T g hi hg => by simp [hi, hg])
  refine digest_step' prims keys kT kP F reply (fuel + 2) _ hh₄ (fun i => honestR r₃ i) r₃
    (fun i T hT => by simp [honestR, hT]) _ event s₃ hn₃ Ks Lk hs₃ _ fun s₄ hs₄ hn₄ hle₄ => ?_
  dsimp only
  refine challenge_step' prims K keys kT kP F reply (fuel + 1) _ (lab + 1 + 1 + 1) tg
      (fun _ => rfl) (fun _ => rfl) _
    event δ hδ s₄ hn₄ Ks Lk (by omega) hs₄ ε fun r Ks' s₅ hKs' hs₅ hn₅ hle₅ => ?_
  dsimp only [nextLabel]
  simp only [StateT.run_lift, bind_assoc, pure_bind, openSh_prssCtx]
  have hwa : IsShamir K wa (∑ T, r₁ T 0) := isShamir_honestR K r₁ 0
  have hwb : IsShamir K wb (∑ T, r₁ T 1) := isShamir_honestR K r₁ 1
  have hq : ∀ k < 2, IsShamir K (fun i => conv K (localContext i)
      (fun T g => if i ∈ C.holders T ∧ g < 2 then Z₂ T g else 0) k) (∑ T, Z₂ T k) := fun k hk =>
    (isShamir_conv Z₂ k).congr (fun i => (conv_congr i _ _ k fun T hT => by simp [hT, hk]).symm) rfl
  have hq0 : ∑ T, Z₂ T 0 = (∑ T, r₁ T 0) * (∑ T, r₁ T 1) := by
    rw [hZ₂ 0]
    simp only [extendMultShare, List.getElem?_cons_zero, productShare, mulSh, localContext,
        Finset.sum_range_one]
    exact sum_lagrangeAll_shamir K hwa hwb
  have hq1 : ∑ T, Z₂ T 1 = ((∑ T, r₁ T 0) + a) * ((∑ T, r₁ T 1) + b) := by
    rw [hZ₂ 1]
    simp only [extendMultShare, List.getElem?_cons_succ, List.getElem?_cons_zero, productShare,
        mulSh,
      localContext, Finset.sum_range_one]
    exact sum_lagrangeAll_shamir K (hwa.add hA) (hwb.add hB)
  set vals : ℕ → E := fun k => match k with
    | 0 => (∑ T, r₁ T 0) + r * ((∑ T, r₁ T 0) + a)
    | 1 => (∑ T, r₁ T 1) + r * ((∑ T, r₁ T 1) + b)
    | _ => (∑ T, r₁ T 0) * (∑ T, r₁ T 1) +
        (a * b + (∑ T, r₁ T 0) * (∑ T, r₁ T 1) + ((∑ T, r₁ T 0) + a) * ((∑ T, r₁ T 1) + b)) * r +
        ((∑ T, r₁ T 0) + a) * ((∑ T, r₁ T 1) + b) * r ^ 2 with hvals
  have hv : ∀ k < 3, IsShamir K (fun i => (fun k => match k with
      | 0 => wa i + r * (wa i + A i 0)
      | 1 => wb i + r * (wb i + B i 0)
      | _ => conv K (localContext i) (fun T k => if i ∈ C.holders T ∧ k < 2 then Z₂ T k else 0) 0 +
          (D i + conv K (localContext i) (fun T k => if i ∈ C.holders T ∧ k < 2 then Z₂ T k else 0)
              0 +
            conv K (localContext i) (fun T k => if i ∈ C.holders T ∧ k < 2 then Z₂ T k else 0) 1) *
                r +
          conv K (localContext i) (fun T k => if i ∈ C.holders T ∧ k < 2 then Z₂ T k else 0) 1 * r
              ^ 2 : ℕ → E) k)
      (vals k) := by
    intro k hk
    interval_cases k
    · exact (hwa.add ((hwa.add hA).mul_left r)).congr (fun i => rfl) rfl
    · exact (hwb.add ((hwb.add hB).mul_left r)).congr (fun i => rfl) rfl
    · have h0 := hq 0 (by norm_num)
      have h1 := hq 1 (by norm_num)
      refine ((h0.add (((hD.add h0).add h1).mul_right r)).add (h1.mul_right (r ^ 2))).congr
          (fun i => rfl) ?_
      rw [hq0, hq1]; rfl
  have hfinal : vals 0 * vals 1 = vals 2 := by
    have two : (2 : E) = 0 := CharTwo.two_eq_zero
    simp only [hvals]
    linear_combination (-(a * b * r)) * two
  refine openSh_step prims K F reply fuel _ vals 3 hv _ event s₅ ε ?_
  have hc : ∀ i, openValueN K i _ (fun k => openOut (E := E) k _ 3 i) 0 *
      openValueN K i _ (fun k => openOut (E := E) k _ 3 i) 1 =
      openValueN K i _ (fun k => openOut (E := E) k _ 3 i) 2 := fun i => by
    have hval := (openShN_honest K _ vals 3 hv i).2
    rw [hval 0 (by norm_num), hval 1 (by norm_num), hval 2 (by norm_num), hfinal]
  simp only [require_bind_of (hc _)]
  exact h _ Ks' s₅ hKs' hs₅ hn₅ (hle₁.trans (hle₂.trans (hle₃.trans (hle₄.trans hle₅))))

end RealFinal

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealHalving

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

theorem real_halving_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (width : ℕ)
    (hwidth : 1 ≤ width) :
    ∀ (n j₀ : ℕ), j₀ + n = halvingSteps width → ∀ (A B : C.Party → ℕ → E) (D : C.Party → E)
        (Av Bv : ℕ → E),
      (∀ k, IsShamir K (fun i => A i k) (Av k)) → (∀ k, IsShamir K (fun i => B i k) (Bv k)) →
      IsShamir K D (∑ k ∈ range (halvedLength^[j₀] width), Av k * Bv k) →
      ∀ (hist : C.Party → C.Term → List Bit), HistAgree hist → ∀ (lab tg Lk c : ℕ)
          (Ks : Finset Seed),
      Lk ≤ lab → Ks.card ≤ c → ∀ (s : hs.QueryCache), NoMpc prims s → CacheOK prims Ks Lk s → ∀
          (fuel : ℕ)
      (g : C.Party → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
          (C.Party → Option α) → Prop) (δ : ℝ≥0∞),
      (event (fun _ => none) → 1 ≤ δ) → ∀ (ε : ℝ≥0∞),
      (∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
        Ks'.card ≤ c + n + 1 → CacheOK prims Ks' (lab + 2 * n + 4) s' → NoMpc prims s' → s ≤ s' →
        Pr{let z ← (simulateQ (prims.localAnswer)
          (honestStart (fun i => g i ⟨hist' i, lab + 2 * n + 4, tg⟩) >>= hybridHonestRounds F reply
              fuel)).run' s'}[event z] ≤ ε) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => ((List.range' j₀ n).foldlM (halvingStep prims.hash K (prssCtx keys kT kP i)
          (realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i)) width)
              (A i, B i, D i)).run ⟨hist i, lab, tg⟩ >>= fun x =>
            (finalStep prims.hash K (prssCtx keys kT kP i) (realCheckBuildingBlocks prims.hash K
                (prssCtx keys kT kP i)) x.1).run
                x.2 >>=
              fun p => g i p.2) >>= hybridHonestRounds F reply
                  (fuel + 2 * n + 4))).run' s}[event z] ≤ δ * chalErr E c (n + 1) + ε := by
  intro n
  induction n with
  | zero =>
    intro j₀ hj A B D Av Bv hA hB hD hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    simp only [List.range'_zero, List.foldlM_nil, StateT.run_pure, pure_bind, Nat.mul_zero,
        Nat.add_zero]
    rw [Nat.add_zero] at hj
    subst hj
    rw [iterate_halvingSteps width hwidth, Finset.sum_range_one] at hD
    refine (real_final_bound prims K keys kT kP F reply fuel A B D (Av 0) (Bv 0) (hA 0)
        (hB 0) hD hist hh lab tg g
      event δ hδ s hn Ks Lk hLk hcs ε fun hist' Ks' s' h1 h2 h3 h4 => h hist' Ks' s'
          (by omega) h2 h3 h4).trans ?_
    simp only [chalErr, zero_add, Finset.sum_range_one, Nat.add_zero]
    gcongr
  | succ n ih =>
    intro j₀ hj A B D Av Bv hA hB hD hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    have := ThresholdLeanXmssSecurity.charTwo (E := E)
    rw [List.range'_succ, show fuel + 2 * (n + 1) + 4 = (fuel + 2 * n + 5) + 1 by ring]
    simp only [List.foldlM_cons, halvingStep, bind_assoc, pure_bind, StateT.run_bind]
    set ℓ := halvedLength^[j₀] width with hℓ
    set half := halvedLength ℓ with hhalf
    let hiv := fun (v : ℕ → E) k => if k + half < ℓ then v (k + half) else 0
    refine extendMult_step' prims K keys kT kP F reply (fuel + 2 * n + 5) (fun i => [.shamir (A i)
        (B i) half,
      .shamir (fun k => A i k + hiv (A i) k) (fun k => B i k + hiv (B i) k) half]) 2
          (fun _ => rfl) _ lab
      (fun _ => rfl) _ event s hn _ fun Z₁ hZ₁ s₁ hn₁ hle₁ hfr₁ => ?_
    dsimp only
    have hs₁ := cacheOK_of_frame hcs hfr₁
    rw [chalErr_succ]
    have hKc : (Ks.card : ℝ≥0∞) / 2 ^ 256 ≤ c / 2 ^ 256 := by gcongr
    refine le_trans (challenge_step' prims K keys kT kP F reply (fuel + 2 * n + 4) _ (lab + 1) tg
        (by intro; rfl)
      (by intro; rfl) _ event δ hδ s₁ hn₁ Ks Lk (by omega) hs₁ (δ * chalErr E (c + 1)
          (n + 1) + ε) ?_) ?_
    swap
    · rw [mul_add δ _ (chalErr E (c + 1) (n + 1)), ← add_assoc]
      gcongr
    intro r Ks₂ s₂ hKs₂ hs₂ hn₂ hle₂
    dsimp only [nextLabel]
    have hhi : ∀ (f : C.Party → ℕ → E) (a : ℕ → E), (∀ k, IsShamir K (fun i => f i k) (a k)) →
        ∀ k, IsShamir K (fun i => hiv (f i) k) (hiv a k) := fun f a hf k => (hf (k + half)).ite K _
    have hfold : ∀ (f : C.Party → ℕ → E) (a : ℕ → E), (∀ k, IsShamir K (fun i => f i k) (a k)) →
        ∀ k, IsShamir K (fun i => f i k + r * (f i k + hiv (f i) k)) (a k + r * (a k + hiv a k)) :=
      fun f a hf k => (hf k).add (((hf k).add (hhi f a hf k)).mul_left r)
    have hsum : ∀ (f : C.Party → ℕ → E) (a : ℕ → E), (∀ k, IsShamir K (fun i => f i k) (a k)) →
        ∀ k, IsShamir K (fun i => f i k + hiv (f i) k) (a k + hiv a k) :=
      fun f a hf k => (hf k).add (hhi f a hf k)
    have hq : ∀ k < 2, IsShamir K (fun i => conv K (localContext i)
        (fun T g => if i ∈ C.holders T ∧ g < 2 then Z₁ T g else 0) k) (∑ T, Z₁ T k) := fun k hk =>
      (isShamir_conv Z₁ k).congr (fun i => (conv_congr i _ _ k fun T hT => by simp [hT, hk]).symm)
          rfl
    have hq0 : ∑ T, Z₁ T 0 = ∑ k ∈ range half, Av k * Bv k := by
      rw [hZ₁ 0]
      simp only [extendMultShare, List.getElem?_cons_zero, productShare, mulSh, localContext]
      exact sum_lagrangeAll_shamir_sum K hA hB half
    have hq1 : ∑ T, Z₁ T 1 = ∑ k ∈ range half, (Av k + hiv Av k) * (Bv k + hiv Bv k) := by
      rw [hZ₁ 1]
      simp only [extendMultShare, List.getElem?_cons_succ, List.getElem?_cons_zero, productShare,
          mulSh,
        localContext]
      exact sum_lagrangeAll_shamir_sum K (hsum A Av hA) (hsum B Bv hB) half
    simp only [conv_prssCtx]
    refine ih (j₀ + 1) (by omega) _ _ _ (fun k => Av k + r * (Av k + hiv Av k))
      (fun k => Bv k + r * (Bv k + hiv Bv k)) (hfold A Av hA) (hfold B Bv hB) ?_ _
      (histAgree_record prims K hist hh _ Z₁ 2 fun i T g hi hg => by simp [hi, hg]) (lab + 1 + 1) tg
          (lab + 1 + 1)
      (c + 1) Ks₂ le_rfl (by omega) s₂ hn₂ hs₂ fuel g event δ hδ ε fun hist' Ks' s' h1 h2 h3 h4 =>
          ?_
    · have h0 := hq 0 (by norm_num)
      have h1 := hq 1 (by norm_num)
      refine ((h0.add ((hD.add h1).mul_right r)).add (h1.mul_right (r ^ 2))).congr (fun i => rfl) ?_
      rw [hq0, hq1, Function.iterate_succ_apply', ← hℓ, ← hhalf, sum_range_halving_fold,
          sum_range_padded Av Bv ℓ]
    · have hlab : lab + 1 + 1 + 2 * n + 4 = lab + 2 * (n + 1) + 4 := by ring
      rw [hlab] at h2 ⊢
      exact h hist' Ks' s' (by omega) h2 h3 (hle₁.trans (hle₂.trans h4))

end RealHalving

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealSlice

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

theorem real_slice_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (τ : List E) (count : ℕ)
    (hτ : ∀ b < sliceBits, τ.getD b 0 ≠ 0) (hwidth : 0 < sliceWidth count) :
    ∀ (n j₀ : ℕ), j₀ + n = sliceBits → ∀ (xs ys : C.Party → Shares C E) (D : C.Party → E)
        (XS YS : Shares C E),
      (∀ i T, i ∈ C.holders T → xs i T = XS T ∧ ys i T = YS T) →
      IsShamir K D (∑ k ∈ range (sliceWidth count * 2 ^ (sliceBits - j₀)),
        coinProduct τ 0 (sliceBits - j₀) (k / sliceWidth count) * (∑ T, XS T k) * ∑ T, YS T k) →
      ∀ (hist : C.Party → C.Term → List Bit), HistAgree hist → ∀ (lab tg Lk c : ℕ)
          (Ks : Finset Seed),
      Lk ≤ lab → Ks.card ≤ c → ∀ (s : hs.QueryCache), NoMpc prims s → CacheOK prims Ks Lk s → ∀
          (fuel : ℕ)
      (g : C.Party → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
          (C.Party → Option α) → Prop) (δ : ℝ≥0∞),
      (event (fun _ => none) → 1 ≤ δ) → ∀ (ε : ℝ≥0∞),
      (∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
        Ks'.card ≤ c + n + halvingSteps (sliceWidth count) + 1 →
        CacheOK prims Ks' (lab + 2 * n + 2 * halvingSteps (sliceWidth count) + 4) s' → NoMpc prims
            s' → s ≤ s' →
        Pr{let z ← (simulateQ (prims.localAnswer)
          (honestStart (fun i => g i ⟨hist' i, lab + 2 * n + 2 * halvingSteps
              (sliceWidth count) + 4, tg⟩) >>=
            hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => ((List.range' j₀ n).foldlM (sliceStep prims.hash K (prssCtx keys kT kP i)
          (realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i)) τ count)
              (xs i, ys i, D i)).run ⟨hist i, lab, tg⟩ >>= fun p =>
            ((List.range (halvingSteps (sliceWidth count))).foldlM (halvingStep prims.hash K
                (prssCtx keys kT kP i)
              (realCheckBuildingBlocks prims.hash K (prssCtx keys kT kP i)) (sliceWidth count))
              (conv K (prssCtx keys kT kP i) p.1.1, conv K (prssCtx keys kT kP i) p.1.2.1,
                  p.1.2.2)).run p.2 >>= fun x =>
            (finalStep prims.hash K (prssCtx keys kT kP i) (realCheckBuildingBlocks prims.hash K
                (prssCtx keys kT kP i)) x.1).run
                x.2 >>=
              fun q => g i q.2) >>=
          hybridHonestRounds F reply (fuel + 2 * n + 2 * halvingSteps
              (sliceWidth count) + 4))).run' s}[event z] ≤
        δ * chalErr E c (n + halvingSteps (sliceWidth count) + 1) + ε := by
  have := ThresholdLeanXmssSecurity.charTwo (E := E)
  intro n
  induction n with
  | zero =>
    intro j₀ hj xs ys D XS YS hxy hD hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    simp only [List.range'_zero, List.foldlM_nil, StateT.run_pure, pure_bind, Nat.mul_zero,
        Nat.add_zero, zero_add]
    rw [Nat.add_zero] at hj
    subst hj
    rw [List.range_eq_range']
    simp only [conv_prssCtx]
    refine real_halving_bound prims K keys kT kP F reply (sliceWidth count) hwidth _ 0
        (by omega) _ _ D
      (fun k => ∑ T, XS T k) (fun k => ∑ T, YS T k) (fun k => (isShamir_conv XS k).congr (fun i =>
        (conv_congr i _ _ k fun T hT => by rw [(hxy i T hT).1]).symm) rfl)
      (fun k => (isShamir_conv YS k).congr (fun i =>
        (conv_congr i _ _ k fun T hT => by rw [(hxy i T hT).2]).symm) rfl) ?_ hist hh lab tg Lk c
            Ks hLk hKs s hn hcs
      fuel g event δ hδ ε fun hist' Ks' s' h1 h2 h3 h4 => h hist' Ks' s' (by omega) h2 h3 h4
    refine hD.congr (fun i => rfl) ?_
    simp only [Nat.sub_self, pow_zero, mul_one, Function.iterate_zero, id, coinProduct_zero_width,
        one_mul]
  | succ n ih =>
    intro j₀ hj xs ys D XS YS hxy hD hist hh lab tg Lk c Ks hLk hKs s hn hcs fuel g event δ hδ ε h
    rw [List.range'_succ, show fuel + 2 * (n + 1) + 2 * halvingSteps (sliceWidth count) + 4 =
      (fuel + 2 * n + 2 * halvingSteps (sliceWidth count) + 5) + 1 by ring]
    simp only [List.foldlM_cons, sliceStep, bind_assoc, pure_bind, StateT.run_bind]
    set width := sliceWidth count with hwidth_def
    set half := width * 2 ^ (sliceBits - 1 - j₀) with hhalf
    set rest := fun k => coinProduct τ 0 (sliceBits - 1 - j₀) (k / width) with hrest
    refine extendMult_step' prims K keys kT kP F reply (fuel + 2 * n + 2 * halvingSteps width + 5)
      (fun i => [.replicated (fun T k => rest k * xs i T k) (ys i) half,
        .replicated (fun T k => rest k * (xs i T k + xs i T (k + half)))
            (fun T k => ys i T k + ys i T (k + half)) half])
      2 (fun _ => rfl) _ lab (fun _ => rfl) _ event s hn _ fun Z₁ hZ₁ s₁ hn₁ hle₁ hfr₁ => ?_
    dsimp only
    have hs₁ := cacheOK_of_frame hcs hfr₁
    rw [show n + 1 + halvingSteps width + 1 = (n + halvingSteps width + 1) + 1 by ring,
        chalErr_succ]
    have hKc : (Ks.card : ℝ≥0∞) / 2 ^ 256 ≤ c / 2 ^ 256 := by gcongr
    refine le_trans (challenge_step' prims K keys kT kP F reply
        (fuel + 2 * n + 2 * halvingSteps width + 4) _
      (lab + 1) tg (by intro; rfl) (by intro; rfl) _ event δ hδ s₁ hn₁ Ks Lk (by omega) hs₁
      (δ * chalErr E (c + 1) (n + halvingSteps width + 1) + ε) ?_) ?_
    swap
    · rw [mul_add δ _ (chalErr E (c + 1) (n + halvingSteps width + 1)), ← add_assoc]
      gcongr
    intro r Ks₂ s₂ hKs₂ hs₂ hn₂ hle₂
    dsimp only [nextLabel]
    have hw : sliceBits - 1 - j₀ = n := by omega
    set cc := τ.getD (sliceBits - 1 - j₀) 0 with hcc
    have hc : cc ≠ 0 := hτ _ (by omega)
    let Xv := fun k => ∑ T, XS T k
    let Yv := fun k => ∑ T, YS T k
    have hq : ∀ k < 2, IsShamir K (fun i => conv K (localContext i)
        (fun T g => if i ∈ C.holders T ∧ g < 2 then Z₁ T g else 0) k) (∑ T, Z₁ T k) := fun k hk =>
      (isShamir_conv Z₁ k).congr (fun i => (conv_congr i _ _ k fun T hT => by simp [hT, hk]).symm)
          rfl
    have hq0 : ∑ T, Z₁ T 0 = ∑ k ∈ range half, rest k * Xv k * Yv k := by
      rw [hZ₁ 0]
      simp only [extendMultShare, List.getElem?_cons_zero]
      rw [sum_productShare_replicated K _ _ (fun T k => rest k * XS T k) YS half
        (fun i T hT => by funext k; rw [(hxy i T hT).1]) (fun i T hT => (hxy i T hT).2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Xv, Yv, ← Finset.mul_sum]
    have hq1 : ∑ T, Z₁ T 1 = ∑ k ∈ range half, rest k * (Xv k + Xv (k + half)) * (Yv k + Yv
        (k + half)) := by
      rw [hZ₁ 1]
      simp only [extendMultShare, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [sum_productShare_replicated K _ _ (fun T k => rest k * (XS T k + XS T (k + half)))
        (fun T k => YS T k + YS T (k + half)) half
        (fun i T hT => by funext k; rw [(hxy i T hT).1]) (fun i T hT => by funext k; rw [(hxy i T
            hT).2])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Xv, Yv, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsplit := slice_sum_split τ width (sliceBits - 1 - j₀) hwidth Xv Yv
    rw [show sliceBits - 1 - j₀ + 1 = sliceBits - j₀ by omega] at hsplit
    simp only [conv_prssCtx]
    refine ih (j₀ + 1) (by omega) _ _ _ (fun T k => XS T k + r * (XS T k + XS T (k + half)))
      (fun T k => YS T k + r * (YS T k + YS T (k + half)))
      (fun i T hT => ⟨by funext k; rw [(hxy i T hT).1], by funext k; rw [(hxy i T hT).2]⟩) ?_ _
      (histAgree_record prims K hist hh _ Z₁ 2 fun i T g hi hg => by simp [hi, hg]) (lab + 1 + 1) tg
          (lab + 1 + 1)
      (c + 1) Ks₂ le_rfl (by omega) s₂ hn₂ hs₂ fuel g event δ hδ ε fun hist' Ks' s' h1 h2 h3 h4 =>
          ?_
    · have h0 := hq 0 (by norm_num)
      have h1 := hq 1 (by norm_num)
      refine (((h0.mul_left (1 + r)).add (((hD.add h0).div cc).mul_left r)).add (h1.mul_left (r *
          (1 + r)))).congr
        (fun i => rfl) ?_
      rw [hq0, hq1, show sliceBits - (j₀ + 1) = sliceBits - 1 - j₀ by omega]
      rw [sum_range_slice_fold rest Xv Yv half r cc _ hc hsplit]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Xv, Yv, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    · have hlab : lab + 1 + 1 + 2 * n + 2 * halvingSteps width + 4 =
          lab + 2 * (n + 1) + 2 * halvingSteps width + 4 := by ring
      rw [hlab] at h2 ⊢
      exact h hist' Ks' s' (by omega) h2 h3 (hle₁.trans (hle₂.trans h4))

end RealSlice

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section RealCheck

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
        {I O L R α : Type}
  (prims : Primitives hs C) (K : Constants C E) (keys : C.Party → Tsig.Keys C) (kT : C.Term → Seed)
  (kP : C.Pair → Seed)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem tau_split {κ : Type} {G : OracleSpec κ} {β : Type} (ctx : Context C) (d : ℕ)
    (st : RunState C)
    (f : List E × RunState C → PartyM (RoSpec hs C) C E G β) :
    ((coinKey prims.hash K (realCheckBuildingBlocks prims.hash (G := G) K ctx)).run st >>= fun x =>
        (expand prims.hash K x.1 d).run x.2 >>=
        f) =
      (coinKey prims.hash K (realCheckBuildingBlocks prims.hash K ctx) >>= fun key => expand prims.hash K key d).run st >>= f := by
  rw [StateT.run_bind, bind_assoc]

/-- An honest real check of correct tuples.
It aborts only on a coin. -/
theorem real_check_bound [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R)
    (tuples : C.Party → List (Tuple C)) (cnt : ℕ) (hcnt : ∀ i, ((tuples i).map
        (·.count)).sum = cnt) (hpos : cnt ≠ 0)
    (LX LY LZ : Shares C E)
    (hag : ∀ i T, i ∈ C.holders T → liftedPart (E := E) (tuples i) (·.x) T = LX T ∧
      liftedPart (E := E) (tuples i) (·.y) T = LY T ∧ liftedPart (E := E) (tuples i) (·.z) T = LZ T)
    (hprod : ∀ k, ∑ T, LZ T k = (∑ T, LX T k) * ∑ T, LY T k)
    (hist : C.Party → C.Term → List Bit) (hh : HistAgree hist) (lab tg Lk c : ℕ) (Ks : Finset Seed)
    (hLk : Lk ≤ lab) (hKs : Ks.card ≤ c) (s : hs.QueryCache) (hn : NoMpc prims s)
        (hcs : CacheOK prims Ks Lk s) (fuel : ℕ)
    (g : C.Party → RunState C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ) (ε : ℝ≥0∞)
    (h : ∀ (hist' : C.Party → C.Term → List Bit) (Ks' : Finset Seed) (s' : hs.QueryCache),
      Ks'.card ≤ c + halvings cnt + 2 → CacheOK prims Ks' (lab + 2 * halvings cnt + 5) s' → NoMpc
          prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i ⟨hist' i, lab + 2 * halvings cnt + 5, tg⟩) >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart
          (fun i => (check prims.hash K (prssCtx keys kT kP i) (realCheckBuildingBlocks prims.hash K
              (prssCtx keys kT kP i))
        (tuples i)).run ⟨hist i, lab, tg⟩ >>= fun p => g i p.2) >>=
          hybridHonestRounds F reply (fuel + 2 * halvings cnt + 5))).run' s}[event z] ≤
      δ * (Ks.card / 2 ^ 256 + sliceBits / Fintype.card E) + (δ * chalErr E (c + 1)
          (halvings cnt + 1) + ε) := by
  have := ThresholdLeanXmssSecurity.charTwo (E := E)
  have hne : ∀ i, ((tuples i).map (·.count)).sum ≠ 0 := fun i => by rw [hcnt i]; exact hpos
  simp only [check_eq _ _ _ _ _ (hne _), hcnt, StateT.run_bind, bind_assoc]
  rw [show fuel + 2 * halvings cnt + 5 = (fuel + 2 * halvings cnt + 4) + 1 by ring]
  simp only [tau_split]
  refine tau_step' prims K keys kT kP F reply (fuel + 2 * halvings cnt + 4) (coins cnt)
      (sliceBits_le_coins hpos) _
    lab tg (by intro; rfl) (by intro; rfl) _ event δ hδ s hn Ks Lk hLk hcs _ ?_
  intro τ hτ' Ks₁ s₁ hKs₁ hs₁ hn₁ hle₁
  dsimp only [nextLabel]
  by_cases hτ : ∀ b < sliceBits, τ.getD b 0 ≠ 0
  swap
  · simp only [StateT.run_lift, require, hτ, ↓reduceIte, failure_bind]
    exact probEvent_failure_zero prims F reply _ event (fun he => hτ (hτ' (hδ he))) s₁ _
  simp only [StateT.run_lift, require_bind_of hτ, pure_bind]
  have hR : halvings cnt = sliceBits + halvingSteps (sliceWidth cnt) := rfl
  rw [show List.range sliceBits = List.range' 0 sliceBits from List.range_eq_range',
    show halvings cnt - sliceBits = halvingSteps (sliceWidth cnt) by omega,
    show fuel + 2 * halvings cnt + 4 = fuel + 2 * sliceBits + 2 * halvingSteps
        (sliceWidth cnt) + 4 by omega,
    show halvings cnt + 1 = sliceBits + halvingSteps (sliceWidth cnt) + 1 by omega]
  refine real_slice_bound prims K keys kT kP F reply τ cnt hτ (sliceWidth_pos hpos) sliceBits 0
      (by simp) _ _ _
    (fun T k => wordWeightOf K τ cnt k * LX T k) LY
    (fun i T hT => ⟨by funext k; simp only [(hag i T hT).1], (hag i T hT).2.1⟩) ?_ hist hh
        (lab + 1) tg (lab + 1)
    (c + 1) Ks₁ le_rfl (by omega) s₁ hn₁ hs₁ fuel g event δ hδ ε fun hist' Ks' s' h1 h2 h3 h4 => ?_
  · refine (isShamir_conv (claimOf K τ cnt LZ) 0).congr (fun i => (conv_congr i _ _ 0 fun T hT => by
      simp only [claimOf, (hag i T hT).2.2]).symm) ?_
    simp only [claimOf, Nat.sub_zero]
    rw [Finset.sum_comm, mul_comm (sliceWidth cnt)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hprod k, ← Finset.mul_sum]
    simp only [sliceOf]
    ring
  · have hlab : lab + 1 + 2 * sliceBits + 2 * halvingSteps (sliceWidth cnt) + 4 = lab + 2 *
      halvings cnt + 5 := by
      omega
    rw [hlab] at h2 ⊢
    exact h hist' Ks' s' (by omega) h2 h3 (hle₁.trans h4)

end RealCheck

end ThresholdLeanXmssSecurity
