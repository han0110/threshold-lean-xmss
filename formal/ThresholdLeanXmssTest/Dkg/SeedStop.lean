module

public import ThresholdLeanXmssDkg.Proofs.Reduction

/-!
# Test: the seed generation stops when no honest operator runs

A counter adversary sends an abort frame in the commit round.
Each honest operator aborts, the executor stops, and the adversary gets two calls with `runLimit
= 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {κ : Type} {G : OracleSpec κ}

theorem advance_liftComp_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (g : β → OracleComp (PartySpec hs C E G) (Option α)) :
    advance (liftComp oa (PartySpec hs C E G) >>= g) = oa >>= fun b => advance (g b) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, bind_assoc, liftComp_liftM_query]
    simp only [← ih]
    cases t <;> rfl

theorem run_localStep_bind {α β : Type} (oa : OracleComp (unifSpec + hs) β)
    (f : β → PartyM hs C E G α) :
    (localStep oa >>= f).run = liftComp oa (PartySpec hs C E G) >>= fun b => (f b).run := by
  simp only [localStep]
  rw [OptionT.run_bind, OptionT.run_lift]
  simp [Option.elimM]

theorem advance_exchange_bind {α : Type} (outbox : Mail C E) (f : Mail C E → PartyM hs C E G α) :
    ∃ K, advance (exchange outbox >>= f).run = pure (Step.wait outbox K) ∧
      ∀ inbox, (C.parties.any fun j => Msg.isAbort (inbox j)) = true → K inbox = pure none :=
  ⟨_, rfl, fun inbox h => by
    obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp h
    simp
    exact ⟨inbox, rfl, none, ite_eq_left ⟨j, hj, hj'⟩, rfl⟩⟩

/-- A step that waits for a round and aborts on each inbox with an abort frame. -/
def StopsOnAbort {α : Type} (step : Step hs C E G α) : Prop :=
  ∃ outbox k, step = .wait outbox k ∧
    ∀ inbox, (C.parties.any fun j => Msg.isAbort (inbox j)) = true → k inbox = pure none

theorem stopsOnAbort_exchange_bind {α : Type} (outbox : Mail C E)
    (f : Mail C E → PartyM hs C E G α) :
    ∀ s ∈ support (advance (exchange outbox >>= f).run), StopsOnAbort s := by
  obtain ⟨K, hK, h⟩ := advance_exchange_bind outbox f
  intro s hs
  rw [hK] at hs
  exact ⟨outbox, K, eq_of_mem_support_pure hs, h⟩

/-- The seed generation of an honest operator waits for the commit round and aborts on an abort
frame. -/
theorem stopsOnAbort_seedGen (hash : Hash C (OracleComp (unifSpec + hs))) (i : C.Party) :
    ∀ s ∈ support (advance (seedGen (E := E) (G := G) hash i).run), StopsOnAbort s := by
  intro s hs
  unfold seedGen at hs
  rw [run_localStep_bind, advance_liftComp_bind] at hs
  obtain ⟨own, -, hs⟩ := support_bind_exists hs
  unfold seedGenWith commitRevealEcho at hs
  simp only [bind_assoc] at hs
  rw [run_localStep_bind, advance_liftComp_bind] at hs
  obtain ⟨commitments, -, hs⟩ := support_bind_exists hs
  exact stopsOnAbort_exchange_bind _ _ s hs

theorem mem_support_sequenceFin {ι' : Type} {spec : OracleSpec ι'} {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp spec α) (f : Fin n → α),
      f ∈ support (OverPermutation.sequenceFin computation) → ∀ i, f i ∈ support (computation i)
  | 0, _, _, _, i => i.elim0
  | n + 1, computation, f, hf, i => by
    simp only [OverPermutation.sequenceFin] at hf
    obtain ⟨head, hhead, hf⟩ := support_bind_exists hf
    obtain ⟨tail, htail, hf⟩ := support_bind_exists hf
    rw [eq_of_mem_support_pure hf]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hhead
    · exact mem_support_sequenceFin (fun index : Fin n => computation index.succ) tail htail j

/-- A counter adversary.
It counts its calls and, in its first round, sends an abort frame from each corrupt operator to
each honest operator. -/
abbrev counterNet (D : C.Coalition) : NetAdversary hs C E where
  State := ℕ
  start := pure 0
  round s _ := pure (s + 1, fun c i => if s = 0 ∧ c ∈ D.1 ∧ i ∉ D.1 then some .abort else none)

/-- A coalition leaves an honest operator. -/
theorem exists_honest (D : C.Coalition) : ∃ i, i ∉ D.1 := by
  by_contra h
  have hall : ∀ i, i ∈ D.1 := fun i => by
    by_contra hi
    exact h ⟨i, hi⟩
  have hcard : (Finset.univ : Finset C.Party).card ≤ D.1.card := Finset.card_le_card fun i _ =>
      hall i
  have := D.2
  have := C.one_le_t
  simp only [Finset.card_univ, Fintype.card_fin, Committee.n] at hcard
  omega

/-- The first round of the seed generation against `counterNet`.
The adversary is called once, and each honest operator aborts. -/
theorem stepRound_counter (D : C.Coalition) (hD : D.1.Nonempty) (steps : C.Party → Step hs C E G
    (Tsig.Keys C))
    (hwait : ∀ i, i ∉ D.1 → StopsOnAbort (steps i)) (hdone : ∀ i, i ∈ D.1 → steps i = .done none) :
    ∀ x ∈ support (stepRound publicRoles D (counterNet D) 0 steps), x.1 = 1 ∧ ∀ j, x.2.1 j = .done
        none := by
  intro x hx
  simp only [stepRound, publicRoles, counterNet, pure_bind] at hx
  obtain ⟨steps', hsteps', hx⟩ := support_bind_exists hx
  rw [eq_of_mem_support_pure hx]
  refine ⟨rfl, fun j => ?_⟩
  have hj := mem_support_sequenceFin _ steps' hsteps' j
  by_cases hjD : j ∈ D.1
  · rw [hdone j hjD] at hj
    exact eq_of_mem_support_pure hj
  · obtain ⟨outbox, k, hstep, habort⟩ := hwait j hjD
    rw [hstep] at hj
    simp only [hjD, ite_false] at hj
    obtain ⟨c, hc⟩ := hD
    rw [habort] at hj
    · exact eq_of_mem_support_pure hj
    · refine List.any_eq_true.mpr ⟨c, by simp [Committee.parties], ?_⟩
      simp [hc, Msg.isAbort]

/-- The seed generation against `counterNet` stops after its commit round.
The adversary is called once, in the commit round, and no honest operator has keys. -/
theorem executePhase_seedGen_counter (hash : Hash C (OracleComp (unifSpec + hs))) (D : C.Coalition)
    (hD : D.1.Nonempty) :
    ∀ x ∈ support (executePhase publicRoles D (counterNet D) setupRounds 0 fun i =>
      (seedGen hash i : PartyM hs C E RealSpec (Tsig.Keys C))), x.1 = 1 ∧ ∀ i, x.2 i = none := by
  intro x hx
  unfold executePhase at hx
  obtain ⟨steps, hsteps, hx⟩ := support_bind_exists hx
  have hstep := mem_support_sequenceFin _ steps hsteps
  have hdone : ∀ i, i ∈ D.1 → steps i = .done none := fun i hi => by
    have := hstep i
    simp only [publicRoles, hi, ite_true] at this
    exact eq_of_mem_support_pure this
  have hwait : ∀ i, i ∉ D.1 → StopsOnAbort (steps i) := fun i hi => by
    have := hstep i
    simp only [publicRoles, hi, ite_false] at this
    exact stopsOnAbort_seedGen hash i _ this
  obtain ⟨i₀, hi₀⟩ := exists_honest D
  have hnot : ¬ ∀ i, i ∉ D.1 → (steps i).isDone := fun h => by
    obtain ⟨outbox, k, heq, -⟩ := hwait i₀ hi₀
    have := h i₀ hi₀
    rw [heq] at this
    exact this
  rw [show setupRounds = 2 + 1 from rfl, executeRounds] at hx
  simp only [hnot, ite_false] at hx
  obtain ⟨⟨state, steps', sent⟩, hround, hx⟩ := support_bind_exists hx
  obtain ⟨hstate, hsteps'⟩ := stepRound_counter D hD steps hwait hdone _ hround
  simp only at hstate hsteps'
  have hall : ∀ i, i ∉ D.1 → (steps' i).isDone := fun i _ => by
    rw [hsteps' i]
    trivial
  rw [executeRounds, ite_eq_left_of_eq_true _ _ (eq_true hall)] at hx
  rw [_root_.eq_of_mem_support_pure hx]
  exact ⟨hstate, fun i => by simp [hsteps' i, Step.output]⟩

/-- The vote round calls `counterNet` once. -/
theorem voteRound_counter (D : C.Coalition) (state : ℕ)
    (vote : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    ∀ x ∈ support (voteRound publicRoles D (counterNet (E := E) D) state vote), x.1 = state + 1 :=
        by
  intro x hx
  unfold voteRound at hx
  obtain ⟨honest, -, hx⟩ := support_bind_exists hx
  simp only [publicRoles, counterNet, pure_bind] at hx
  rw [_root_.eq_of_mem_support_pure hx]

/-- The counter adversary on the network, with a forger that makes no call. -/
abbrev counterAdversary (D : C.Coalition) : Adversary hs C E := ⟨counterNet D, fun _ => pure
    idleForgery⟩

/-- No operator holds a top tree after the seed generation. -/
theorem topHolder_seedState {σ : Type} (D : C.Coalition) (state : σ) (keys : C.Party → Option
    (Tsig.Keys C))
    (ok : Bool) : topHolder D (seedState D state keys ok) = none := by
  simp only [topHolder, seedState]
  split
  · split <;> simp_all
  · rfl

/-- The counter adversary gets two calls with `runLimit = 0`, the commit round and the seed vote. -/
theorem gameRun_counter [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (circuits : Circuits) (settings : Settings) (D : C.Coalition)
        (hD : D.1.Nonempty) :
    ∀ r ∈ support (gameRun publicRoles hash circuits settings D 0
        (treeProgram hash K circuits settings) (counterAdversary D) noMonitor),
      r.2.2.adversary = 2 := by
  intro r hr
  unfold gameRun at hr
  obtain ⟨st₀, h₀, hr⟩ := support_bind_exists hr
  have hst₀ : st₀ = 0 := _root_.eq_of_mem_support_pure h₀
  subst hst₀
  obtain ⟨⟨st₁, keys⟩, h₁, hr⟩ := support_bind_exists hr
  obtain ⟨hst₁, -⟩ := executePhase_seedGen_counter hash D hD _ h₁
  obtain ⟨⟨st₂, ok⟩, h₂, hr⟩ := support_bind_exists hr
  have hst₂ := voteRound_counter D st₁ _ _ h₂
  obtain ⟨⟨win, s⟩, h₃, hr⟩ := support_bind_exists hr
  simp only [treeRuns, signingPhase, topHolder_seedState, pure_bind, StateT.run_bind,
      StateT.run_get,
    StateT.run_pure] at h₃
  rw [_root_.eq_of_mem_support_pure hr]
  have hs := congrArg (fun y => y.2) (_root_.eq_of_mem_support_pure h₃)
  simp only at hs hst₁ hst₂
  rw [hs]
  simp only [seedState]
  omega

end ThresholdLeanXmss.Dkg
