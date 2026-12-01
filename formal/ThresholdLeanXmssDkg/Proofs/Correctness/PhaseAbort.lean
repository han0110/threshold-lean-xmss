module

public import ThresholdLeanXmssDkg.Proofs.Correctness.Ceremony.Basics
public import ThresholdLeanXmssDkg.Proofs.Correctness.Route

/-!
# The abort of an honest operator before a round

`phase_dead_noOutput` states that an honest operator that aborts at once makes each honest operator
end a phase with no output, when each honest program starts with a round.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

section

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCorrectnessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
    (runLimit : ℕ)

/-! ## An abort before a round -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
theorem startsWithRound_failure {α : Type} :
    StartsWithRound (failure : PartyM (RoSpec hs C) C E RealSpec α) := by
  intro step hs
  rw [advance_run_failure, support_pure, Set.mem_singleton_iff] at hs
  exact Or.inl hs

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- The PRSS setup starts with a round, the exchange of its commitments. -/
theorem startsWithRound_prssSetup (i : C.Party) :
    StartsWithRound (prssSetup prims.hash i : PartyM (RoSpec hs C) C E RealSpec (PrssKeys C)) := by
  unfold prssSetup
  refine startsWithRound_localStep_bind _ _ fun own => ?_
  unfold prssSetupWith
  refine startsWithRound_bind _ _ ?_
  unfold commitRevealEcho
  exact startsWithRound_localStep_bind _ _ fun _ => startsWithRound_exchange_bind _ _

omit [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E] in
/-- A phase in which one honest operator is not alive and each honest program starts with a round
gives no honest output, for each adversary and each world. -/
theorem phase_dead_noOutput {α : Type} (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (fuel : ℕ) (st : net.State) (prog : C.Party → PartyM (RoSpec hs C) C E RealSpec α)
    (i₀ : C.Party) (hi₀ : i₀ ∉ D.1) (hdead : prog i₀ = failure)
    (hround : ∀ i, i ∉ D.1 → StartsWithRound (prog i)) (w : StreamState hs C)
    (z : (net.State × (C.Party → Option α)) × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (executePhase worldRoles D net fuel st prog)).run w)) :
    ∀ i, i ∉ D.1 → z.1.2 i = none := by
  unfold executePhase at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨a, ha, hz⟩ := hz
  have hsteps : ∀ k, k ∉ D.1 → a.1 k ∈ support (advance (prog k).run) := by
    intro k
    unfold startSteps at ha
    refine sequenceFin_streamWorld prims D
      (fun k v _ => k ∉ D.1 → v ∈ support (advance (prog k).run)) _
      (fun _ _ _ _ h _ => h) (fun k w' u hu hk => ?_) w a ha k
    simp only [hk, ↓reduceIte] at hu
    refine mem_support_advance_of_handler (streamWorld prims D) (prog k) w' u.1 ?_
    rw [StateT.run'_eq, support_map]
    exact ⟨u, hu, rfl⟩
  have h₀ : a.1 i₀ = .done none := by
    have h := hsteps i₀ hi₀
    rw [hdead, advance_run_failure, support_pure, Set.mem_singleton_iff] at h
    exact h
  let A : HybridAdversary (RoSpec hs C) C E PEmpty PEmpty := ⟨net, fun _ l => l.elim⟩
  have hA : executeRounds worldRoles D net fuel st a.1 =
      hybridExecuteRounds worldRoles D A noFunctionality fuel st a.1 :=
    (hybridExecuteRounds_real worldRoles D A noFunctionality fuel st a.1).symm
  rw [hA] at hz
  intro i hi
  exact executeRounds_cut_noOutput (streamWorld prims D) D A noFunctionality fuel st a.1 prog
    ⟨i₀, hi₀, h₀⟩ (fun j hj => Or.inr ⟨hround j hj, hsteps j hj⟩) a.2 z hz i (hsteps i hi)
    (hround i hi)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] [DecidableEq E] in
/-- The rest of a bottom tree at one operator starts with a round, the first exchange of the
second PRSS setup, or it aborts at once. -/
theorem startsWithRound_bottomTail (i : C.Party) (operator : OperatorState C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (x : HeadResult) :
    StartsWithRound (CheckTiming.bottomTail prims K circuits settings i operator b x) := by
  rcases hk : operator.keys with _ | keys
  · simp only [CheckTiming.bottomTail, hk]
    exact startsWithRound_failure
  · rcases ht : operator.top with _ | held
    · simp only [CheckTiming.bottomTail, hk, ht]
      exact startsWithRound_failure
    · obtain ⟨k, hk'⟩ :=
        CheckTiming.bottomTail_prssSetup prims K circuits settings i operator b keys held hk ht x
      rw [hk']
      exact startsWithRound_bind _ _ (startsWithRound_prssSetup prims i)

end ThresholdLeanXmssSecurity.DkgCorrectnessProof

end

end
