module

public import ThresholdLeanXmssDkg.Proofs.SigningSide
public import ThresholdLeanXmssDkg.Proofs.Vote
public import ThresholdLeanXmssDkg.Proofs.Execution

/-!
# The vote round has no split

The outputs after `voteRound` have no split on each outcome, because an honest operator with no
output sends `abort` in `voteRound`. The calls of the vote round under `worldRoles` are at most
the calls of one round of the adversary, when no honest vote makes a counted call.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.Vote

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

attribute [local instance] Classical.propDecidable

/-- The outputs after the vote have no split, on each outcome of `voteRound`. -/
theorem voteRound_split {κ α : Type} {spec : OracleSpec κ} (Ro : Roles hs (OracleComp spec))
    (D : C.Coalition) (net : NetAdversary hs C E) (state : net.State)
    (outputs : C.Party → Option α) (vote : α → Option (OracleComp (unifSpec + hs) Seed)) :
    ∀ z ∈ support (voteRound Ro D net state fun i => (outputs i).bind vote),
      split D (committed z.2 outputs) = false := by
  intro z hz
  simp only [voteRound, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨honest, hhonest, sent, -, rfl⟩ := hz
  refine split_committed D honest sent.2 outputs fun i _ hnone => ?_
  have hi := mem_support_sequenceFin_oc _ honest hhonest i
  simp only [hnone, Option.bind_none, support_pure, Set.mem_singleton_iff] at hi
  exact hi

/-- The outputs after the vote have no split, on each outcome of `voteRound` under a stateful
answer of the oracles. -/
theorem voteRound_split_run {κ α σ : Type} {spec : OracleSpec κ} (Ro : Roles hs (OracleComp spec))
    (D : C.Coalition) (net : NetAdversary hs C E) (state : net.State)
    (outputs : C.Party → Option α) (vote : α → Option (OracleComp (unifSpec + hs) Seed))
    (impl : QueryImpl spec (StateT σ ProbComp)) (w : σ) :
    ∀ z ∈ support ((simulateQ impl (voteRound Ro D net state fun i => (outputs i).bind vote)).run
        w),
      split D (committed z.1.2 outputs) = false := fun z hz =>
  voteRound_split Ro D net state outputs vote z.1
    (mem_support_of_mem_support_simulateQ_run impl _ w hz)

/-- `voteRound_split_run` for a vote on each output. -/
theorem voteRound_split_run_map {κ α σ : Type} {spec : OracleSpec κ}
    (Ro : Roles hs (OracleComp spec)) (D : C.Coalition) (net : NetAdversary hs C E)
    (state : net.State) (outputs : C.Party → Option α) (vote : α → OracleComp (unifSpec + hs) Seed)
    (impl : QueryImpl spec (StateT σ ProbComp)) (w : σ) :
    ∀ z ∈ support ((simulateQ impl (voteRound Ro D net state fun i => (outputs i).map vote)).run
        w),
      split D (committed z.1.2 outputs) = false := by
  have h : (fun i => (outputs i).map vote) = fun i => (outputs i).bind fun a => some (vote a) :=
    funext fun i => by cases outputs i <;> rfl
  rw [h]
  exact voteRound_split_run Ro D net state outputs _ impl w

/-- A computation of the adversary under `worldRoles` makes the calls of `p` of its own calls. -/
theorem adversary_isQueryBoundP {β : Type} (p : (WorldSpec (RoSpec hs C)).Domain → Prop)
    (oa : OracleComp (LocalSpec hs C) β) (n : ℕ)
    (h : IsQueryBoundP oa (fun t => p (.inl (.inl t))) n) :
    IsQueryBoundP (worldRoles.adversary oa) p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have e : worldRoles.adversary (liftM (OracleSpec.query t) >>= k) =
        worldRoles.adversary (OracleComp.lift (OracleSpec.query t)) >>= fun u =>
          worldRoles.adversary (k u) := by
      simp only [worldRoles, ofLocal, counted, simulateQ_bind]
    rw [e, adversary_query]
    exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨h.1, fun u => ih u _ (h.2 u)⟩

/-- The vote round under `worldRoles` makes at most `step` calls of `p`, when each round of the
adversary makes at most `step` own calls of `p` and no honest vote on the free copy makes a call
of `p`. -/
theorem voteRound_isQueryBoundP (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (input : C.Party → Option (OracleComp (LocalSpec hs C) Seed))
    (p : (WorldSpec (RoSpec hs C)).Domain → Prop) (step : ℕ)
    (hround : ∀ state sent, IsQueryBoundP (net.round state sent) (fun t => p (.inl (.inl t))) step)
    (hhonest : ∀ j hashed, input j = some hashed → IsQueryBoundP (free hashed) p 0) :
    IsQueryBoundP (voteRound worldRoles D net state input) p step := by
  unfold voteRound
  refine (isQueryBoundP_bind (n := 0) ?_ fun _ _ =>
    (isQueryBoundP_bind (m := 0) (adversary_isQueryBoundP p _ _ (hround _ _)) fun r _ => by
      obtain ⟨_, _⟩ := r; trivial).mono (Nat.add_zero _).le).mono (Nat.zero_add _).le
  rw [← noCall_iff]
  refine noCall_sequenceFin _ _ fun j => ?_
  split
  · rename_i hashed hq
    split_ifs
    · exact noCall_pure _ _
    · rw [noCall_iff]
      have h := hhonest j hashed hq
      simp only [worldRoles, free, simulateQ_map, isQueryBoundP_map_iff] at h ⊢
      exact h
  · exact noCall_pure _ _

end ThresholdLeanXmssSecurity.Vote
