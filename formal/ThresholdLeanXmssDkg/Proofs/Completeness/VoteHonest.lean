module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check
public import ThresholdLeanXmssDkg.Proofs.SeedGen.SeedGen
public import ThresholdLeanXmssDkg.Proofs.Vote

/-!
# The vote of an honest run

With no corrupt operator and the honest adversary, `voteRound` is the local computation
`localVote` on the free copy (`voteRound_honestNet`).
`run'_localVote_const` is the vote on one computation of `H` at each operator.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgCompletenessProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- The vote of one honest operator on its hashed result. -/
def voteMessage : Option (OracleComp (unifSpec + hs) Seed) → OracleComp (unifSpec + hs) (Msg E)
  | some hashed => (fun h => Msg.hashes [h]) <$> hashed
  | none => pure Msg.abort

/-- The vote round with no corrupt operator and the honest adversary, as a local computation. -/
def localVote (input : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    OracleComp (unifSpec + hs) Bool :=
  (fun honest : C.Party → Msg E => decision (fun j => some (honest j))) <$>
    OverPermutation.sequenceFin fun j => voteMessage (input j)

/-- The vote round with no corrupt operator and the honest adversary is `localVote` on the free
copy. -/
theorem voteRound_honestNet (state : (honestNet (hs := hs) (C := C) (E := E)).State)
    (input : C.Party → Option (OracleComp (unifSpec + hs) Seed)) :
    voteRound worldRoles noCoalition honestNet state input =
      (fun ok => (state, ok)) <$> free (localVote (E := E) input) := by
  unfold voteRound localVote
  simp only [noCoalition_val, Finset.notMem_empty, ite_false, worldRoles_honest, honestNet_round,
    false_and]
  erw [worldRoles_adversary_pure]
  have hfree : free (hs := hs) ((fun honest : C.Party → Msg E => decision fun j => some (honest j))
      <$> OverPermutation.sequenceFin fun j => voteMessage (input j)) =
      (fun honest : C.Party → Msg E => decision fun j => some (honest j)) <$>
        OverPermutation.sequenceFin fun j => free (voteMessage (input j)) := by
    rw [free, simulateQ_map, ← free, free_sequenceFin]
  rw [hfree]
  cases state
  simp only [pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
  congr 2
  funext j
  cases input j <;> simp [voteMessage, map_eq_bind_pure_comp]

/-- The decision on one vote at each operator. -/
theorem decision_const (v : Msg E) :
    decision (fun _ : C.Party => some v) = decide (v ≠ Msg.abort) := by
  have j : C.Party := ⟨0, by have := C.one_le_t; unfold Committee.n; omega⟩
  unfold decision
  refine decide_eq_decide.2 ⟨fun ⟨w, hw, hall⟩ => ?_, fun hv => ⟨v, hv, fun _ => rfl⟩⟩
  rw [Option.some.inj (hall j)]
  exact hw

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- `sameRun_sequenceFin_const` for each positive count. -/
theorem sameRun_sequenceFin_const_pos (prims : Primitives hs C) {β : Type}
    (oa : OracleComp (RoSpec hs C) β) :
    ∀ {n : ℕ}, 0 < n → SameRun prims
      (OverPermutation.sequenceFin fun _ : Fin n => liftComp oa (LocalSpec hs C))
      (liftComp oa (LocalSpec hs C) >>= fun b => pure fun _ => b)
  | n + 1, _ => sameRun_sequenceFin_const prims oa n

/-- The vote on one computation `x` of `H` at each operator, followed by a continuation `k`.
The output is the output of `k` on `x.isSome`, from each cache. -/
theorem run'_localVote_const (prims : Primitives hs C) (x : Option (OracleComp (RoSpec hs C) Seed))
    {α : Type} (k : Bool → OracleComp (LocalSpec hs C) α) (s : hs.QueryCache) :
    (simulateQ prims.localAnswer (localVote (E := E)
        (fun _ : C.Party => x.map fun oa => liftComp oa (LocalSpec hs C)) >>= k)).run' s =ᵈ
      (simulateQ prims.localAnswer (k x.isSome)).run' s := by
  have hn : 0 < C.n := by have := C.one_le_t; unfold Committee.n; omega
  cases x with
  | none =>
    simp only [Option.map_none, localVote, voteMessage, sequenceFin_pure, map_pure, pure_bind,
      decision_const, ne_eq, not_true_eq_false, decide_false, Option.isSome_none]
    exact .rfl
  | some oa =>
    have hmsg : (fun _ : C.Party => voteMessage (E := E) (some (liftComp oa (LocalSpec hs C)))) =
        fun _ => liftComp ((fun h => Msg.hashes [h]) <$> oa) (LocalSpec hs C) := by
      funext j
      simp [voteMessage]
    have hsame := (sameRun_sequenceFin_const_pos prims
      ((fun h => Msg.hashes (E := E) [h]) <$> oa) hn).bind
        fun honest => SameRun.refl prims (k (decision fun j => some (honest j)))
    have h := (hsame s).map Prod.fst
    simp only [bind_assoc, pure_bind] at h
    rw [StateT.run'_eq, StateT.run'_eq]
    simp only [Option.map_some, localVote, hmsg, bind_map_left]
    refine h.trans ?_
    simp only [decision_const, ne_eq, Option.isSome_some, liftComp_map, bind_map_left,
      reduceCtorEq, not_false_eq_true, decide_true]
    rw [← StateT.run'_eq, ← StateT.run'_eq]
    exact evalDist_run'_prepend prims _ _ s

end ThresholdLeanXmssSecurity.DkgCompletenessProof
