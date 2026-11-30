module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAlignedAdversary

/-!
# Proofs: the coupling of the real run with the simulator

Key generation aligns the states (`keyGenAligned : KeyGenAligned`). With `adversaryAligned : AdversaryAligned` this gives `simCoupling`, and then
`hiddenGuessBound` and `seedLaneBound` with no hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## Key generation -/

theorem strayInput_not_genuine (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) (hside : GenuinePayload key address payload) :
    ¬ StrayInput key (Hash.Keccak.lanesBytes (thInput publicParam address payload)) := by
  rintro (⟨p, e, seed, h⟩ | ⟨k, seed, h, hne⟩)
  · exact commitmentInput_ne_thInput p publicParam e seed address payload h.symm
  · obtain ⟨p', l, e, suffix⟩ := k
    obtain ⟨-, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
    obtain ⟨suffix', hsuffix⟩ := hside l e haddress
    subst haddress
    obtain ⟨hseed, -⟩ := Array.append_inj (hsuffix.symm.trans hpayload)
      (by simp [Hash.Keccak.Lanes2.toArray])
    refine hne ?_
    cases hs : key.seed l e
    cases seed
    rw [hs] at hseed
    simpa [Hash.Keccak.Lanes2.toArray] using hseed.symm

open Classical in
theorem noStray_keyGen (k : IdealKey) :
    IsQueryBoundP (keyGenBeforeCommitments k) (StrayInput k) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_keyGenFrom _ strayInput_not_genuine k _) fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      genuineCalls_chainEnds _ strayInput_not_genuine k _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem simulateQ_signerImpl_keyGen (k k' : IdealKey) (hstart : k'.start = k.start)
    (hparam : k'.publicParam = k.publicParam) :
    simulateQ signerImpl (keyGenBeforeCommitments k') =
      simulateQ signerImpl (keyGenBeforeCommitments k) := by
  have hpure := fun {β : Type} (b : β) => simulateQ_pure (r := SimM SimHash) signerImpl b
  have hbind := fun {β γ : Type} (x : OracleComp XmssSecurity.HashSpec β)
    (f : β → OracleComp XmssSecurity.HashSpec γ) => simulateQ_bind signerImpl x f
  simp only [keyGenBeforeCommitments, simulateQ_bind, simulateQ_pure,
    keyGenFrom_map_monad (fun oa => simulateQ signerImpl oa) hpure hbind,
    prf_map_monad (fun oa => simulateQ signerImpl oa) hpure,
    HashSig.ofFnInOrder_map_monad (fun oa => simulateQ signerImpl oa) hpure hbind,
    chainEnds_map_monad (fun oa => simulateQ signerImpl oa) hpure hbind,
    prf_signerHash k k' hstart hparam]

theorem merged_planted_apply (k : IdealKey) (p p' : PublicParam) (h : SimHash) (words : Words)
    (x : HashInput) :
    HashSig.cacheFin (merged k p' none h) (commitmentInputs p k) words x =
      merged k p (some words) h x := by
  by_cases hx : ∃ i, x = commitmentInputs p k i
  · obtain ⟨i, rfl⟩ := hx
    rw [HashSig.cacheFin_apply _ _ (commitmentInputs_injective p k), commitmentInputs,
      merged_commitment _ _ _ _ (commitmentParts_commitmentInput _ _ _)]
    simp
  · rw [HashSig.cacheFin_apply_of_not_mem _ _ _ _ fun i h => hx ⟨i, h⟩]
    delta merged
    conv_lhs => rw [toFn_mk_apply]
    conv_rhs => rw [toFn_mk_apply]
    generalize hcp : commitmentParts x = cp
    rcases cp with _ | ⟨q, e, d⟩
    · rfl
    · have hxc := commitmentParts_spec hcp
      by_cases hq : q = p ∧ d = k.seed .bottom e
      · obtain ⟨rfl, rfl⟩ := hq
        exact absurd ⟨e.toFin, by simp [hxc, commitmentInputs]⟩ hx
      · simp only [hq, ↓reduceIte]
        split_ifs <;> rfl

theorem merged_planted (k : IdealKey) (p p' : PublicParam) (h : SimHash) (words : Words) :
    HashSig.cacheFin (merged k p' none h) (commitmentInputs p k) words =
      merged k p (some words) h :=
  QueryCache.ext (merged_planted_apply k p p' h words)

theorem merged_none_empty (k : IdealKey) (p : PublicParam) :
    merged k p none ⟨∅, fun _ => none⟩ = ∅ := by
  refine QueryCache.ext fun x => ?_
  delta merged
  rw [toFn_mk_apply]
  generalize commitmentParts x = cp
  generalize baseParts x = bp
  rcases cp with _ | ⟨q, e, d⟩
  · rcases bp with _ | ⟨b, d⟩
    · rfl
    · simp only
      split_ifs <;> rfl
  · simp only
    split_ifs <;> rfl


theorem eT_liftProbComp_bind {β γ : Type} (t : SeedTable) (c : ProbComp β)
    (f : β → OracleComp (World SI) γ) :
    (simulateQ (eagerTraceImpl t) (liftProbComp c >>= f)).run =
      c >>= fun x => (simulateQ (eagerTraceImpl t) (f x)).run := by
  rw [simulateQ_bind, WriterT.run_bind']
  erw [simulate_eagerTrace_liftProbComp]
  simp only [bind_map_left, List.nil_append]
  exact bind_congr fun a => id_map _

theorem eT_bind {β γ : Type} (t : SeedTable) (x : OracleComp (World SI) β)
    (f : β → OracleComp (World SI) γ) :
    (simulateQ (eagerTraceImpl t) (x >>= f)).run = (simulateQ (eagerTraceImpl t) x).run >>=
      fun a => (fun b => (b.1, a.2 ++ b.2)) <$> (simulateQ (eagerTraceImpl t) (f a.1)).run := by
  rw [simulateQ_bind, WriterT.run_bind']
  rfl

theorem relTriple_swap3 {A B C γ : Type} (a : ProbComp A) (b : ProbComp B) (c : ProbComp C)
    (f : A → B → C → ProbComp γ) :
    RelTriple (a >>= fun x => b >>= fun y => c >>= fun z => f x y z)
      (c >>= fun z => a >>= fun x => b >>= fun y => f x y z) (EqRel γ) :=
  relTriple_trans_eqRel_left (relTriple_bind (ob := a)
    (fb := fun x => c >>= fun z => b >>= fun y => f x y z) (relTriple_refl a) fun x x' h => by
      cases h
      exact relTriple_bind_bind_swap_eqRel) relTriple_bind_bind_swap_eqRel

/-- **Key generation aligns the states.** -/
theorem keyGenAligned : KeyGenAligned := by
  refine relTriple_of_evalDistEq_left plantedCommitments ?_
  unfold plantedKeyGen sampleIdealKey
  simp only [bind_assoc, pure_bind]
  refine relTriple_trans_eqRel_left (relTriple_swap3 _ _ _ _) ?_
  unfold eagerExperiment simKeyGen
  refine relTriple_bind (relTriple_refl _) fun S t h => ?_
  cases h
  simp only [eT_liftProbComp_bind, bind_assoc]
  refine relTriple_bind (relTriple_refl _) fun P P' h => ?_
  cases h
  refine relTriple_bind (relTriple_refl _) fun st st' h => ?_
  cases h
  set key : IdealKey := ⟨ofDigestLanes P,
    fun layer e j => HashSig.ofOutputLanes (st (Layer.isTop layer, e.toFin, j)),
    fun layer e => ofDigestLanes (S (Layer.isTop layer, e.toFin))⟩
  rw [run_romImpl_liftM]
  erw [simulateQ_signerImpl_keyGen key (zeroSeedKey P st) rfl rfl]
  rw [eT_bind]
  have h2 := honestStepAligned key key.publicParam none ⟨∅, fun _ => none⟩ S _ (noStray_keyGen key)
  rw [merged_none_empty] at h2
  have hnil : ∀ z ∈ support (simulateQ (eagerTraceImpl S) ((simulateQ signerImpl
      (keyGenBeforeCommitments key)).run ⟨∅, fun _ => none⟩)).run, z.2 = [] := by
    intro z hz
    have hmem := (Set.ext_iff.mp (support_eq_of_evalDistEq h2) _).2
      (by rw [support_map]; exact ⟨z, hz, rfl⟩)
    rw [support_map] at hmem
    obtain ⟨_, -, he⟩ := hmem
    exact (congrArg Prod.snd he).symm
  have hreal := h2.map Prod.fst
  simp only [Functor.map_map, id_map'] at hreal
  refine relTriple_of_evalDistEq_left (EvalDistEq.bind_left hreal _) ?_
  rw [bind_map_left, bind_assoc]
  refine relTriple_bind (relTriple_refl_of_mem_support _ (R := fun z z' => z = z' ∧ z.2 = [])
    fun z hz => ⟨rfl, hnil z hz⟩) ?_
  rintro z _ ⟨rfl, hz⟩
  simp only [eT_liftProbComp_bind, simulateQ_pure, WriterT.run_pure', map_bind, map_pure,
    bind_assoc, pure_bind]
  refine relTriple_bind (relTriple_refl _) fun w w' h => ?_
  cases h
  refine relTriple_pure_pure ⟨show z.2 ++ _ = [] by rw [hz]; rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, ?_, fun i => by simp, fun e => by simp [Opened],
    fun b => by simp [TreeGiven], ?_⟩
  · dsimp only
    exact merged_planted key z.1.1.1.publicParam key.publicParam z.1.2 w
  rintro ⟨before, input, output, after, h, -⟩
  simp at h


/-! ## The end theorems -/

/-- **The coupling of the real run with the simulator.** -/
theorem simCoupling : SimCoupling := simCoupling_of keyGenAligned adversaryAligned

/-- **A hidden guess costs `q / 2^128`.** -/
theorem hiddenGuessBound : HiddenGuessBound := hiddenGuessBound_of_simCoupling simCoupling

/-- **The lane of the seeds costs `(2q + 2) / 2^128`.** -/
theorem seedLaneBound : SeedLaneBound := seedLaneBound_of_hiddenGuessBound hiddenGuessBound

end LeanXmssStaged

end
