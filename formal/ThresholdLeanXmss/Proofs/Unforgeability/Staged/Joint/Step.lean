module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.Joint.World
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAligned

/-!
# One probe and one disclosure in the joint world

The left side is the first lane on the cache `merged`, which holds the entries at the true seeds.

The right side is the joint world, with the public cache and the private table of the bases.

The steps reuse the steps of the seed lane by the projection `run_reindex`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation
open LeanXmssStaged.CappedChain (JointIndex JointWorld jointTable liftSeed liftChain RightStart
  RightState)
open XmssSecurity.CappedChain (GlobalChainValueIndex)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## A correct guess before its reveal is a hit, at each index type

This part is `SeedLaneCouplingHit.lean` of the staged proof with `SI` replaced by a type `Index`.
-/

section Hit

variable {Index : Type} [Fintype Index] [DecidableEq Index]

/-- A guess of the true value of an index, before any reveal of that index. -/
def ProbeHitAt (table : Index → XmssSecurity.Digest) (trace : ActionTrace Index) : Prop :=
  ∃ pre i post, trace = pre ++ .chain (.probe i (table i)) :: post ∧
    ∀ v, ObservedAction.chain (.reveal i v) ∉ pre

open XmssSecurity.RevealProbeOracleSimulation XmssSecurity.AdaptiveRevealMonitor in
/-- A pending true value at an index with no reveal makes the monitor hit. -/
theorem runObserved_of_pendingAt (table : Index → XmssSecurity.Digest) (i : Index)
    (rest : XmssSecurity.RevealProbeOracleSimulation.ActionTrace Index) :
    ∀ st : State Index, st.revealed i = none → table i ∈ st.pending i →
      runObserved table st rest = true := by
  induction rest with
  | nil =>
      intro st _ hmem
      exact (tableHits_eq_true_iff st table).2 ⟨i, hmem⟩
  | cons a rest ih =>
      intro st hrev hmem
      cases a with
      | probe j t =>
          simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih st hrev hmem
          · refine ih _ hrev ?_
            by_cases hj : j = i
            · subst hj
              simp [State.addPending, hmem]
            · simp [State.addPending, Function.update_of_ne (Ne.symm hj), hmem]
      | reveal j v =>
          simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih st hrev hmem
          · split
            · rfl
            · rename_i hj hnot
              have hji : j ≠ i := by
                rintro rfl
                exact hnot hmem
              refine ih _ ?_ ?_
              · simp [State.install, Function.update_of_ne (Ne.symm hji), hrev]
              · simp [State.install, Function.update_of_ne (Ne.symm hji), hmem]

open XmssSecurity.RevealProbeOracleSimulation XmssSecurity.AdaptiveRevealMonitor in
/-- A prefix with no reveal of `i` keeps `i` with no reveal, or the monitor already hit. -/
theorem runObserved_prefixAt (table : Index → XmssSecurity.Digest) (i : Index)
    (pre : XmssSecurity.RevealProbeOracleSimulation.ActionTrace Index)
    (hpre : ∀ v, .reveal i v ∉ pre)
    (rest : XmssSecurity.RevealProbeOracleSimulation.ActionTrace Index) :
    ∀ st : State Index, st.revealed i = none →
      runObserved table st (pre ++ rest) = true ∨
        ∃ st' : State Index, st'.revealed i = none ∧
          runObserved table st (pre ++ rest) = runObserved table st' rest := by
  induction pre with
  | nil => exact fun st hrev => .inr ⟨st, hrev, rfl⟩
  | cons a pre ih =>
      intro st hrev
      have hpre' : ∀ v, .reveal i v ∉ pre := fun v hv => hpre v (List.mem_cons_of_mem _ hv)
      cases a with
      | probe j t =>
          simp only [List.cons_append, XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih hpre' st hrev
          · exact ih hpre' _ (by simpa [State.addPending] using hrev)
      | reveal j v =>
          have hji : j ≠ i := by
            rintro rfl
            exact hpre v (List.mem_cons_self ..)
          simp only [List.cons_append, XmssSecurity.RevealProbeOracleSimulation.runObserved]
          split
          · exact ih hpre' st hrev
          · split
            · exact .inl rfl
            · exact ih hpre' _ (by simp [State.install, Function.update_of_ne (Ne.symm hji), hrev])

/-- **A guess of the true value before its reveal is a hit of the eager experiment.** -/
theorem combinedHit_of_probeHitAt {table : Index → XmssSecurity.Digest}
    {trace : ActionTrace Index} (h : ProbeHitAt table trace) : CombinedHit table trace := by
  obtain ⟨pre, i, post, rfl, hpre⟩ := h
  refine .inr ?_
  have hchain : ActionTrace.chainActions (pre ++ .chain (.probe i (table i)) :: post) =
      ActionTrace.chainActions pre ++ .probe i (table i) :: ActionTrace.chainActions post := by
    simp [ActionTrace.chainActions]
  have hpre' : ∀ v, .reveal i v ∉ ActionTrace.chainActions pre := by
    intro v hv
    simp only [ActionTrace.chainActions, List.mem_filterMap] at hv
    obtain ⟨a, ha, hav⟩ := hv
    cases a with
    | encoding _ => simp at hav
    | chain b =>
        simp only [Option.some.injEq] at hav
        subst hav
        exact hpre v ha
  rw [hchain]
  rcases runObserved_prefixAt table i _ hpre' _
    XmssSecurity.AdaptiveRevealMonitor.State.empty rfl with htrue | ⟨st, hrev, heq⟩
  · exact htrue
  · rw [heq]
    simp only [XmssSecurity.RevealProbeOracleSimulation.runObserved, hrev]
    exact runObserved_of_pendingAt table i _ _ (by
      simpa [XmssSecurity.AdaptiveRevealMonitor.State.addPending] using hrev) (by
      simp [XmssSecurity.AdaptiveRevealMonitor.State.addPending])

end Hit

/-! ## The steps of the joint world at the level of the caches

The first lane is the random oracle on its cache, and the joint world has a seed only from a reveal.

The steps reuse `publicHash_step`, `derivedHash_step` and `signerImpl_step` of the seed lane. -/

section Steps

variable (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
  (chain : GlobalChainValueIndex → XmssSecurity.Digest) (t : SeedTable)

/-- A program of the seed world in the joint world runs on the seed half of the joint table. -/
theorem run_liftSeed {α : Type} (computation : OracleComp (World SI) α) :
    (simulateQ (eagerTraceImpl (jointTable chain t)) (liftSeed computation)).run =
      (fun r => (r.1, r.2.map (ObservedAction.reindex Sum.inr))) <$>
        (simulateQ (eagerTraceImpl t) computation).run :=
  run_reindex Sum.inr (jointTable chain t) computation

/-- **The probe.** An own hash call at a base input, before the reveal of the seed of its index.

The joint world makes one guess of the seed, then reads the public cache. -/
def jointProbe (b : BaseKey) (d : Digest) (h : SimHash) :
    OracleComp JointWorld (HashOutput × SimHash) :=
  liftSeed (probeQuery (seedIndex b.2.1 b.2.2.1) (seedBits d) >>= fun _ =>
    (publicHash (b.input d)).run h)

/-- The run of the probe is one guess, then the run of the public cache. -/
theorem jointProbe_run (b : BaseKey) (d : Digest) :
    (simulateQ (eagerTraceImpl (jointTable chain t)) (jointProbe b d h)).run =
      (fun r => (r.1, ObservedAction.chain (.probe (Sum.inr (seedIndex b.2.1 b.2.2.1))
          (seedBits d)) :: r.2.map (ObservedAction.reindex Sum.inr))) <$>
        (simulateQ (eagerTraceImpl t) ((publicHash (b.input d)).run h)).run := by
  unfold jointProbe
  rw [run_liftSeed, simulateQ_bind, WriterT.run_bind']
  simp [probeQuery, eagerTraceImpl, eagerImpl, traceFragment, WriterT.run_tell,
    ObservedAction.reindex, Prod.map]

/-- **The probe with a wrong seed has the reply of the first lane.**

The caches stay aligned, and the trace of the joint world is the one guess. -/
theorem jointProbe_step (b : BaseKey) (d : Digest) (hwrong : d ≠ k.seed b.2.1 b.2.2.1) :
    RelTriple ((XmssSecurity.HashSpec.randomOracle (b.input d)).run (merged k p w h))
      ((simulateQ (eagerTraceImpl (jointTable chain t)) (jointProbe b d h)).run)
      (fun x y => x.1 = y.1.1 ∧ x.2 = merged k p w y.1.2 ∧
        y.2 = [.chain (.probe (Sum.inr (seedIndex b.2.1 b.2.2.1)) (seedBits d))]) := by
  obtain ⟨W, hW, hR⟩ := publicHash_step k p w h t (b.input d) fun h' => by
    rw [merged_base k p w h' (commitmentParts_input b d) (baseParts_input b d)]
    exact ite_eq_right_of_eq_false _ _ (eq_false hwrong)
  rw [jointProbe_run, hW, hR, Functor.map_map]
  exact relTriple_map_same W _ _ _ fun z => ⟨rfl, rfl, rfl⟩

/-- **The probe with the true seed is the named bad event**, a hit of the joint experiment.

The hit is after each earlier trace with no reveal of the index and before each later trace. -/
theorem jointProbe_hit (hseed : ∀ l e, k.seed l e = ofDigestLanes (t (seedIndex l e)))
    (b : BaseKey) (pre post : ActionTrace JointIndex)
    (hpre : ∀ v, ObservedAction.chain (.reveal (Sum.inr (seedIndex b.2.1 b.2.2.1)) v) ∉ pre) :
    CombinedHit (jointTable chain t)
      (pre ++ ObservedAction.chain (.probe (Sum.inr (seedIndex b.2.1 b.2.2.1))
        (seedBits (k.seed b.2.1 b.2.2.1))) :: post) := by
  refine combinedHit_of_probeHitAt ⟨pre, Sum.inr (seedIndex b.2.1 b.2.2.1), post, ?_, hpre⟩
  rw [hseed, seedBits_ofDigestLanes]
  rfl

/-- **The own hash call with the true seed after its reveal**, the reverse order of the pair.

The joint world reads the private table and makes no action. -/
theorem jointKnown_step (b : BaseKey) :
    RelTriple
      ((XmssSecurity.HashSpec.randomOracle (b.input (k.seed b.2.1 b.2.2.1))).run (merged k p w h))
      ((simulateQ (eagerTraceImpl (jointTable chain t)) (liftSeed ((derivedHash b).run h))).run)
      (fun x y => x.1 = y.1.1 ∧ x.2 = merged k p w y.1.2 ∧ y.2 = []) := by
  obtain ⟨W, hW, hR⟩ := derivedHash_step k p w h t b
  rw [run_liftSeed, hW, hR, Functor.map_map]
  exact relTriple_map_same W _ _ _ fun z => ⟨rfl, rfl, rfl⟩

open Classical in
/-- **The search of the signer in the joint world has the law of the first lane.**

The first lane runs the honest computation on its cache with the true seeds. -/
theorem jointSigner_step {β : Type} (oa : OracleComp XmssSecurity.HashSpec β)
    (hoa : IsQueryBoundP oa (StrayInput k) 0) :
    RelTriple ((simulateQ XmssSecurity.HashSpec.randomOracle oa).run (merged k p w h))
      -- The joint world runs the honest computation with the private table.
      ((simulateQ (eagerTraceImpl (jointTable chain t))
        (liftSeed ((simulateQ signerImpl oa).run h))).run)
      -- The joint world makes no action.
      (fun x y => x.1 = y.1.1 ∧ x.2 = merged k p w y.1.2 ∧ y.2 = []) := by
  induction oa using OracleComp.inductionOn generalizing h with
  | pure x =>
      rw [run_liftSeed]
      simp
  | query_bind x cont ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      obtain ⟨W, hW, hR⟩ := signerImpl_step k p w h t x (by simpa using hoa.1)
      rw [run_liftSeed]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [hR, WriterT.run_bind', hW]
      simp only [bind_map_left, map_bind, Functor.map_map, List.nil_append]
      refine relTriple_bind (relTriple_refl W) fun z z' hz => ?_
      cases hz
      have hnext := ih z.1 z.2 (by simpa using hoa.2 z.1)
      rw [run_liftSeed] at hnext
      exact hnext

/-- **The disclosure.** The reveal of the joint world gives the seed of the first lane. -/
theorem jointReveal_run (i : SI) :
    (simulateQ (eagerTraceImpl (jointTable chain t))
      (revealQuery (Sum.inr i : JointIndex))).run =
      pure (t i, [ObservedAction.chain (.reveal (Sum.inr i) (t i))]) := by
  simp [revealQuery, eagerTraceImpl, eagerImpl, traceFragment, WriterT.run_tell, jointTable]
  rfl

/-- The seed of the reply to `opening` is the reveal of the joint table. -/
theorem jointOpening_seed (hseed : ∀ l e, k.seed l e = ofDigestLanes (t (seedIndex l e)))
    (e : UInt32) :
    k.seed .bottom e = ofDigestLanes (jointTable chain t (Sum.inr (seedIndex .bottom e))) :=
  hseed .bottom e

end Steps

/-! ## The pair: a probe, then the disclosure -/

section Pair

variable (k : IdealKey) (p : PublicParam) (w : Option Words) (h : SimHash)
  (chain : GlobalChainValueIndex → XmssSecurity.Digest) (t : SeedTable)

/-- The pair in the first lane, at the level of its cache.

It is the own hash call at a base input, then the search of `opening` and the seed of the key. -/
def leftPair {β : Type} (b : BaseKey) (d : Digest) (search : OracleComp XmssSecurity.HashSpec β)
    (e : UInt32) (cache : Cache) : ProbComp ((HashOutput × β × Digest) × Cache) := do
  let a ← (XmssSecurity.HashSpec.randomOracle (b.input d)).run cache
  let s ← (simulateQ XmssSecurity.HashSpec.randomOracle search).run a.2
  pure ((a.1, s.1, k.seed .bottom e), s.2)

/-- The pair in the joint world. It is one guess and the public cache.

Then come the search on the private table and the reveal of the seed. -/
def jointPair {β : Type} (b : BaseKey) (d : Digest) (search : OracleComp XmssSecurity.HashSpec β)
    (e : UInt32) (h : SimHash) : OracleComp JointWorld ((HashOutput × β × Digest) × SimHash) := do
  let a ← jointProbe b d h
  let s ← liftSeed ((simulateQ signerImpl search).run a.2)
  let v ← revealQuery (Sum.inr (seedIndex .bottom e) : JointIndex)
  pure ((a.1, s.1, ofDigestLanes v), s.2)

open Classical in
/-- **The pair couples, or the joint world has a hit.**

With the true seed the joint trace has a hit, and with a wrong seed the good case of the post holds.
-/
theorem jointPair_couples {β : Type}
    (hseed : ∀ l e, k.seed l e = ofDigestLanes (t (seedIndex l e)))
    (b : BaseKey) (d : Digest) (search : OracleComp XmssSecurity.HashSpec β)
    (hsearch : IsQueryBoundP search (StrayInput k) 0) (e : UInt32) :
    RelTriple (leftPair k b d search e (merged k p w h))
      ((simulateQ (eagerTraceImpl (jointTable chain t)) (jointPair b d search e h)).run)
      (fun x y => CombinedHit (jointTable chain t) y.2 ∨
        -- The two replies and the seed of the disclosure are equal.
        --
        -- The caches are aligned, and the joint trace has one hazard.
        (x.1 = y.1.1 ∧ x.2 = merged k p w y.1.2 ∧ hazardCount y.2 = 1)) := by
  by_cases hd : d = k.seed b.2.1 b.2.2.1
  · -- The probe has the true seed. Each run of the joint world has the hit.
    subst hd
    refine relTriple_post_mono (relTriple_prod (P := fun _ => True)
      (Q := fun y => CombinedHit (jointTable chain t) y.2) (fun _ _ => trivial) ?_)
      fun _ _ hy => Or.inl hy.2
    intro y hy
    unfold jointPair at hy
    rw [simulateQ_bind, WriterT.run_bind', jointProbe_run] at hy
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨_, ⟨a, -, rfl⟩, rest, -, rfl⟩ := hy
    exact jointProbe_hit k chain t hseed b [] _ (by simp)
  · unfold leftPair jointPair
    rw [simulateQ_bind, WriterT.run_bind']
    refine relTriple_bind (jointProbe_step k p w h chain t b d hd) ?_
    rintro ⟨reply₀, cache₀⟩ ⟨⟨reply, h'⟩, trace⟩ ⟨hreply, hcache, htrace⟩
    simp only at hreply hcache htrace
    subst hreply hcache htrace
    simp only [simulateQ_bind, WriterT.run_bind', map_bind]
    refine relTriple_bind (jointSigner_step k p w h' chain t search hsearch) ?_
    rintro ⟨found₀, cache₁⟩ ⟨⟨found, h''⟩, trace'⟩ ⟨hfound, hcache', htrace'⟩
    simp only at hfound hcache' htrace'
    subst hfound hcache' htrace'
    rw [jointReveal_run]
    simp only [simulateQ_pure, WriterT.run_pure', map_pure]
    refine relTriple_pure_pure (Or.inr ⟨?_, rfl, ?_⟩)
    · rw [hseed]
      rfl
    · rfl

end Pair

/-! ## The fuel of the two steps -/

/-- The probe costs one hazard. -/
theorem jointProbe_fuel (b : BaseKey) (d : Digest) (h : SimHash) :
    IsQueryBoundP (jointProbe b d h) IsHazardQuery 1 := by
  refine isQueryBoundP_reindex _ _ _ ?_
  simp only [probeQuery]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr Nat.one_pos, fun _ => ?_⟩
  simp only [IsHazardQuery, ↓reduceIte, Nat.sub_self]
  exact noGuess_publicHash _ _

/-- **The pair costs one hazard of the shared fuel.** The search and the reveal cost none. -/
theorem jointPair_fuel {β : Type} (b : BaseKey) (d : Digest)
    (search : OracleComp XmssSecurity.HashSpec β) (e : UInt32) (h : SimHash) :
    IsQueryBoundP (jointPair b d search e h) IsHazardQuery 1 := by
  unfold jointPair
  refine (isQueryBoundP_bind (n := 1) (m := 0) (jointProbe_fuel b d h) fun a _ => ?_).mono
    (by omega)
  refine isQueryBoundP_bind_zero _ _
    (isQueryBoundP_reindex _ _ _ (noGuess_signerImpl search a.2)) fun s => ?_
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  rw [revealQuery, OracleComp.isQueryBoundP_query_iff]
  simp [IsHazardQuery]

end LeanXmssStaged
