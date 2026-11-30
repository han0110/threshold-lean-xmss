module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneAlignedState

/-!
# Proofs: one hash call of the adversary

A hash call of the adversary keeps `Aligned`, or the simulator makes a correct guess before its
reveal.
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

/-! ## The adversary -/

/-- The relation after one step of the adversary. -/
def StepPost {β : Type} (k : IdealKey) (pk : PublicKeyA) (t : SeedTable) (ev : List Event)
    (a : ActionTrace SI) (z : ((β × StateE) × List Event) × Cache)
    (y : ((β × SimState) × List Event) × ActionTrace SI) : Prop :=
  ProbeHit t (a ++ y.2) ∨ (z.1.1.1 = y.1.1.1 ∧ z.1.2 = y.1.2 ∧
    Aligned k pk t z.1.1.2 z.2 y.1.1.2 (ev ++ z.1.2) (a ++ y.2))

/-- A hash input at a hidden seed, after the events `ev`. -/
def HiddenAt (k : IdealKey) (pk : PublicKeyA) (ev : List Event) (x : HashInput) : Prop :=
  (∃ e : UInt32, x = commitmentInput pk.publicKey.publicParam e (k.seed .bottom e) ∧
      ¬ Opened ev e) ∨
    (∃ (e : UInt32) (suffix : Array UInt64),
      x = baseInput k.publicParam .bottom e (k.seed .bottom e) suffix ∧ ¬ Opened ev e) ∨
    (∃ (b : Fin (2 ^ LAYER_HEIGHT)) (suffix : Array UInt64),
      x = baseInput pk.publicKey.publicParam .top (UInt32.ofNat b.val)
        (k.seed .top (UInt32.ofNat b.val)) suffix ∧ ¬ TreeGiven ev b)

/-- A hidden guess after one more event is an earlier one, or the event is a hash call at a hidden
seed. -/
theorem hiddenGuess_append {k : IdealKey} {pk : PublicKeyA} {ev : List Event} {e : Event}
    (h : HiddenGuess k pk (ev ++ [e])) :
    HiddenGuess k pk ev ∨ ∃ x r, e = .hash x r ∧ HiddenAt k pk ev x := by
  obtain ⟨before, input, output, after, htrace, hcond⟩ := h
  rcases List.eq_nil_or_concat after with rfl | ⟨L, b, rfl⟩
  · obtain ⟨rfl, he⟩ := List.append_inj' htrace rfl
    exact .inr ⟨input, output, by simpa using he, hcond⟩
  · have htrace : ev ++ [e] = (before ++ Event.hash input output :: L) ++ [b] := by
      simpa using htrace
    exact .inl ⟨before, input, output, L, (List.append_inj' htrace rfl).1, hcond⟩

open Classical in
/-- A hash call at no hidden seed keeps the alignment. -/
theorem aligned_hash {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE} {c : Cache}
    {s : SimState} {ev : List Event} {a : ActionTrace SI} (hal : Aligned k pk t st c s ev a)
    (x : HashInput) (r : HashOutput) (h' : SimHash) (pre : ActionTrace SI)
    (hpre : ∀ i v, ObservedAction.chain (.reveal i v) ∉ pre) (hx : ¬ HiddenAt k pk ev x) :
    Aligned k pk t st (merged k pk.publicKey.publicParam (some s.words) h') { s with hash := h' }
      (ev ++ [Event.hash x r]) (a ++ pre) := by
  obtain ⟨hpk, hst, hstart, hparam, hseed, -, hrev, hopen, htree, hng⟩ := hal
  refine ⟨hpk, hst, hstart, hparam, hseed, rfl, fun i => ?_, fun e => ?_, fun b => ?_,
    fun h => ?_⟩
  · have hiff : (∃ v, ObservedAction.chain (.reveal i v) ∈ a ++ pre) ↔
        ∃ v, ObservedAction.chain (.reveal i v) ∈ a := by
      simp only [List.mem_append, hpre, or_false]
    exact (hrev i).trans (if_congr hiff.symm rfl rfl)
  · exact (hopen e).trans (by simp [Opened])
  · exact (htree b).trans (by simp [TreeGiven])
  · rcases hiddenGuess_append h with h | ⟨x', r', he, hat⟩
    · exact hng h
    · cases he
      exact hx hat

theorem relTriple_map_same {γ δ ε : Type} (W : ProbComp γ) (f : γ → δ) (g : γ → ε)
    (P : δ → ε → Prop) (h : ∀ z, P (f z) (g z)) : RelTriple (f <$> W) (g <$> W) P :=
  relTriple_map (relTriple_refl_of_mem_support W fun z _ => h z)

theorem onHash_eT {β : Type} (t : SeedTable) (step : SimM SimHash β) (s : SimState) :
    (simulateQ (eagerTraceImpl t) ((onHash step).run s)).run =
      (fun w => ((w.1.1, { s with hash := w.1.2 }), w.2)) <$>
        (simulateQ (eagerTraceImpl t) (step.run s.hash)).run := by
  show (simulateQ (eagerTraceImpl t)
    (step.run s.hash >>= fun r => pure (r.1, { s with hash := r.2 }))).run = _
  simp

theorem real_hash (st : StateE) (c : Cache) (x : HashInput) :
    (simulateQ XmssSecurity.HashSpec.romImpl
      (((tracedImpl (.inl (.inr x))).run st).run)).run c =
    (fun p => (((p.1, st), [Event.hash x p.1]), p.2)) <$>
      (XmssSecurity.HashSpec.randomOracle x).run c := by
  simp [tracedImpl]

theorem namedHash_eT_none (t : SeedTable) (x : HashInput) (i : SI) (d : Digest)
    (known : SimM SimState HashOutput) (s : SimState) (hv : s.revealed i = none) :
    (simulateQ (eagerTraceImpl t) ((namedHash x i d known).run s)).run =
      (fun w => (w.1, [ObservedAction.chain (.probe i (seedBits d))] ++ w.2)) <$>
        (simulateQ (eagerTraceImpl t) ((onHash (publicHash x)).run s)).run := by
  simp [namedHash, hv, guessAt, probeQuery]
  erw [eagerTraceImpl_run]
  simp [eagerImpl, traceFragment]

theorem namedHash_run_some (x : HashInput) (i : SI) (d : Digest)
    (known : SimM SimState HashOutput) (s : SimState) (v : BitVec 128)
    (hv : s.revealed i = some v) :
    (namedHash x i d known).run s =
      if ofDigestLanes v = d then known.run s else (onHash (publicHash x)).run s := by
  simp [namedHash, hv]
  split_ifs <;> rfl


theorem commitmentWord_run (x : HashInput) (p : PublicParam) (e : UInt32) (s : SimState) :
    (commitmentWord x p e).run s = if p = s.publicKey.publicKey.publicParam then
      pure (s.words e.toFin, s) else (onHash (publicHash x)).run s := by
  simp [commitmentWord]
  split_ifs <;> rfl

theorem ownHash_plain {x : HashInput} (hc : commitmentParts x = none)
    (hb : baseParts x = none) : ownHash x = onHash (publicHash x) := by
  unfold ownHash
  rw [hc, hb]
  rfl

theorem ownHash_base {x : HashInput} {b : BaseKey} {d : Digest} (hc : commitmentParts x = none)
    (hb : baseParts x = some (b, d)) :
    ownHash x = namedHash x (seedIndex b.2.1 b.2.2.1) d (onHash (derivedHash b)) := by
  unfold ownHash
  rw [hc, hb]
  rfl

theorem ownHash_commitment {x : HashInput} {p : PublicParam} {e : UInt32} {d : Digest}
    (hc : commitmentParts x = some (p, e, d)) :
    ownHash x = namedHash x (seedIndex .bottom e) d (commitmentWord x p e) := by
  unfold ownHash
  rw [hc]
  rfl

theorem seedBits_ofDigestLanes (v : BitVec 128) : seedBits (ofDigestLanes v) = v := by
  have hv : ∃ u : BitVec 128, ofDigestLanes u = ofDigestLanes v := ⟨v, rfl⟩
  unfold seedBits
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  exact HashSig.ofDigestLanes_injective (Classical.choose_spec hv)

theorem baseParts_input_eq {x : HashInput} {b b' : BaseKey} {d d' : Digest}
    (hb : baseParts x = some (b, d)) (hx : x = b'.input d') : b = b' ∧ d = d' := by
  rw [hx, baseParts_input] at hb
  cases hb
  exact ⟨rfl, rfl⟩

open Classical in
theorem revealed_some {t : SeedTable} {a : ActionTrace SI} {s : SimState} {i : SI}
    {v : BitVec 128}
    (hrev : s.revealed i = if ∃ v, ObservedAction.chain (.reveal i v) ∈ a then some (t i) else none)
    (hv : s.revealed i = some v) : v = t i := by
  rw [hrev] at hv
  split_ifs at hv
  exact (Option.some.inj hv).symm

open Classical in
theorem revealed_none {t : SeedTable} {a : ActionTrace SI} {s : SimState} {i : SI}
    (hrev : s.revealed i = if ∃ v, ObservedAction.chain (.reveal i v) ∈ a then some (t i) else none)
    (hv : s.revealed i = none) : ∀ v, ObservedAction.chain (.reveal i v) ∉ a := by
  intro v hmem
  rw [hrev] at hv
  split_ifs at hv with h
  exact h ⟨v, hmem⟩

/-- One hash call of the adversary whose answers in the two runs come from one draw. -/
theorem couple_step {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE} {c : Cache}
    {s : SimState} {ev : List Event} {a : ActionTrace SI} (hal : Aligned k pk t st c s ev a)
    (x : HashInput) (step : SimM SimHash HashOutput) (pre : ActionTrace SI)
    (hpre : ∀ i v, ObservedAction.chain (.reveal i v) ∉ pre) (hx : ¬ HiddenAt k pk ev x)
    (hW : ∃ W : ProbComp (HashOutput × SimHash),
      (simulateQ (eagerTraceImpl t) (step.run s.hash)).run =
        (fun z => (z, ([] : ActionTrace SI))) <$> W ∧
      (XmssSecurity.HashSpec.randomOracle x).run
          (merged k pk.publicKey.publicParam (some s.words) s.hash) =
        (fun z => (z.1, merged k pk.publicKey.publicParam (some s.words) z.2)) <$> W)
    (M : ProbComp ((HashOutput × SimState) × ActionTrace SI))
    (hM : M = (fun w => (w.1, pre ++ w.2)) <$>
      (simulateQ (eagerTraceImpl t) ((onHash step).run s)).run) :
    RelTriple ((fun p => (((p.1, st), [Event.hash x p.1]), p.2)) <$>
        (XmssSecurity.HashSpec.randomOracle x).run c)
      (Prod.map (fun r => (r, [Event.hash x r.1])) id <$> M) (StepPost k pk t ev a) := by
  obtain ⟨W, h1, h2⟩ := hW
  rw [hal.2.2.2.2.2.1, h2, hM, onHash_eT, h1]
  simp only [Functor.map_map]
  exact relTriple_map_same W _ _ _ fun z =>
    .inr ⟨rfl, rfl, by simpa using aligned_hash hal x z.1 z.2 pre hpre hx⟩

/-- A correct guess before its reveal ends the coupling. -/
theorem couple_hit {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {ev : List Event}
    {a : ActionTrace SI} {β : Type} (L : ProbComp (((β × StateE) × List Event) × Cache))
    (Z : ProbComp ((β × SimState) × ActionTrace SI)) (i : SI)
    (d : Digest) (hd : seedBits d = t i) (ha : ∀ v, ObservedAction.chain (.reveal i v) ∉ a)
    (f : β → List Event) :
    RelTriple L (Prod.map (fun r => (r, f r.1)) id <$>
        ((fun w => (w.1, [ObservedAction.chain (.probe i (seedBits d))] ++ w.2)) <$> Z))
      (StepPost k pk t ev a) := by
  rw [Functor.map_map, ← id_map L]
  refine relTriple_map (relTriple_post_const fun _ w => .inl ⟨a, i, w.2, ?_, ha⟩)
  simp [hd]


/-- **One hash call of the adversary.** -/
theorem step_hash {k : IdealKey} {pk : PublicKeyA} {t : SeedTable} {st : StateE} {c : Cache}
    {s : SimState} {ev : List Event} {a : ActionTrace SI} (hal : Aligned k pk t st c s ev a)
    (x : HashInput) :
    RelTriple ((simulateQ XmssSecurity.HashSpec.romImpl
        (((tracedImpl (.inl (.inr x))).run st).run)).run c)
      ((simulateQ (eagerTraceImpl t) (((simImpl (.inl (.inr x))).run s).run)).run)
      (StepPost k pk t ev a) := by
  obtain ⟨hpk, -, -, -, hseed, hc, hrev, hopen, htree, -⟩ := id hal
  rw [real_hash, simImpl_hash_run, simulateQ_map, WriterT.run_map']
  have hpub : ∀ pre, (∀ i v, ObservedAction.chain (.reveal i v) ∉ pre) → ¬ HiddenAt k pk ev x →
      (∀ h : SimHash, merged k pk.publicKey.publicParam (some s.words) h x = h.cache x) →
      ∀ M, M = (fun w => (w.1, pre ++ w.2)) <$>
        (simulateQ (eagerTraceImpl t) ((onHash (publicHash x)).run s)).run →
      RelTriple ((fun p => (((p.1, st), [Event.hash x p.1]), p.2)) <$>
          (XmssSecurity.HashSpec.randomOracle x).run c)
        (Prod.map (fun r => (r, [Event.hash x r.1])) id <$> M) (StepPost k pk t ev a) :=
    fun pre hpre hx hread => couple_step hal x _ pre hpre hx (publicHash_step _ _ _ _ t x hread)
  have hnil : ∀ i v, ObservedAction.chain (.reveal i v) ∉ ([] : ActionTrace SI) := by simp
  have hprobe : ∀ (i : SI) (d : Digest) (j : SI) v,
      ObservedAction.chain (.reveal j v) ∉ [ObservedAction.chain (.probe i (seedBits d))] := by
    simp
  rcases hcx : commitmentParts x with _ | ⟨p', e, d⟩
  · rcases hbx : baseParts x with _ | ⟨b, d⟩
    · -- An input with no seed.
      have hx : ¬ HiddenAt k pk ev x := by
        rintro (⟨e', hx', -⟩ | ⟨e', suffix, hx', -⟩ | ⟨b', suffix, hx', -⟩)
        · rw [hx', commitmentParts_commitmentInput] at hcx
          cases hcx
        all_goals
          rw [hx', show ∀ P l e d suffix,
              baseInput P l e d suffix = BaseKey.input (P, l, e, suffix) d
            from fun _ _ _ _ _ => rfl, baseParts_input] at hbx
          cases hbx
      rw [ownHash_plain hcx hbx]
      exact hpub [] hnil hx (fun h => merged_plain _ _ _ h hcx hbx) _ (by simp)
    · -- A base input.
      have hxb : x = b.input d := baseParts_spec hbx
      have hcases : ∀ (P : PublicParam) (l : Layer) (e' : UInt32) (suffix : Array UInt64),
          x = baseInput P l e' (k.seed l e') suffix →
            b = (P, l, e', suffix) ∧ d = k.seed l e' := fun P l e' suffix hx' =>
        baseParts_input_eq hbx hx'
      have hnot : (d = k.seed b.2.1 b.2.2.1 → (s.revealed (seedIndex b.2.1 b.2.2.1)).isSome) →
          ¬ HiddenAt k pk ev x := by
        intro hrv
        rintro (⟨e', hx', -⟩ | ⟨e', suffix, hx', hno⟩ | ⟨b', suffix, hx', hno⟩)
        · rw [hx', commitmentParts_commitmentInput] at hcx
          cases hcx
        · obtain ⟨rfl, rfl⟩ := hcases _ _ _ _ hx'
          exact hno ((hopen e').1 (hrv rfl))
        · obtain ⟨rfl, rfl⟩ := hcases _ _ _ _ hx'
          exact hno ((htree b').1 (hrv rfl))
      rw [ownHash_base hcx hbx]
      rcases hri : s.revealed (seedIndex b.2.1 b.2.2.1) with _ | v
      · rw [namedHash_eT_none t x _ d _ s hri]
        by_cases hd : d = k.seed b.2.1 b.2.2.1
        · exact couple_hit _ _ _ d (by rw [hd, hseed, seedBits_ofDigestLanes])
            (revealed_none (hrev _) hri) fun u => [Event.hash x u]
        · exact hpub _ (hprobe _ d) (hnot fun h => absurd h hd)
            (fun h => by simp only [merged_base _ _ _ h hcx hbx, hd, ↓reduceIte]) _ rfl
      · rw [namedHash_run_some x _ d _ s v hri]
        have hv := revealed_some (hrev _) hri
        by_cases hd : ofDigestLanes v = d
        · simp only [hd, ↓reduceIte]
          have hdk : d = k.seed b.2.1 b.2.2.1 := by rw [hseed, ← hv, hd]
          have hx : ¬ HiddenAt k pk ev x := hnot fun _ => by simp [hri]
          rw [hxb, hdk] at hx ⊢
          exact couple_step hal _ _ []
            hnil hx (derivedHash_step _ _ _ _ t b) _ (by simp)
        · simp only [hd, ↓reduceIte]
          have hdk : d ≠ k.seed b.2.1 b.2.2.1 := by rw [hseed, ← hv]; exact Ne.symm hd
          exact hpub [] hnil (hnot fun h => absurd h hdk)
            (fun h => by simp only [merged_base _ _ _ h hcx hbx, hdk, ↓reduceIte]) _ (by simp)
  · -- A commitment input.
    have hxc : x = commitmentInput p' e d := commitmentParts_spec hcx
    have hnot : (p' = pk.publicKey.publicParam → d = k.seed .bottom e →
        (s.revealed (seedIndex .bottom e)).isSome) → ¬ HiddenAt k pk ev x := by
      intro hrv
      rintro (⟨e', hx', hno⟩ | ⟨e', suffix, hx', -⟩ | ⟨b', suffix, hx', -⟩)
      · rw [hx', commitmentParts_commitmentInput] at hcx
        cases hcx
        exact hno ((hopen _).1 (hrv rfl rfl))
      all_goals
        rw [hx', show ∀ P l e d suffix, baseInput P l e d suffix = BaseKey.input (P, l, e, suffix) d
          from fun _ _ _ _ _ => rfl, commitmentParts_input] at hcx
        cases hcx
    rw [ownHash_commitment hcx]
    rcases hri : s.revealed (seedIndex .bottom e) with _ | v
    · rw [namedHash_eT_none t x _ d _ s hri]
      by_cases hd : d = k.seed .bottom e
      · exact couple_hit _ _ _ d (by rw [hd, hseed, seedBits_ofDigestLanes])
          (revealed_none (hrev _) hri) fun u => [Event.hash x u]
      · exact hpub _ (hprobe _ d) (hnot fun _ h => absurd h hd)
          (fun h => by simp only [merged_commitment _ _ _ h hcx, hd, and_false, ↓reduceIte]) _ rfl
    · rw [namedHash_run_some x _ d _ s v hri]
      have hv := revealed_some (hrev _) hri
      by_cases hd : ofDigestLanes v = d
      · simp only [hd, ↓reduceIte]
        rw [commitmentWord_run]
        have hdk : d = k.seed .bottom e := by rw [hseed, ← hv, hd]
        have hx : ¬ HiddenAt k pk ev x := hnot fun _ _ => by simp [hri]
        by_cases hp : p' = s.publicKey.publicKey.publicParam
        · simp only [hp, ↓reduceIte]
          have hcache : c x = some (s.words e.toFin) := by
            rw [hc, merged_commitment _ _ _ _ hcx, hpk]
            simp [hp, hdk]
          rw [QueryImpl.withCaching_run_some _ hcache]
          simp only [map_pure, simulateQ_pure, WriterT.run_pure', Prod.map]
          refine relTriple_pure_pure (.inr ⟨rfl, rfl, ?_⟩)
          have := aligned_hash hal x
            (s.words e.toFin) s.hash [] hnil hx
          simpa [← hc] using this
        · simp only [hp, ↓reduceIte]
          have hp' : ¬ p' = pk.publicKey.publicParam := by rw [hpk]; exact hp
          exact hpub [] hnil hx (fun h => by
            simp only [merged_commitment _ _ _ h hcx, hp', false_and, ↓reduceIte])
            _ (by simp)
      · simp only [hd, ↓reduceIte]
        have hdk : d ≠ k.seed .bottom e := by rw [hseed, ← hv]; exact Ne.symm hd
        exact hpub [] hnil (hnot fun _ h => absurd h hdk)
          (fun h => by simp only [merged_commitment _ _ _ h hcx, hdk, and_false, ↓reduceIte])
          _ (by simp)

end LeanXmssStaged

end
