module

public import ThresholdLeanXmssDkg.Proofs.Trees.BatchSteps
public import ThresholdLeanXmssDkg.Proofs.Trees.Cost
public import ThresholdLeanXmssDkg.Proofs.Transport.Lanes

/-!
# The honest ceremonies of a tree

The honest PRSS setup, the honest real ceremonies of the top tree and of a bottom tree, and the
bound of the real tree against the dealer.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ENNReal

noncomputable section

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section LocalStep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

/-- The honest network after an own local computation of each operator. -/
theorem local_step {β : Type} (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R) (fuel : ℕ)
    (oa : C.Party → OracleComp (LocalSpec hs C) β) (g : C.Party → β → PartyM (RoSpec hs C) C E
        (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (ε : ℝ≥0∞)
    (h : ∀ z ∈ support ((simulateQ (prims.localAnswer) (OverPermutation.sequenceFin oa)).run s),
      Pr{let y ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (z.1 i)) >>= hybridHonestRounds F reply fuel)).run' z.2}[event
            y] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => localStep (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  have hsame : SameRun prims (honestStart (fun i => localStep
      (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)
      (OverPermutation.sequenceFin oa >>= fun b => honestStart (fun i => g i
          (b i)) >>= hybridHonestRounds F reply fuel) := by
    have hstart : SameRun prims (honestStart fun i => localStep (oa i) >>= g i)
        (OverPermutation.sequenceFin oa >>= fun b => honestStart fun i => g i (b i)) := by
      unfold honestStart
      simp only [advance_localStep_bind]
      have h := sameRun_sequenceFin_dep prims oa (fun i u => advance (g i u).run) (fun _ _ v => v)
      refine (SameRun.of_eq ?_).trans (h.trans (SameRun.of_eq (bind_congr fun x => bind_pure _)))
      simp only [bind_pure]
    refine (hstart.bind fun _ => SameRun.refl _ _).trans (SameRun.of_eq ?_)
    rw [bind_assoc]
  have hrun : Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => localStep (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)).run' s}[event z] =
      Pr{let z ← (simulateQ (prims.localAnswer) (OverPermutation.sequenceFin oa >>= fun b =>
        honestStart (fun i => g i (b i)) >>= hybridHonestRounds F reply fuel)).run' s}[event z] :=
            by
    simp only [StateT.run'_eq]
    exact ((hsame s).map _).prEvent_eq _
  rw [hrun, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  have := h z hz
  rwa [StateT.run'_eq] at this

/-- Each operator samples its own value from `p`, and the cache stays. -/
theorem sample_step {β : Type} (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (p : ProbComp β)
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (ε : ℝ≥0∞)
    (h : ∀ b : C.Party → β, Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (b i)) >>= hybridHonestRounds F reply fuel)).run' s}[event z] ≤
            ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => localStep (liftComp p (LocalSpec hs C)) >>= g i) >>=
          hybridHonestRounds F reply fuel)).run' s}[event z] ≤ ε := by
  refine local_step prims F reply fuel _ g event s ε fun z hz => ?_
  have hp : IsLocalProb (C := C) (OverPermutation.sequenceFin fun _ : C.Party => liftComp p
      (LocalSpec hs C)) := by
    rw [← liftComp_sequenceFin]; exact IsLocalProb.liftComp _
  rw [(IsLocalProb.support_run prims hp s z hz).1]
  exact h z.1

end LocalStep

end ThresholdLeanXmssSecurity


open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section SetupStep

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

variable {prims} in
theorem FrameL.mapM {α β : Type} (f : α → OracleComp (LocalSpec hs C) β)
    (hf : ∀ a, FrameL prims (f a)) :
    ∀ l : List α, FrameL prims (l.mapM f)
  | [] => FrameL.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (FrameL.mapM f hf l).bind fun _ => FrameL.pure _

/-- A setup call of `real` outside the coin cells keeps the coin entries. -/
theorem FrameL.setup {q : SetupQuery C} {oa : OracleComp (unifSpec + hs) Seed}
    (hq : setupCall prims.real q = some oa) (hc : ¬ IsCoin prims (prims.setupCell q)) :
    FrameL prims (liftStreams (C := C) oa) := by
  rw [liftStreams_setupCall prims q hq]
  exact FrameL.liftComp (FrameR.roSetup hc)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_isCoin_commit (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    ¬ IsCoin prims (prims.setupCell (.commit phase i j reveal)) := by
  rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> cases prims.setupCell_injective h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_isCoin_derive (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    ¬ IsCoin prims (prims.setupCell (.derive phase kind parts)) := by
  rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> cases prims.setupCell_injective h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem not_isCoin_sharedKeys (phase : Phase) (keys : List Seed) :
    ¬ IsCoin prims (prims.setupCell (.sharedKeys phase keys)) := by
  rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> cases prims.setupCell_injective h

theorem FrameL.commitQueries (phase : Phase) (i : C.Party) (own : Parts C) :
    FrameL prims (commitQueries prims.hash phase i own) :=
  FrameL.mapM _ (fun j => FrameL.setup prims (q := .commit phase i j _) rfl
    (not_isCoin_commit prims _ _ _ _)) _

theorem FrameL.openQueries (phase : Phase) (i : C.Party) (revealed : Mail C E) :
    FrameL prims (openQueries prims.hash phase i revealed) :=
  FrameL.mapM _ (fun j => FrameL.setup prims (q := .commit phase j i _) rfl
    (not_isCoin_commit prims _ _ _ _)) _

theorem FrameL.sharedQueries (phase : Phase) (i : C.Party)
    (keys : Seed × (C.Term → Seed) × (C.Party → Seed)) :
    FrameL prims (sharedQueries prims.hash phase i keys) :=
  FrameL.mapM _ (fun _ => FrameL.setup prims (q := .sharedKeys phase _) rfl
    (not_isCoin_sharedKeys prims _ _)) _

theorem FrameL.deriveKeys (phase : Phase) (i : C.Party) (view : C.Party → Parts C) :
    FrameL prims (deriveKeys prims.hash phase i view) := by
  have hq : ∀ (k : KeyKind) (l : List Seed), FrameL prims (prims.hash.derive phase k l) :=
    fun k l => FrameL.setup prims (q := .derive phase k l) rfl (not_isCoin_derive prims _ _ _)
  unfold ThresholdLeanXmss.Dkg.deriveKeys
  dsimp only
  split_ifs
  all_goals try refine (hq _ _).bind fun _ => ?_
  all_goals refine (FrameL.mapM _ (fun T => ?_) _).bind fun _ =>
    (FrameL.mapM _ (fun j => ?_) _).bind fun _ => FrameL.pure (prims := prims) _
  all_goals split_ifs
  all_goals first | exact hq _ _ | exact FrameL.pure _

/-- `draw_step_later` for local computations that read no coin with `H` fixed. -/
theorem draw_step_local {β : Type} (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (oa : C.Party → OracleComp (LocalSpec hs C) β) (hdet : ∀ h i, Det prims h (oa i))
    (hframe : ∀ i, FrameL prims (oa i))
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (w : C.Party → β) (s' : hs.QueryCache), (∀ h' s'', Good prims h' → s' ≤ s'' →
        Agrees h' s'' → ∀ i, w i = DL prims h' (oa i)) → NoMpc prims s' → s ≤ s' →
        (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (w i)) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤
            ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => localStep (oa i) >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  refine local_step prims F reply fuel oa g event s ε fun z hz => ?_
  obtain ⟨hle, hn', hsupp⟩ := localRun_support _ s z hz
  have hfr := FrameL.sequenceFin (prims := prims) oa hframe s z hz
  refine h z.1 z.2 (fun h' s'' hg hle' ha => ?_) (hn' hn) hle hfr
  have := hsupp h' hg (ha.mono hle')
  rw [simulateQ_sequenceFin] at this
  simp only [fun i => hdet h' i] at this
  rw [sequenceFin_pure] at this
  simp only [support_pure, Set.mem_singleton_iff] at this
  intro i
  rw [this]

/-- The PRSS keys of operator `i` from the keys `kT` of the terms and `kP` of the pairs. -/
def prssKeysOf (kT : C.Term → Seed) (kP : C.Pair → Seed) (i : C.Party) : PrssKeys C :=
  ⟨fun T => if i ∈ C.holders T then kT T else zeroSeed, fun j => if hj : j = i then zeroSeed else
      kP (C.pairOf i j (Ne.symm hj))⟩

/-- An honest PRSS setup.
Every operator continues with its PRSS keys of one dealing. -/
theorem setup_step [Nonempty C.Party] (F : Functionality (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ)
    (f : C.Party → PrssKeys C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (kT : C.Term → Seed) (kP : C.Pair → Seed) (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' →
      (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => f i (prssKeysOf kT kP i)) >>= hybridHonestRounds F reply fuel)).run'
            s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => prssSetup prims.hash i >>= f i) >>= hybridHonestRounds F reply
          (fuel + 3))).run' s}[event z] ≤ ε := by
  simp only [prssSetup_eq, bind_assoc, commitRevealEcho_eq]
  refine sample_step prims F reply _ sampleParts _ event s ε fun parts => ?_
  refine draw_step_local prims F reply _ (fun i => commitQueries prims.hash .prss i (parts i))
      (fun h i => det_commitQueries prims h _ _ _) (fun i => FrameL.commitQueries prims _ _ _)
    _ event s hn ε fun cs s₁ hcs hn₁ hle₁ hfr₁ => ?_
  rw [show fuel + 3 = (fuel + 2) + 1 from rfl, honestRounds_exchange F reply (fuel + 2)
      (fun i => commitOutbox i (cs i)) _
    fun k j => isAbort_commitOutbox k _ j]
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, honestRounds_exchange F reply (fuel + 1)
    (fun i => revealOutbox .prss i (parts i)) _ fun k j => isAbort_revealOutbox _ k _ j]
  refine draw_step_local prims F reply _ (fun i => openQueries prims.hash .prss i (honestReveals
      (E := E) .prss parts i)) (fun h i => det_openQueries prims h _ _ _)
    (fun i => FrameL.openQueries prims _ _ _) _ event s₁ hn₁ ε fun os s₂ hos hn₂ hle₂ hfr₂ => ?_
  obtain ⟨h₂, hg₂, ha₂⟩ : ∃ h₂, Good prims h₂ ∧ Agrees h₂ s₂ := ⟨hashOf prims s₂, good_hashOf prims
      s₂,
    agrees_hashOf prims hn₂⟩
  have hcs' : cs = fun i => DL prims h₂ (commitQueries prims.hash .prss i (parts i)) := funext
      (hcs h₂ s₂ hg₂ hle₂ ha₂)
  have hos' : os = fun i => DL prims h₂ (openQueries prims.hash .prss i (honestReveals
      (E := E) .prss parts i)) :=
    funext (hos h₂ s₂ hg₂ le_rfl ha₂)
  have hopen : ∀ i, openCheck .prss i (parts i) (fun k => commitOutbox (E := E) k (cs k) i)
      (fun k => revealOutbox .prss k (parts k) i) (os i) := fun i => by
    rw [hcs', hos']; exact openCheck_honest prims h₂ .prss parts i
  simp only [require_bind_of (hopen _), pure_bind]
  refine draw_step_local prims F reply _ (fun i => deriveKeys prims.hash .prss i (setupView .prss i
      (parts i) (fun k => revealOutbox (E := E) .prss k (parts k) i)))
    (fun h i => det_deriveKeys prims h _ _ _) (fun i => FrameL.deriveKeys prims _ _ _)
        _ event s₂ hn₂ ε
    fun ks s₃ hks hn₃ hle₃ hfr₃ => ?_
  refine draw_step_local prims F reply _ (fun i => sharedQueries prims.hash .prss i (ks i))
      (fun h i => det_sharedQueries prims h _ _ _) (fun i => FrameL.sharedQueries prims _ _ _)
    _ event s₃ hn₃ ε fun sh s₄ hsh hn₄ hle₄ hfr₄ => ?_
  rw [honestRounds_exchange F reply fuel (fun i => echoOutbox (E := E) .prss i (ks i) (sh i)) _
    fun k j => isAbort_echoOutbox _ k _ _ j]
  obtain ⟨h₄, hg₄, ha₄⟩ : ∃ h₄, Good prims h₄ ∧ Agrees h₄ s₄ := ⟨hashOf prims s₄, good_hashOf prims
      s₄,
    agrees_hashOf prims hn₄⟩
  have hks' : ks = fun i => DL prims h₄ (deriveKeys prims.hash .prss i
      (honestView (E := E) .prss parts i)) :=
    funext (hks h₄ s₄ hg₄ hle₄ ha₄)
  have hsh' : sh = fun i => DL prims h₄ (sharedQueries prims.hash .prss i (ks i)) := funext
      (hsh h₄ s₄ hg₄ le_rfl ha₄)
  have hecho : ∀ i, echoCheck .prss i (ks i) (sh i) (fun k => echoOutbox (E := E) .prss k (ks k)
      (sh k) i) := fun i => by
    rw [hsh', hks']; exact echoCheck_honest prims h₄ .prss parts i
  simp only [require_bind_of (hecho _)]
  have hkeys : ∀ i, (⟨(ks i).2.1, (ks i).2.2⟩ : PrssKeys C) =
      prssKeysOf (fun T => seedOf prims h₄ (termInput .prss parts T))
        (fun p => seedOf prims h₄ (pairInput .prss parts p)) i := fun i => by
    rw [hks']; simp only [DL_deriveKeys_honest]; rfl
  simp only [hkeys]
  exact h _ _ s₄ hn₄ (hle₁.trans (hle₂.trans (hle₃.trans hle₄))) fun q hq =>
    (hfr₄ q hq).trans ((hfr₃ q hq).trans ((hfr₂ q hq).trans (hfr₁ q hq)))

end SetupStep

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section CeremonyPieces

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

/-- The honest network after one computation of `H` that every operator runs.
Each operator continues with the common value. -/
theorem common_step [Nonempty C.Party] {β : Type} (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ)
    (oa : OracleComp (RoSpec hs C) β) (hframe : FrameR prims oa)
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (v : β) (s' : hs.QueryCache), (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h' s'' → v =
        D prims h' oa) →
      NoMpc prims s' → s ≤ s' → (∀ q, IsCoin prims q → s' q = s q) →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i v) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => oracleStep oa >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  refine draw_step_later prims F reply fuel (fun _ => oa) (fun _ => hframe) g event s hn ε fun w s'
      hw hn' hle hfr => ?_
  obtain ⟨h', hg', ha'⟩ : ∃ h', Good prims h' ∧ Agrees h' s' := ⟨hashOf prims s', good_hashOf prims
      s',
    agrees_hashOf prims hn'⟩
  have hcst : w = fun _ => D prims h' oa := funext (hw h' s' hg' le_rfl ha')
  rw [hcst]
  exact h _ s' (fun h'' s'' hg hle ha => by
    have := hw h'' s'' hg hle ha (Classical.arbitrary _); rw [hcst] at this; exact this) hn' hle hfr

end CeremonyPieces

end ThresholdLeanXmssSecurity


open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Dealer

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (circuits : Circuits) (settings : Settings)

/-- The dealer of a tree with the calls of `H` as single queries of the oracles of `H` and `PRG`. -/
def roDealerCeremony (parameter : PublicParam) (seeds : C.Term → Seed) (held : HeldTop)
    (tree : Tree) : OracleComp (RoSpec hs C) (Option TreeOutput × List (List (List Bit))) :=
  (ceremonyOutput (m := WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)))
    (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      (liftM oa : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β)) (roTsig prims))
    parameter (batched settings.batchSize fun jobs => do
      let outputs ← liftM (jobs.mapM (roEvalJob prims circuits parameter seeds))
      tell [outputs]
      pure (some outputs)) held tree).run

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem dealerCeremony_prgHash (parameter : PublicParam) (seeds : C.Term → Seed) (held : HeldTop)
    (tree : Tree) :
    dealerCeremony prims.hash circuits settings parameter seeds held tree =
      liftComp (roDealerCeremony prims circuits settings parameter seeds held tree)
        (LocalSpec hs C) := by
  let f : ∀ {β : Type}, WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β →
      WriterT (List (List (List Bit))) (OracleComp (LocalSpec hs C)) β :=
    fun x => WriterT.mk (liftComp x.run (LocalSpec hs C))
  have map_pure : ∀ {β : Type} (b : β), f (pure b) = pure b := fun b => by
    simp only [f, WriterT.run_pure', liftComp_pure]; rfl
  have map_bind : ∀ {β γ : Type} (x : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β)
      (g : β → WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) γ),
      f (x >>= g) = f x >>= fun b => f (g b) := fun x g => by
    simp only [f, WriterT.run_bind', liftComp_bind, liftComp_map]; rfl
  have hl : ∀ {β : Type} (oa : OracleComp (RoSpec hs C) β),
      f (liftM oa) = liftM (liftComp oa (LocalSpec hs C)) := fun oa => by
    simp only [f, WriterT.run_liftM, liftComp_map]; rfl
  unfold dealerCeremony roDealerCeremony
  change _ = (f (ceremonyOutput _ parameter _ held tree)).run
  rw [ceremonyOutput_map_monad f map_pure map_bind]
  simp only [batched_map_monad f map_pure map_bind]
  congr 2
  · simp only [mapHash, hl, roTsig, ← liftStreams_lanes, ← liftStreams_prf, ← liftStreams_mask]
  · funext jobs
    simp only [map_bind, hl, liftComp_mapM, ← evalJob_prgHash, map_pure]
    rfl

theorem id_mapM {β γ : Type} (f : β → Id γ) : ∀ l : List β, (l.mapM f : Id (List γ)) = l.map f
  | [] => rfl
  | b :: l => by rw [List.mapM_cons, id_mapM f l]; rfl

theorem id_bind_eq_apply {β γ : Type} (x : Id β) (f : β → Id γ) : x >>= f = f x := rfl

theorem id_pure_eq {β : Type} (b : β) : (pure b : Id β) = b := rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem batched_id (size : ℕ) (hsize : 0 < size) (f : Job → List Bit) (jobs : List Job) :
    batched (m := Id) size (fun js => some (js.map f)) jobs = some (jobs.map f) := by
  unfold batched
  rw [id_bind_eq_apply, id_mapM]
  have := foldlM_some_append ((chunks size jobs).map fun js => js.map f) []
  simp only [List.map_map, Function.comp_def] at this
  rw [id_pure_eq]
  refine this.trans ?_
  rw [List.nil_append, ← List.map_flatten, chunks_flatten size hsize]

/-- The outputs of a run in the clear with `H` fixed to `h`. -/
@[irreducible] def evalRun (parameter : PublicParam) (seeds : C.Term → Seed)
    (h : (t : ι) → hs.Range t) (jobs : List Job) : Option (List (List Bit)) :=
  some (jobs.map fun job => D prims h (roEvalJob prims circuits parameter seeds job))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem evalRun_eq (parameter : PublicParam) (seeds : C.Term → Seed) (h : (t : ι) → hs.Range t)
    (jobs : List Job) :
    evalRun prims circuits parameter seeds h jobs =
      some (jobs.map fun job => D prims h (roEvalJob prims circuits parameter seeds job)) := by
  unfold evalRun; rfl

/-- The calls of `H` of the signing side with `H` fixed to `h`. -/
abbrev tsigAt (h : (t : ι) → hs.Range t) : Tsig.Hash C Id :=
  mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β)) (roTsig prims)

/-- A tree with `H` fixed to `h`, computed in the clear. -/
def ceremonyAt (parameter : PublicParam) (seeds : C.Term → Seed) (h : (t : ι) → hs.Range t)
    (held : HeldTop) (tree : Tree) : Option TreeOutput :=
  ceremonyOutput (m := Id) (tsigAt prims h) parameter (evalRun prims circuits parameter seeds h)
    held tree

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem D_roDealerCeremony (parameter : PublicParam) (seeds : C.Term → Seed)
    (h : (t : ι) → hs.Range t) (held : HeldTop) (tree : Tree) (hsize : 0 < settings.batchSize) :
    (D prims h (roDealerCeremony prims circuits settings parameter seeds held tree)).1 =
      ceremonyAt prims circuits parameter seeds h held tree := by
  let φ : ∀ {β : Type}, WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β → Id β :=
    fun x => (D prims h x.run).1
  have hpure : ∀ {β : Type} (b : β), φ (pure b) = pure b := fun b => rfl
  have hbind : ∀ {β γ : Type} (x : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β)
      (g : β → WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) γ),
      φ (x >>= g) = φ x >>= fun b => φ (g b) := by
    intro β γ x g
    simp only [φ, WriterT.run_bind', D_bind, D_map]; rfl
  have hl : ∀ {β : Type} (oa : OracleComp (RoSpec hs C) β), φ (liftM oa) = D prims h oa :=
    fun oa => by simp only [φ, WriterT.run_liftM, D_map]
  unfold roDealerCeremony ceremonyAt
  change φ (ceremonyOutput _ parameter _ held tree) = _
  rw [ceremonyOutput_map_monad φ hpure hbind]
  simp only [batched_map_monad φ hpure hbind]
  congr 1
  funext js
  rw [evalRun_eq, ← batched_id settings.batchSize hsize
    (fun job => D prims h (roEvalJob prims circuits parameter seeds job))]
  congr 1
  funext js'
  simp only [hbind, hpure, hl, D_mapM]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The signing calls of the operators as lifted single queries are the honest calls. -/
theorem mapHash_liftComp_roTsig :
    mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
      (roTsig prims) = prims.hash.toHash := by
  simp only [mapHash, roTsig, ← liftStreams_lanes, ← liftStreams_prf, ← liftStreams_mask]

end Dealer

section CommonValue

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} {I O L R α : Type} (prims : Primitives hs C)

/-- The honest network after one computation of `H` that every operator runs.
Each operator continues with the common value, which is the value under every later `H`. -/
theorem common_value_step [Nonempty C.Party] {β : Type} (F : Functionality (RoSpec hs C) C I O L R)
    (reply : L → R) (fuel : ℕ) (oa : OracleComp (RoSpec hs C) β)
    (g : C.Party → β → PartyM (RoSpec hs C) C E (CallSpec I O) α)
    (event : (C.Party → Option α) → Prop) (s : hs.QueryCache) (hn : NoMpc prims s) (ε : ℝ≥0∞)
    (h : ∀ (v : β) (s' : hs.QueryCache), (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h' s'' →
        v = D prims h' oa) → NoMpc prims s' → s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i v) >>= hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => oracleStep oa >>= g i) >>= hybridHonestRounds F reply fuel)).run'
          s}[event z] ≤ ε := by
  refine probEvent_honest_local prims F reply fuel (fun _ => oa) g event s ε fun z hz => ?_
  obtain ⟨hle, hn', h', hg', ha', hv⟩ := localRun_D prims (fun _ => oa) s hn z hz
  have hcst : z.1 = fun _ => D prims h' oa := funext hv
  rw [hcst]
  exact h _ z.2 (fun h'' s'' hg hle' ha => by
    have := replay_D prims (fun _ => oa) s z hz h'' hg s'' hle' ha (Classical.arbitrary _)
    rw [hcst] at this; exact this) hn' hle

end CommonValue

section Body

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The real ceremony of `jobs` on dealt keys, from the counters `st`.
It is the PRSS setup and then the batches of `jobs` with the new PRSS keys. -/
theorem ceremonyRun_run (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (i : C.Party) (jobs : List Job) (st : ℕ × ℕ) :
    (ceremonyRun prims.hash K circuits settings
        (fun ctx _ _ => realRunBuildingBlocks prims.hash K ctx settings.mode) i
        (dealtKeys parameter seeds pairKeys i) jobs : StateT (ℕ × ℕ) (PartyM
            (RoSpec hs C) C E RealSpec) _).run st =
      prssSetup prims.hash i >>= fun prss => ((chunks settings.batchSize jobs).mapM
          (realBatch prims.hash K circuits settings.mode
        ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run st >>= fun p =>
          pure (p.1.foldlM (fun acc batch => batch.map (acc ++ ·)) [], p.2) := by
  simp only [ceremonyRun, batched, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      StateT.run_pure]
  rfl

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] in
/-- An honest PRSS setup from a cache with `CacheOK`.
Every operator continues with its PRSS keys of one dealing, and the cache keeps `CacheOK` for
the same keys and the same label bound. -/
theorem setup_step_cacheOK [Nonempty C.Party] {I O L R α : Type} (F : Functionality
    (RoSpec hs C) C I O L R) (reply : L → R)
    (fuel : ℕ) (f : C.Party → PrssKeys C → PartyM (RoSpec hs C) C E (CallSpec I O) α) (event :
        (C.Party → Option α) → Prop)
    (Ks : Finset Seed) (Lk : ℕ) (s : hs.QueryCache) (hn : NoMpc prims s)
        (hcs : CacheOK prims Ks Lk s) (ε : ℝ≥0∞)
    (h : ∀ (kT : C.Term → Seed) (kP : C.Pair → Seed) (s' : hs.QueryCache), NoMpc prims s' → s ≤ s' →
      CacheOK prims Ks Lk s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => f i (prssKeysOf kT kP i)) >>= hybridHonestRounds F reply fuel)).run'
            s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => prssSetup prims.hash i >>= f i) >>= hybridHonestRounds F reply
          (fuel + 3))).run' s}[event z] ≤ ε :=
  setup_step prims F reply fuel f event s hn ε fun kT kP s' hn' hle hfr =>
    h kT kP s' hn' hle (cacheOK_of_frame hcs hfr)

/-- The join of two ceremonies of a tree. From a cache with `CacheOK prims Ks Lk` and the counters
`(lab, k)` of the ceremony before, a new PRSS setup and then the batches `js` abort with
probability at most `chunksCost`, charged with the weight `δ`. Only the PRSS keys are new. -/
theorem setup_chunks_step [Nonempty C.Party] {L R : Type} (F : Functionality
    (RoSpec hs C) C PEmpty PEmpty L R) (reply : L → R)
    (mode : ReshareMode) (parameter : PublicParam) (seeds : C.Term → Seed)
        (pairKeys : C.Pair → Seed)
    {α : Type} (js : List (List Job)) (lab k Lk c : ℕ) (Ks : Finset Seed) (hLk : Lk ≤ lab)
        (hKs : Ks.card ≤ c)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims Ks Lk s) (fuel : ℕ)
    (g : C.Party → List (Option (List (List Bit))) × (ℕ × ℕ) → PartyM (RoSpec hs C) C E RealSpec α)
    (event : (C.Party → Option α) → Prop) (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ) (ε : ℝ≥0∞)
    (h : ∀ (outs : List (Option (List (List Bit)))) (Ks' : Finset Seed) (s' : hs.QueryCache),
      (∀ h' s'', Good prims h' → s' ≤ s'' → Agrees h' s'' →
        outs = js.map fun jobs => some (jobs.map fun job => D prims h'
            (roEvalJob prims circuits parameter seeds job))) →
      Ks'.card ≤ c + (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum →
      CacheOK prims Ks' (lab + (js.map (batchLabels circuits parameter)).sum) s' → NoMpc prims s' →
          s ≤ s' →
      Pr{let z ← (simulateQ (prims.localAnswer)
        (honestStart (fun i => g i (outs, (lab + (js.map (batchLabels circuits parameter)).sum, k +
            js.length))) >>=
          hybridHonestRounds F reply fuel)).run' s'}[event z] ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => prssSetup prims.hash i >>= fun prss =>
        (js.mapM (realBatch prims.hash K circuits mode ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩
            parameter)).run (lab, k) >>=
          g i) >>=
        hybridHonestRounds F reply (fuel + (js.map (batchRounds circuits mode parameter)).sum +
            3))).run' s}[event z] ≤
      δ * chunksCost circuits E parameter c js + ε := by
  refine setup_step_cacheOK prims F reply _ _ event Ks Lk s hn hcs _ fun kT kP s₁ hn₁ hle₁ hs₁ => ?_
  exact chunks_step prims K circuits mode F reply parameter seeds pairKeys kT kP js lab k Lk c Ks
      hLk hKs s₁ hn₁ hs₁
    fuel g event δ hδ ε fun outs Ks' s' houts hKs' hcs' hn' hle' => h outs Ks' s' houts hKs' hcs' hn'
        (hle₁.trans hle')

end Body

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section TopBody

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem localStep_topOutputOf {κ : Type} {G : OracleSpec κ} (parameter : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    localStep (G := G) (E := E) (topOutputOf prims.hash.toHash parameter chainEnds) =
      oracleStep (topOutputOf (roTsig prims) parameter chainEnds) := by
  rw [oracleStep, topOutputOf_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => liftComp oa (LocalSpec hs C))
    (fun _ => by rw [liftComp_pure]) (fun _ _ => by rw [liftComp_bind]), mapHash_liftComp_roTsig]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem topOutputOf_ceremonyHash {κ : Type} {G : OracleSpec κ} (parameter : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    topOutputOf (ceremonyHash (E := E) (G := G) prims.hash) parameter chainEnds =
      StateT.lift (localStep (topOutputOf prims.hash.toHash parameter chainEnds)) := by
  have f_pure : ∀ {β : Type} (b : β), (StateT.lift (localStep (G := G) (E := E)
      (pure b : OracleComp (LocalSpec hs C) β)) :
        StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E G) β) = pure b := fun b => by
    ext st; simp [StateT.run_lift, localStep_pure]
  have f_bind : ∀ {β γ : Type} (x : OracleComp (LocalSpec hs C) β)
      (g : β → OracleComp (LocalSpec hs C) γ),
      (StateT.lift (localStep (G := G) (E := E) (x >>= g)) :
        StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E G) γ) =
        StateT.lift (localStep x) >>= fun b => StateT.lift (localStep (g b)) := fun x g => by
    ext st; simp [StateT.run_lift, localStep_bind, StateT.run_bind]
  rw [topOutputOf_map_monad
    (fun {β : Type} (oa : OracleComp (LocalSpec hs C) β) =>
      (StateT.lift (localStep (G := G) (E := E) oa) :
        StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E G) β)) f_pure f_bind]
  rfl

/-- The top tree after the batches of its ceremony. -/
def topRest (parameter : PublicParam) (outs : List (Option (List (List Bit)))) (_st : ℕ × ℕ) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match outs.foldlM (fun acc batch => batch.map (acc ++ ·)) [] with
  | some outputs => oracleStep (topOutputOf (roTsig prims) parameter (topEnds outputs)) >>= pure
  | none => failure

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremony of the top tree is its PRSS setup, its batches and the local leaves and root. -/
theorem newTree_top (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (held : HeldTop) (i : C.Party) :
    (newTree prims.hash K circuits settings i (dealtKeys parameter seeds pairKeys i) held .top :
        PartyM (RoSpec hs C) C E RealSpec TreeOutput) =
      prssSetup prims.hash i >>= fun prss => ((chunks settings.batchSize topJobs).mapM
          (realBatch prims.hash K circuits settings.mode
        ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run (0, 0) >>= fun p =>
          topRest prims parameter p.1 p.2 := by
  unfold newTree newTreeWith
  simp only [ceremonyOutput]
  rw [StateT.run'_eq, StateT.run_bind]
  simp only [ceremonyRun_run, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun prss => bind_congr fun p => ?_
  unfold topRest
  split
  · rename_i outputs heq
    rw [heq]
    simp only [topOutputOf_ceremonyHash, StateT.run_map, StateT.run_lift, map_bind, bind_assoc,
      pure_bind, map_pure, localStep_topOutputOf]
    rfl
  · rename_i hne
    simp only [StateT.run_pure, map_pure, pure_bind]
    split
    · rename_i o h
      exact absurd h (hne o)
    · rfl

theorem flatten_chunks_map {β γ : Type} (size : ℕ) (hsize : 0 < size) (f : β → γ) (l : List β) :
    ((chunks size l).map fun js => js.map f).flatten = l.map f := by
  rw [← List.map_flatten, chunks_flatten size hsize]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem ceremonyAt_top (parameter : PublicParam) (seeds : C.Term → Seed)
    (h : (t : ι) → hs.Range t) (held : HeldTop) :
    ceremonyAt prims circuits parameter seeds h held .top =
      some (D prims h (topOutputOf (roTsig prims) parameter (topEnds (topJobs.map fun job =>
        D prims h (roEvalJob prims circuits parameter seeds job))))) := by
  rw [topOutputOf_map_monad
    (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl)]
  unfold ceremonyAt
  rw [ceremonyOutput, evalRun_eq]
  rfl

theorem top_body_bound [Nonempty C.Party] {L R : Type} (F : Functionality
    (RoSpec hs C) C PEmpty PEmpty L R) (reply : L → R)
    (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) (held : HeldTop) (o₀ : Option TreeOutput)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s)
    (ho : ∀ h s', Good prims h → s ≤ s' → Agrees h s' → o₀ = ceremonyAt prims circuits parameter
        seeds h held .top)
    (event : (C.Party → Option TreeOutput) → Prop) (hev : ¬ event fun _ => o₀)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (hsize : 0 < settings.batchSize) (fuel : ℕ) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((chunks settings.batchSize topJobs).mapM
          (realBatch prims.hash K circuits settings.mode
        (prssCtx (dealtKeys parameter seeds pairKeys) kT kP i) parameter)).run (0, 0) >>= fun p =>
          topRest (E := E) prims parameter p.1 p.2) >>=
        hybridHonestRounds F reply (fuel + ((chunks settings.batchSize topJobs).map
          (batchRounds circuits settings.mode parameter)).sum))).run' s}[event z] ≤
      δ * chunksCost circuits E parameter 0 (chunks settings.batchSize topJobs) := by
  rw [← add_zero (δ * chunksCost circuits E parameter 0 _)]
  refine chunks_step prims K circuits settings.mode F reply parameter seeds pairKeys kT kP _ 0 0 0
      0 ∅ le_rfl (by simp)
    s hn hcs fuel (fun i p => topRest prims parameter p.1 p.2) _ δ hδ 0
      fun outs Ks' s' houts hKs' hcs' hn' hle' => ?_
  dsimp only
  obtain ⟨h₀, hg₀, ha₀⟩ : ∃ h₀, Good prims h₀ ∧ Agrees h₀ s' := ⟨hashOf prims s', good_hashOf prims
      s', agrees_hashOf prims hn'⟩
  set W := topJobs.map fun job => D prims h₀ (roEvalJob prims circuits parameter seeds job)
    with hW
  have hfold : outs.foldlM (fun acc batch => batch.map (acc ++ ·)) [] = some W := by
    rw [houts h₀ s' hg₀ le_rfl ha₀]
    have := foldlM_some_append ((chunks settings.batchSize topJobs).map fun js =>
      js.map fun job => D prims h₀ (roEvalJob prims circuits parameter seeds job)) []
    simp only [List.map_map, Function.comp_def] at this
    rw [this, List.nil_append, flatten_chunks_map _ hsize]
  simp only [topRest, hfold]
  refine common_value_step prims F reply fuel _ _ _ s' hn' 0 fun v s'' hv hn'' hle'' => ?_
  rw [honestRounds_pure]
  obtain ⟨h₁, hg₁, ha₁⟩ : ∃ h₁, Good prims h₁ ∧ Agrees h₁ s'' := ⟨hashOf prims s'', good_hashOf
      prims s'', agrees_hashOf prims hn''⟩
  have hW₁ : W = topJobs.map fun job => D prims h₁ (roEvalJob prims circuits parameter seeds job) := by
    have e₀ := houts h₀ s' hg₀ le_rfl ha₀
    have e₁ := houts h₁ s'' hg₁ hle'' ha₁
    rw [e₀] at e₁
    have := congrArg (fun L => (L.map fun o => o.getD []).flatten) e₁
    simp only [List.map_map, Function.comp_def, Option.getD_some, flatten_chunks_map _
        hsize] at this
    exact this
  have ho₁ := ho h₁ s'' hg₁ (hle'.trans hle'') ha₁
  rw [ceremonyAt_top prims circuits parameter seeds h₁ held, ← hW₁, ← hv h₁ s'' hg₁ le_rfl
      ha₁] at ho₁
  rw [ho₁] at hev
  simp [hev]

end TopBody

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section Framed

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

/-- The computations of `H` and `PRG` that keep the coin entries, as a monad. -/
structure Framed (α : Type) where
  /-- The computation. -/
  val : OracleComp (RoSpec hs C) α
  frame : FrameR prims val

theorem Framed.ext' {α : Type} {x y : Framed prims α} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Monad (Framed prims) where
  pure b := ⟨pure b, FrameR.pure b⟩
  bind x f := ⟨x.val >>= fun b => (f b).val, x.frame.bind fun b => (f b).frame⟩

instance : LawfulMonad (Framed prims) := LawfulMonad.mk'
  (id_map := fun x => Framed.ext' prims (by
    change (x.val >>= fun b => pure (id b)) = x.val
    simp))
  (pure_bind := fun x f => Framed.ext' prims (by
    change (pure x >>= fun b => (f b).val) = (f x).val
    simp))
  (bind_assoc := fun x f g => Framed.ext' prims (by
    change ((x.val >>= fun b => (f b).val) >>= fun c => (g c).val) =
      x.val >>= fun b => ((f b).val >>= fun c => (g c).val)
    simp))

theorem Framed.val_pure {α : Type} (b : α) : Framed.val (pure b : Framed prims α) = pure b := rfl

theorem Framed.val_bind {α β : Type} (x : Framed prims α) (f : α → Framed prims β) :
    Framed.val (x >>= f) = Framed.val x >>= fun b => Framed.val (f b) := rfl

/-- The lanes hash of `H` on the arrays of the scheme, and a constant on the others. -/
def safeLanes (input : Array UInt64) : OracleComp (RoSpec hs C) Hash.Keccak.Lanes4 :=
  if ∃ (a b c d : UInt64) (rest : List UInt64), d.toUInt8 ≠ 95 ∧ input = ⟨a :: b :: c :: d :: rest⟩
  then roLanes prims input else pure default

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem lanesAgree_safeLanes : LanesAgree (roLanes prims) (safeLanes prims) :=
  fun a b c d rest hd => ite_eq_left ⟨a, b, c, d, rest, hd, rfl⟩

theorem FrameR.safeLanes (input : Array UInt64) : FrameR prims (safeLanes prims input) := by
  unfold ThresholdLeanXmssSecurity.safeLanes
  split_ifs with hsafe
  · obtain ⟨a, b, c, d, rest, hd, rfl⟩ := hsafe
    refine (FrameR.hashQuery ?_).map _
    rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> exact prims.lanesCell_ne_setupCell _ _ _ _ _ _ hd h
  · exact FrameR.pure _

theorem FrameR.roPrf (seed : Seed) (x : Tsig.Point) : FrameR prims (roPrf prims seed x) :=
  (FrameR.hashQuery (by
    rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> exact prims.prfCell_ne_setupCell _ _ _ h)).map _

theorem FrameR.roMask (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    FrameR prims (roMask prims key x message J) :=
  (FrameR.hashQuery (by
    rintro (⟨k, idx, h⟩ | ⟨t, ρ, v, h⟩) <;> exact prims.maskCell_ne_setupCell _ _ _ _ _ h)).map _

/-- The signing calls with the lanes hash on the arrays of the scheme, as framed computations. -/
def framedTsig : Tsig.Hash C (Framed prims) where
  lanes input := ⟨safeLanes prims input, FrameR.safeLanes prims input⟩
  prf seed x := ⟨roPrf prims seed x, FrameR.roPrf prims seed x⟩
  mask key x message J := ⟨roMask prims key x message J, FrameR.roMask prims key x message J⟩

theorem framedTsig_lanes (input : Array UInt64) :
    Framed.val ((framedTsig prims).lanes input) = safeLanes prims input := by
  simp only [framedTsig]

theorem Framed.val_map {α β : Type} (f : α → β) (x : Framed prims α) :
    Framed.val (f <$> x) = f <$> Framed.val x := by
  change (x.val >>= fun a => pure (f a)) = f <$> x.val
  rw [map_eq_bind_pure_comp]; rfl

variable (circuits : Circuits) (settings : Settings)

theorem FrameR.roEvalJob (parameter : PublicParam) (seeds : C.Term → Seed) (job : Job) :
    FrameR prims (roEvalJob prims circuits parameter seeds job) := by
  unfold ThresholdLeanXmssSecurity.roEvalJob Tsig.F
  exact (FrameR.mapM _ (fun x => (FrameR.mapM _ (fun T => FrameR.roPrf prims _ _) _).bind
    fun _ => FrameR.pure _) _).bind fun _ => FrameR.pure _

/-- The dealer keeps the coin entries: its lanes calls are on the arrays of the scheme. -/
theorem frame_roDealerCeremony (parameter : PublicParam) (seeds : C.Term → Seed)
    (held : HeldTop) (tree : Tree) :
    FrameR prims (roDealerCeremony prims circuits settings parameter seeds held tree) := by
  let g : ∀ {β : Type}, WriterT (List (List (List Bit))) (Framed prims) β →
      WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β :=
    fun x => WriterT.mk (Framed.val x.run)
  have g_pure : ∀ {β : Type} (b : β), g (pure b) = pure b := fun b => rfl
  have g_bind : ∀ {β γ : Type} (x : WriterT (List (List (List Bit))) (Framed prims) β)
      (f : β → WriterT (List (List (List Bit))) (Framed prims) γ),
      g (x >>= f) = g x >>= fun b => g (f b) := fun x f => by
    simp only [g, WriterT.run_bind', Framed.val_bind, Framed.val_map]; rfl
  have g_lift : ∀ {β : Type} (x : Framed prims β),
      g (liftM x) = liftM (Framed.val x) := fun x => by
    simp only [g, WriterT.run_liftM, Framed.val_map]; rfl
  have hL : LanesAgree (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      (liftM oa : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β))
        (roTsig prims)).lanes
      (fun input => liftM (safeLanes prims input)) := fun a b c d rest hd => by
    simp only [mapHash, roTsig]
    rw [lanesAgree_safeLanes prims a b c d rest hd]
  unfold ThresholdLeanXmssSecurity.roDealerCeremony
  rw [← ceremonyOutput_withLanes hL]
  let runF : List Job → WriterT (List (List (List Bit))) (Framed prims)
      (Option (List (List Bit))) := fun jobs => do
    let outputs ← liftM (show Framed prims (List (List Bit)) from
      ⟨jobs.mapM (roEvalJob prims circuits parameter seeds),
        FrameR.mapM _ (fun job => FrameR.roEvalJob prims circuits parameter seeds job) _⟩)
    tell [outputs]
    pure (some outputs)
  have key : ceremonyOutput { mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      (liftM oa : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β)) (roTsig prims)
        with lanes := fun input => liftM (safeLanes prims input) } parameter
      (batched settings.batchSize fun jobs => do
        let outputs ← liftM (jobs.mapM (roEvalJob prims circuits parameter seeds))
        tell [outputs]
        pure (some outputs)) held tree =
      g (ceremonyOutput (mapHash (fun {β : Type} (x : Framed prims β) =>
        (liftM x : WriterT (List (List (List Bit))) (Framed prims) β)) (framedTsig prims))
        parameter (batched settings.batchSize runF) held tree) := by
    have hH : mapHash (fun {β : Type} => g (β := β)) (mapHash (fun {β : Type} (x : Framed prims β) =>
        (liftM x : WriterT (List (List (List Bit))) (Framed prims) β)) (framedTsig prims)) =
        { mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
          (liftM oa : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) β)) (roTsig prims)
          with lanes := fun input => liftM (safeLanes prims input) } := by
      simp only [mapHash, Tsig.Hash.mk.injEq]
      exact ⟨funext fun x => by rw [g_lift, framedTsig_lanes],
        funext fun x => funext fun y => g_lift ((framedTsig prims).prf x y),
        funext fun x => funext fun y => funext fun z => funext fun w =>
          g_lift ((framedTsig prims).mask x y z w)⟩
    have hR : ∀ jobs, g (runF jobs) = (do
        let outputs ← liftM (jobs.mapM (roEvalJob prims circuits parameter seeds))
        tell [outputs]
        pure (some outputs) : WriterT (List (List (List Bit))) (OracleComp (RoSpec hs C)) _) :=
      fun jobs => by
        simp only [runF, g_bind, g_pure]
        erw [g_lift]
        rfl
    rw [ceremonyOutput_map_monad g g_pure g_bind, hH]
    simp only [batched_map_monad g g_pure g_bind, hR]
  rw [key]
  exact (ceremonyOutput _ parameter (batched settings.batchSize runF) held tree).run.frame

end Framed

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section BottomBody

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

/-- The local steps of a ceremony, as lifted oracle steps. -/
abbrev stepLift {κ : Type} {G : OracleSpec κ} {β : Type} (oa : OracleComp (RoSpec hs C) β) :
    StateT (ℕ × ℕ) (PartyM (RoSpec hs C) C E G) β :=
  StateT.lift (oracleStep oa)

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem stepLift_pure {κ : Type} {G : OracleSpec κ} {β : Type} (b : β) :
    stepLift (hs := hs) (C := C) (E := E) (G := G) (pure b) = pure b := by
  ext st; simp [StateT.run_lift, oracleStep_pure]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem stepLift_bind {κ : Type} {G : OracleSpec κ} {β γ : Type}
    (x : OracleComp (RoSpec hs C) β) (g : β → OracleComp (RoSpec hs C) γ) :
    stepLift (C := C) (E := E) (G := G) (x >>= g) = stepLift x >>= fun b => stepLift (g b) := by
  ext st; simp [StateT.run_lift, oracleStep_bind, StateT.run_bind]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem ceremonyHash_eq_roTsig {κ : Type} {G : OracleSpec κ} :
    ceremonyHash (E := E) (G := G) prims.hash =
      mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => stepLift (E := E) (G := G) oa)
        (roTsig prims) := by
  simp only [ceremonyHash, mapHash, roTsig, Tsig.Hash.mk.injEq]
  refine ⟨funext fun x => ?_, funext fun x => funext fun y => ?_,
    funext fun x => funext fun y => funext fun z => funext fun w => ?_⟩
  · rw [stepLift, oracleStep, ← liftStreams_lanes]
  · rw [stepLift, oracleStep, ← liftStreams_prf]
  · rw [stepLift, oracleStep, ← liftStreams_mask]

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem findCodeword_stepLift {κ : Type} {G : OracleSpec κ} (T : Tsig.Hash C (OracleComp (RoSpec hs C)))
    (parameter : PublicParam)
    (layer : Layer) (e : UInt32) (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    Internal.findCodeword (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      stepLift (E := E) (G := G) oa) T).lanes parameter layer e msg base c fuel =
        stepLift (Internal.findCodeword T.lanes parameter layer e msg base c fuel) :=
  (findCodeword_map_monad (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
    stepLift (E := E) (G := G) oa) stepLift_pure stepLift_bind T.lanes parameter layer e msg base c
      fuel).symm

omit [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] in
theorem layerRoot_stepLift {κ : Type} {G : OracleSpec κ} (T : Tsig.Hash C (OracleComp (RoSpec hs C)))
    (parameter : PublicParam)
    (layer : Layer) (e : ℕ) (msg : Array UInt64) (sig : LayerSignature) :
    layerRoot (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      stepLift (E := E) (G := G) oa) T).lanes parameter layer e msg sig =
      stepLift (layerRoot T.lanes parameter layer e msg sig) :=
  (layerRoot_map_monad (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
    stepLift (E := E) (G := G) oa) stepLift_pure stepLift_bind T.lanes parameter layer e msg
      sig).symm

/-- The bottom tree before its signature, from the opened values of its first ceremony. -/
def unsignedOf (outputs : List (List Bit)) : Tsig.BottomTree :=
  ⟨(bottomOpened outputs).1, (bottomOpened outputs).2.1, ⟨0, 0⟩, ⟨⟨0, 0⟩, Vector.replicate V ⟨0, 0⟩,
    Vector.replicate LAYER_HEIGHT ⟨0, 0⟩⟩⟩

/-- The layer signature of top key `b` from the opened values of the signature ceremony. -/
def signatureOf (randomizer : Randomizer) (values : List (List Bit))
    (path : Vector Digest LAYER_HEIGHT) : LayerSignature :=
  ⟨randomizer, Vector.ofFn fun l => digestAt (values.getD l.val []) 0, path⟩

/-- A bottom tree after the batches of its signature ceremony. -/
def bottomRest2 (parameter : PublicParam) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (outputs : List (List Bit)) (root : Digest) (randomizer : Randomizer)
    (outs : List (Option (List (List Bit)))) : PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match outs.foldlM (fun acc batch => batch.map (acc ++ ·)) [] with
  | some values =>
      oracleStep (heldPath (roTsig prims) parameter held b) >>= fun path =>
      oracleStep (layerRoot (roTsig prims).lanes parameter .top b.val root.toArray
        (signatureOf randomizer values path)) >>= fun topRoot =>
      if topRoot ≠ some held.root then failure else
      pure (.bottom ⟨(bottomOpened outputs).1, (bottomOpened outputs).2.1, root,
        signatureOf randomizer values path⟩)
  | none => failure

/-- A bottom tree after its first ceremony.
`signRun` is the signature ceremony at a codeword, from the counters that the first ceremony
leaves. -/
def bottomRest (parameter : PublicParam) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (signRun : Vector (Fin CHAIN_LENGTH) V → ℕ × ℕ →
      PartyM (RoSpec hs C) C E RealSpec (List (Option (List (List Bit))) × (ℕ × ℕ)))
    (outs : List (Option (List (List Bit)))) (st : ℕ × ℕ) :
    PartyM (RoSpec hs C) C E RealSpec TreeOutput :=
  match outs.foldlM (fun acc batch => batch.map (acc ++ ·)) [] with
  | some outputs =>
      oracleStep (Tsig.treeRoot (roTsig prims) parameter .bottom (unsignedOf outputs).ends b.val) >>=
        fun root => oracleStep ((roTsig prims).lanes (thInput parameter (.rnd .top (topKey b))
          ((bottomOpened outputs).2.2.toArray ++ root.toArray))) >>= fun lanes =>
        oracleStep (Internal.findCodeword (roTsig prims).lanes parameter .top (topKey b)
          root.toArray (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS) >>= fun found =>
        match found with
          | some (randomizer, x) => signRun x st >>= fun p =>
              bottomRest2 prims parameter held b outputs root randomizer p.1
          | none => failure
  | none => failure

/-- The signature ceremony of bottom tree `b` at operator `i` on dealt keys, namely its own PRSS
setup and then its batches from the counters `st`. -/
def signRun (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (b : Fin (2 ^ LAYER_HEIGHT)) (i : C.Party) (x : Vector (Fin CHAIN_LENGTH) V) (st : ℕ × ℕ) :
    PartyM (RoSpec hs C) C E RealSpec (List (Option (List (List Bit))) × (ℕ × ℕ)) :=
  prssSetup prims.hash i >>= fun prss => ((chunks settings.batchSize (signJobs b x)).mapM
      (realBatch prims.hash K circuits settings.mode
    ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run st

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a bottom tree are the PRSS setup and the batches of the first ceremony, the
local steps, and then the signature ceremony with its own PRSS setup. -/
theorem newTree_bottom (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT)) (i : C.Party) :
    (newTree prims.hash K circuits settings i (dealtKeys parameter seeds pairKeys i) held
        (.bottom b) : PartyM (RoSpec hs C) C E RealSpec TreeOutput) =
      prssSetup prims.hash i >>= fun prss => ((chunks settings.batchSize (bottomJobs b)).mapM
          (realBatch prims.hash K circuits settings.mode
        ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run (0, 0) >>= fun p =>
          bottomRest prims parameter held b
            (signRun prims K circuits settings parameter seeds pairKeys b i) p.1 p.2 := by
  unfold newTree newTreeWith
  rw [ceremonyHash_eq_roTsig]
  simp only [ceremonyOutput]
  rw [StateT.run'_eq, StateT.run_bind]
  simp only [ceremonyRun_run, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun prss => bind_congr fun p => ?_
  unfold bottomRest
  split
  · rename_i outputs heq
    rw [heq]
    have hd : (dealtKeys parameter seeds pairKeys i).publicParam = parameter := rfl
    have hml : (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
        stepLift (E := E) (G := RealSpec) oa) (roTsig prims)).lanes =
        fun x => stepLift (E := E) (G := RealSpec) ((roTsig prims).lanes x) := rfl
    simp only [hd, ← ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => stepLift (E := E) (G := RealSpec) oa)
      stepLift_pure stepLift_bind, ← heldPath_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => stepLift (E := E) (G := RealSpec) oa)
      stepLift_pure stepLift_bind, findCodeword_stepLift, layerRoot_stepLift]
    simp only [hml]
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind, stepLift]
    refine bind_congr fun root => ?_
    refine bind_congr fun lanes => ?_
    refine bind_congr fun found => ?_
    rcases found with _ | ⟨randomizer, x⟩
    · simp only [StateT.run_pure, map_pure, pure_bind]
    · simp only [StateT.run_bind, bind_assoc, map_bind, ceremonyRun_run, signRun, pure_bind]
      refine bind_congr fun prss' => bind_congr fun q => ?_
      unfold bottomRest2
      split
      · rename_i values heq'
        rw [heq']
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine bind_congr fun path => ?_
        refine bind_congr fun topRoot => ?_
        split_ifs <;> simp only [StateT.run_pure, map_pure, pure_bind]; rfl
      · rename_i hne'
        simp only [StateT.run_pure, map_pure, pure_bind]
        split
        · rename_i o h
          exact absurd h (hne' o)
        · rfl
  · rename_i hne
    simp only [StateT.run_pure, map_pure, pure_bind]
    split
    · rename_i o h
      exact absurd h (hne o)
    · rfl

/-- The ceremonies of a tree at operator `i` after its first PRSS setup with the keys `prss`. -/
def treeRest (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (held : HeldTop) : Tree → C.Party → PrssKeys C → PartyM (RoSpec hs C) C E RealSpec TreeOutput
  | .top, i, prss => ((chunks settings.batchSize topJobs).mapM (realBatch prims.hash K circuits
      settings.mode ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run
          (0, 0) >>= fun p => topRest prims parameter p.1 p.2
  | .bottom b, i, prss =>
      ((chunks settings.batchSize (bottomJobs b)).mapM (realBatch prims.hash K circuits
        settings.mode ⟨i, dealtKeys parameter seeds pairKeys i, prss⟩ parameter)).run (0, 0) >>=
        fun p => bottomRest prims parameter held b
          (signRun prims K circuits settings parameter seeds pairKeys b i) p.1 p.2

omit [Fintype E] [DecidableEq E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The ceremonies of a tree on dealt keys start with one PRSS setup. -/
theorem newTree_eq (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (held : HeldTop) (tree : Tree) (i : C.Party) :
    (newTree prims.hash K circuits settings i (dealtKeys parameter seeds pairKeys i) held tree :
        PartyM (RoSpec hs C) C E RealSpec TreeOutput) =
      prssSetup prims.hash i >>= treeRest prims K circuits settings parameter seeds pairKeys held
        tree i := by
  cases tree with
  | top => exact newTree_top prims K circuits settings parameter seeds pairKeys held i
  | bottom b => exact newTree_bottom prims K circuits settings parameter seeds pairKeys held b i

end BottomBody

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section BottomFrames

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C)

theorem safeTsig_eq : { roTsig prims with lanes := safeLanes prims } =
    mapHash (fun {β : Type} (x : Framed prims β) => Framed.val x) (framedTsig prims) := by
  simp only [mapHash, Tsig.Hash.mk.injEq]
  exact ⟨funext fun x => (framedTsig_lanes prims x).symm, rfl, rfl⟩

theorem frame_treeRoot (parameter : PublicParam) (layer : Layer) (ends : ℕ → Vector Digest V)
    (j : ℕ) : FrameR prims (Tsig.treeRoot (roTsig prims) parameter layer ends j) := by
  rw [← treeRoot_withLanes (L := safeLanes prims) (lanesAgree_safeLanes prims), safeTsig_eq,
    ← ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad
      (fun {β : Type} (x : Framed prims β) => Framed.val x) (Framed.val_pure prims)
      (Framed.val_bind prims)]
  exact Framed.frame _

theorem frame_lanes_thInput (parameter : PublicParam) (address : Address)
    (payload : Array UInt64) :
    FrameR prims ((roTsig prims).lanes (thInput parameter address payload)) := by
  rw [show (roTsig prims).lanes (thInput parameter address payload) =
    safeLanes prims (thInput parameter address payload) from
      ((lanesAgree_safeLanes prims).thInput_eq parameter address payload).symm]
  exact FrameR.safeLanes prims _

theorem frame_findCodeword (parameter : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    FrameR prims (Internal.findCodeword (roTsig prims).lanes parameter layer e msg base c fuel) := by
  rw [show Internal.findCodeword (roTsig prims).lanes parameter layer e msg base c fuel =
    Internal.findCodeword (safeLanes prims) parameter layer e msg base c fuel from
      ((lanesAgree_safeLanes prims).findCodeword_eq parameter layer e msg base c fuel).symm]
  have hval := findCodeword_map_monad (fun {β : Type} (x : Framed prims β) => Framed.val x)
    (Framed.val_pure prims) (Framed.val_bind prims) (framedTsig prims).lanes parameter layer e msg
      base c fuel
  have hl : (fun x => Framed.val ((framedTsig prims).lanes x)) = safeLanes prims :=
    funext (framedTsig_lanes prims)
  rw [hl] at hval
  rw [← hval]
  exact Framed.frame _

end BottomFrames

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset
open ThresholdLeanXmss.Reduction.MapMonad (mapHash mapM_map_monad)

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section BottomValues

attribute [local irreducible] D

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (circuits : Circuits)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem findCodeword_D (h : (t : ι) → hs.Range t) (T : Tsig.Hash C (OracleComp (RoSpec hs C)))
    (parameter : PublicParam) (layer : Layer) (e : UInt32) (msg : Array UInt64) (base : Randomizer)
    (c fuel : ℕ) :
    Internal.findCodeword (m := Id) (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      (D prims h oa : Id β)) T).lanes parameter layer e msg base c fuel =
        D prims h (Internal.findCodeword T.lanes parameter layer e msg base c fuel) :=
  (findCodeword_map_monad (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl) T.lanes parameter layer e msg
      base c fuel).symm

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem layerRoot_D (h : (t : ι) → hs.Range t) (T : Tsig.Hash C (OracleComp (RoSpec hs C)))
    (parameter : PublicParam) (layer : Layer) (e : ℕ) (msg : Array UInt64) (sig : LayerSignature) :
    layerRoot (m := Id) (mapHash (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) =>
      (D prims h oa : Id β)) T).lanes parameter layer e msg sig =
      D prims h (layerRoot T.lanes parameter layer e msg sig) :=
  (layerRoot_map_monad (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
    (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl) T.lanes parameter layer e msg
      sig).symm

/-- The end of the clear bottom tree `b` after its randomizer search, with `H` fixed to `h`. -/
def bottomResult (parameter : PublicParam) (seeds : C.Term → Seed) (h : (t : ι) → hs.Range t)
    (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT)) (outputs : List (List Bit)) (root : Digest)
    (found : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V)) : Id (Option TreeOutput) := do
  let some (randomizer, x) ← (found : Id _) | pure none
  let some values ← (evalRun prims circuits parameter seeds h (signJobs b x) : Id _) | pure none
  let path ← (D prims h (heldPath (roTsig prims) parameter held b) : Id _)
  let signature : LayerSignature := ⟨randomizer, Vector.ofFn fun l => digestAt
      (values.getD l.val []) 0, path⟩
  let topRoot ← (D prims h (layerRoot (roTsig prims).lanes parameter .top b.val root.toArray
    signature) : Id _)
  if topRoot ≠ some held.root then pure none else
  pure (some (.bottom ⟨(bottomOpened outputs).1, (bottomOpened outputs).2.1, root, signature⟩))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem ceremonyAt_bottom_values (parameter : PublicParam) (seeds : C.Term → Seed)
    (h : (t : ι) → hs.Range t) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
    (outputs : List (List Bit)) (root : Digest) (lanes : Hash.Keccak.Lanes4)
    (found : Option (Randomizer × Vector (Fin CHAIN_LENGTH) V))
    (hw : outputs = (bottomJobs b).map fun job => D prims h (roEvalJob prims circuits parameter
      seeds job))
    (hr : root = D prims h (Tsig.treeRoot (roTsig prims) parameter .bottom (unsignedOf outputs).ends
      b.val))
    (hl : lanes = D prims h ((roTsig prims).lanes (thInput parameter (.rnd .top (topKey b))
      ((bottomOpened outputs).2.2.toArray ++ root.toArray))))
    (hg : found = D prims h (Internal.findCodeword (roTsig prims).lanes parameter .top (topKey b)
      root.toArray (halfOf 0 lanes) 0 MAX_RANDOMIZER_TRIALS)) :
    ceremonyAt prims circuits parameter seeds h held (.bottom b) =
      bottomResult prims circuits parameter seeds h held b outputs root found := by
  unfold ceremonyAt tsigAt
  simp only [ceremonyOutput, ← ThresholdLeanXmss.Reduction.MapMonad.treeRoot_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
      (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl),
    ← heldPath_map_monad
      (fun {β : Type} (oa : OracleComp (RoSpec hs C) β) => (D prims h oa : Id β))
      (fun _ => by rw [D_pure]; rfl) (fun _ _ => by rw [D_bind]; rfl),
    findCodeword_D, layerRoot_D]
  rw [evalRun_eq, ← hw]
  subst hr hl hg
  rfl

theorem chunks_outputs {β : Type} (size : ℕ) (hsize : 0 < size) (jobs : List Job) (f : Job → β) :
    ((chunks size jobs).map fun js => some (js.map f)).foldlM (fun acc batch => batch.map
        (acc ++ ·)) [] =
      some (jobs.map f) := by
  have := foldlM_some_append ((chunks size jobs).map fun js => js.map f) []
  simp only [List.map_map, Function.comp_def] at this
  rw [this, List.nil_append, flatten_chunks_map _ hsize]

variable {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (K : Constants C E) (settings : Settings)

theorem bottom_body_bound [Nonempty C.Party] {L R : Type} (F : Functionality
    (RoSpec hs C) C PEmpty PEmpty L R) (reply : L → R)
    (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) (held : HeldTop) (b : Fin (2 ^ LAYER_HEIGHT))
        (o₀ : Option TreeOutput)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s)
    (ho : ∀ h s', Good prims h → s ≤ s' → Agrees h s' → o₀ = ceremonyAt prims circuits parameter
        seeds h held (.bottom b))
    (event : (C.Party → Option TreeOutput) → Prop) (hev : ¬ event fun _ => o₀)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (hsize : 0 < settings.batchSize) (fuel Y : ℕ) (ε : ℝ≥0∞)
    (hY : ∀ x, ((chunks settings.batchSize (signJobs b x)).map
        (batchRounds circuits settings.mode parameter)).sum ≤ Y)
    (hε : ∀ x, chunksCost circuits E parameter
      (((chunks settings.batchSize (bottomJobs b)).map fun js => checkKeys
          (batchCount circuits parameter js)).sum)
      (chunks settings.batchSize (signJobs b x)) ≤ ε) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((chunks settings.batchSize (bottomJobs b)).mapM
          (realBatch prims.hash K circuits settings.mode
        (prssCtx (dealtKeys parameter seeds pairKeys) kT kP i) parameter)).run (0, 0) >>= fun p =>
          bottomRest prims parameter held b
            (signRun prims K circuits settings parameter seeds pairKeys b i) p.1 p.2) >>=
        hybridHonestRounds F reply (fuel + Y + 3 + ((chunks settings.batchSize (bottomJobs b)).map
          (batchRounds circuits settings.mode parameter)).sum))).run' s}[event z] ≤
      δ * (chunksCost circuits E parameter 0 (chunks settings.batchSize (bottomJobs b)) + ε) := by
  rw [mul_add]
  refine chunks_step prims K circuits settings.mode F reply parameter seeds pairKeys kT kP _ 0 0 0
      0 ∅ le_rfl (by simp)
    s hn hcs (fuel + Y + 3) (fun i p => bottomRest prims parameter held b
      (signRun prims K circuits settings parameter seeds pairKeys b i) p.1 p.2)
      _ δ hδ (δ * ε) fun outs Ks₁ s₁ houts hKs₁ hs₁ hn₁ hle₁ => ?_
  dsimp only
  let h₁ := hashOf prims s₁
  have hg₁ := good_hashOf prims s₁
  have ha₁ := agrees_hashOf prims hn₁
  set W := (bottomJobs b).map fun job => D prims h₁ (roEvalJob prims circuits parameter seeds job)
    with hW
  have hfold : outs.foldlM (fun acc batch => batch.map (acc ++ ·)) [] = some W := by
    rw [houts h₁ s₁ hg₁ le_rfl ha₁, chunks_outputs _ hsize]
  have hW' : ∀ h s', Good prims h → s₁ ≤ s' → Agrees h s' →
      W = (bottomJobs b).map fun job => D prims h (roEvalJob prims circuits parameter seeds job) := by
    intro h s' hg hle ha
    have hf := hfold
    rw [houts h s' hg hle ha, chunks_outputs _ hsize] at hf
    exact (Option.some.inj hf).symm
  simp only [bottomRest, hfold]
  refine common_step prims F reply (fuel + Y + 3) _ (frame_treeRoot prims _ _ _ _) _ _ s₁ hn₁
    (δ * ε) fun root s₂ hr hn₂ hle₂ hfr₂ => ?_
  refine common_step prims F reply (fuel + Y + 3) _ (frame_lanes_thInput prims _ _ _) _ _ s₂ hn₂
    (δ * ε) fun lanes s₃ hl hn₃ hle₃ hfr₃ => ?_
  refine common_step prims F reply (fuel + Y + 3) _ (frame_findCodeword prims _ _ _ _ _ _ _) _ _
    s₃ hn₃ (δ * ε) fun found s₄ hg hn₄ hle₄ hfr₄ => ?_
  have ho₄ : ∀ h s', Good prims h → s₄ ≤ s' → Agrees h s' →
      o₀ = bottomResult prims circuits parameter seeds h held b W root found := by
    intro h s' hgood hle ha
    rw [ho h s' hgood (hle₁.trans (hle₂.trans (hle₃.trans (hle₄.trans hle)))) ha]
    exact ceremonyAt_bottom_values prims circuits parameter seeds h held b W root lanes found
      (hW' h s' hgood (hle₂.trans (hle₃.trans (hle₄.trans hle))) ha)
      (hr h s' hgood (hle₃.trans (hle₄.trans hle)) ha)
      (hl h s' hgood (hle₄.trans hle) ha) (hg h s' hgood hle ha)
  rcases found with _ | ⟨randomizer, x⟩
  · have ho' : o₀ = none :=
      (ho₄ (hashOf prims s₄) s₄ (good_hashOf prims s₄) le_rfl (agrees_hashOf prims hn₄)).trans rfl
    rw [ho'] at hev
    rw [honestRounds_failure]
    simp [hev]
  · have hs₄ := cacheOK_of_frame (cacheOK_of_frame (cacheOK_of_frame hs₁ hfr₂) hfr₃) hfr₄
    have hfuel : fuel + Y + 3 = (fuel + (Y - ((chunks settings.batchSize (signJobs b x)).map
        (batchRounds circuits settings.mode parameter)).sum)) +
          ((chunks settings.batchSize (signJobs b x)).map
              (batchRounds circuits settings.mode parameter)).sum + 3 := by
      have := hY x; omega
    rw [hfuel]
    simp only [signRun, bind_assoc]
    refine le_trans (setup_chunks_step prims K circuits F reply settings.mode parameter seeds
        pairKeys _
      _ _ _ _ Ks₁ le_rfl hKs₁ s₄ hn₄ hs₄ _ (fun _ p => bottomRest2 prims parameter held b W root
          randomizer p.1)
        _ δ hδ 0 fun vals Ks₅ s₅ hvals hKs₅ hs₅ hn₅ hle₅ => ?_)
            (by simpa using mul_le_mul_of_nonneg_left (hε x) zero_le)
    dsimp only
    let h₅ := hashOf prims s₅
    set Vs := (signJobs b x).map fun job => D prims h₅
        (roEvalJob prims circuits parameter seeds job) with hVs
    have hvfold : vals.foldlM (fun acc batch => batch.map (acc ++ ·)) [] = some Vs := by
      rw [hvals h₅ s₅ (good_hashOf prims s₅) le_rfl (agrees_hashOf prims hn₅), chunks_outputs _
          hsize]
    have hV' : ∀ h s', Good prims h → s₅ ≤ s' → Agrees h s' →
        Vs = (signJobs b x).map fun job => D prims h (roEvalJob prims circuits parameter seeds
            job) := by
      intro h s' hg hle ha
      have hf := hvfold
      rw [hvals h s' hg hle ha, chunks_outputs _ hsize] at hf
      exact (Option.some.inj hf).symm
    simp only [bottomRest2, hvfold]
    refine common_value_step prims F reply _ _ _ _ s₅ hn₅ 0 fun path s₆ hp hn₆ hle₆ => ?_
    refine common_value_step prims F reply _ _ _ _ s₆ hn₆ 0 fun topRoot s₇ ht hn₇ hle₇ => ?_
    let h₇ := hashOf prims s₇
    have hgood := good_hashOf prims s₇
    have ha := agrees_hashOf prims hn₇
    have ho' := ho₄ h₇ s₇ hgood (hle₅.trans (hle₆.trans hle₇)) ha
    have hpath := hp h₇ s₇ hgood hle₇ ha
    have htop := ht h₇ s₇ hgood le_rfl ha
    have hval := hV' h₇ s₇ hgood (hle₆.trans hle₇) ha
    unfold bottomResult at ho'
    simp only [id_bind_eq_apply, id_pure_eq] at ho'
    rw [evalRun_eq, ← hval] at ho'
    simp only [] at ho'
    erw [← hpath, ← htop] at ho'
    by_cases hbad : topRoot ≠ some held.root
    · rw [ite_eq_left hbad] at ho'
      simp only [ite_eq_left hbad]
      rw [ho'] at hev
      rw [honestRounds_failure]
      simp [hev]
    · rw [ite_eq_right hbad] at ho'
      simp only [hbad, ite_false]
      rw [honestRounds_pure]
      rw [ho'] at hev
      simp only [signatureOf]
      simpa using hev

end BottomValues

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable

section IdealValue

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] (prims : Primitives hs C) (circuits : Circuits) (settings : Settings)

theorem idealTree_value (parameter : PublicParam) (seeds : C.Term → Seed) (held : HeldTop)
    (tree : Tree)
    (hsize : 0 < settings.batchSize) (s : hs.QueryCache) (hn : NoMpc prims s)
        (hcs : CacheOK prims ∅ 0 s) (z)
    (hz : z ∈ support ((simulateQ (prims.localAnswer) (idealTree prims circuits settings parameter
        seeds held tree)).run s)) :
    NoMpc prims z.2 ∧ CacheOK prims ∅ 0 z.2 ∧ ∃ o₀, z.1 = (fun _ => o₀) ∧
      ∀ h s', Good prims h → z.2 ≤ s' → Agrees h s' → o₀ = ceremonyAt prims circuits parameter
          seeds h held tree := by
  have hideal : idealTree prims circuits settings parameter seeds held tree =
      liftComp ((fun r (_ : C.Party) => r.1) <$>
        roDealerCeremony prims circuits settings parameter seeds held tree) (LocalSpec hs C) := by
    rw [idealTree, dealerCeremony_prgHash, liftComp_map]
  rw [hideal] at hz
  obtain ⟨hle, hn₀, hsupp⟩ := localRun_support _ s z hz
  have hn' := hn₀ hn
  have hfr : FrameL prims (liftComp ((fun r (_ : C.Party) => r.1) <$>
      roDealerCeremony prims circuits settings parameter seeds held tree) (LocalSpec hs C)) :=
    FrameL.liftComp ((frame_roDealerCeremony prims circuits settings parameter seeds held tree).map _)
  refine ⟨hn', cacheOK_of_frame hcs (hfr s z hz), ?_⟩
  have hval : ∀ h s', Good prims h → z.2 ≤ s' → Agrees h s' →
      z.1 = fun _ => ceremonyAt prims circuits parameter seeds h held tree := by
    intro h s' hg hle' ha
    have hv := hsupp h hg (ha.mono hle')
    simp only [simulateQ_fixedLocal_liftComp, D_map, support_pure,
        Set.mem_singleton_iff] at hv
    rw [D_roDealerCeremony prims circuits settings parameter seeds h held tree hsize] at hv
    exact hv
  let h₀ := hashOf prims z.2
  have heq := hval h₀ z.2 (good_hashOf prims z.2) le_rfl (agrees_hashOf prims hn')
  refine ⟨ceremonyAt prims circuits parameter seeds h₀ held tree, heq, ?_⟩
  intro h s' hg hle' ha
  have e := hval h s' hg hle' ha
  rw [heq] at e
  exact congrFun e ⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩

end IdealValue

end ThresholdLeanXmssSecurity

open OracleComp OracleSpec ThresholdLeanXmss ENNReal Finset

noncomputable section

namespace ThresholdLeanXmssSecurity

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Finset.univ D

section TreeBound

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι] [∀ t, SampleableType
    (hs.Range t)] {E : Type} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)

theorem treeRest_bound [Nonempty C.Party] {L R : Type} (F : Functionality
    (RoSpec hs C) C PEmpty PEmpty L R) (reply : L → R)
    (parameter : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (kT : C.Term → Seed) (kP : C.Pair → Seed) (held : HeldTop) (tree : Tree) (o₀ : Option TreeOutput)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s)
    (ho : ∀ h s', Good prims h → s ≤ s' → Agrees h s' → o₀ = ceremonyAt prims circuits parameter
        seeds h held tree)
    (event : (C.Party → Option TreeOutput) → Prop) (hev : ¬ event fun _ => o₀)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (hsize : 0 < settings.batchSize) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => treeRest prims K circuits settings parameter seeds pairKeys held tree i
          (prssKeysOf kT kP i)) >>=
        hybridHonestRounds F reply (ceremonyBatches settings * maxBatch circuits settings
            (runRounds settings.mode) + 3))).run' s}[event z] ≤
      δ * chunksBudget E (maxBatch circuits settings fun js => halvings (tupleCount js))
          (treeBatches settings tree) 0 := by
  let M := maxBatch circuits settings (runRounds settings.mode)
  let H := maxBatch circuits settings fun js => halvings (tupleCount js)
  have hround := chunks_rounds_le circuits settings parameter
  have hhalves : ∀ b enc jobs,
      (jobs ∈ chunks settings.batchSize topJobs ∨ jobs ∈ chunks settings.batchSize (bottomJobs b) ∨
        jobs ∈ chunks settings.batchSize (signJobs b enc)) → halvings
            (batchCount circuits parameter jobs) ≤ H := by
    intro b enc jobs hj
    exact measure_le_maxBatch circuits settings (fun js => halvings
        (tupleCount js)) parameter b enc jobs hj
  cases tree with
  | top =>
    let js := chunks settings.batchSize topJobs
    let X := (js.map (batchRounds circuits settings.mode parameter)).sum
    have hx : X ≤ ceremonyBatches settings * M :=
      (hround 0 (Vector.replicate V (digit 0)) js (fun jobs hj => Or.inl hj)).trans
        (Nat.mul_le_mul_right M (treeBatches_le_ceremonyBatches settings .top))
    have hfuel : ceremonyBatches settings * M + 3 = (ceremonyBatches settings * M + 3 - X) + X :=
        by omega
    change Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((chunks settings.batchSize topJobs).mapM
          (realBatch prims.hash K circuits settings.mode
        (prssCtx (dealtKeys parameter seeds pairKeys) kT kP i) parameter)).run (0, 0) >>= fun p =>
          topRest (E := E) prims parameter p.1 p.2) >>=
        hybridHonestRounds F reply (ceremonyBatches settings * M + 3))).run' s}[event z] ≤ _
    rw [hfuel]
    refine (top_body_bound prims K circuits settings F reply parameter seeds pairKeys kT kP held o₀
        s hn hcs ho event hev δ hδ hsize
      (ceremonyBatches settings * M + 3 - X)).trans ?_
    exact mul_le_mul_of_nonneg_left (chunksCost_le_budget circuits parameter H js.length 0 js le_rfl
      (fun jobs hj => hhalves 0 (Vector.replicate V (digit 0)) jobs (Or.inl hj))) zero_le
  | bottom b =>
    let js := chunks settings.batchSize (bottomJobs b)
    let B := (chunks settings.batchSize (signJobs b (Vector.replicate V (digit 0)))).length
    let X := (js.map (batchRounds circuits settings.mode parameter)).sum
    let Y := B * M
    let c := (js.map fun jobs => checkKeys (batchCount circuits parameter jobs)).sum
    have hX : X ≤ js.length * M := hround b (Vector.replicate V (digit 0)) js (fun jobs hj => Or.inr
        (Or.inl hj))
    have hY : ∀ enc, ((chunks settings.batchSize (signJobs b enc)).map
        (batchRounds circuits settings.mode parameter)).sum ≤ Y := by
      intro enc
      have h := hround b enc (chunks settings.batchSize (signJobs b enc)) (fun jobs hj => Or.inr
          (Or.inr hj))
      rw [length_chunks_signJobs settings b b enc (Vector.replicate V (digit 0))] at h
      exact h
    have hXY : X + Y ≤ ceremonyBatches settings * M := by
      calc X + Y ≤ js.length * M + B * M := add_le_add hX le_rfl
        _ = (treeBatches settings (.bottom b)) * M := by
          change js.length * M + B * M = (js.length + B) * M
          ring
        _ ≤ _ := Nat.mul_le_mul_right M (treeBatches_le_ceremonyBatches settings (.bottom b))
    have hfuel : ceremonyBatches settings * M + 3 = (ceremonyBatches settings * M -
        (X + Y)) + Y + 3 + X := by omega
    change Pr{let z ← (simulateQ (prims.localAnswer)
      (honestStart (fun i => ((chunks settings.batchSize (bottomJobs b)).mapM
          (realBatch prims.hash K circuits settings.mode
        (prssCtx (dealtKeys parameter seeds pairKeys) kT kP i) parameter)).run (0, 0) >>= fun p =>
          bottomRest prims parameter held b (signRun prims K circuits settings parameter seeds pairKeys b i) p.1
              p.2) >>=
        hybridHonestRounds F reply (ceremonyBatches settings * M + 3))).run' s}[event z] ≤ _
    rw [hfuel]
    refine (bottom_body_bound (prims := prims) (K := K) (circuits := circuits)
        (settings := settings)
      F reply parameter seeds pairKeys kT kP held b o₀ s hn hcs ho event hev δ hδ hsize
          (ceremonyBatches settings * M - (X + Y)) Y
        (chunksBudget E H B c) hY ?_).trans ?_
    · intro enc
      exact chunksCost_le_budget circuits parameter H B c (chunks settings.batchSize
          (signJobs b enc))
        (le_of_eq (length_chunks_signJobs settings b b enc (Vector.replicate V (digit 0))))
        (fun jobs hj => hhalves b enc jobs (Or.inr (Or.inr hj)))
    · exact mul_le_mul_of_nonneg_left (chunksCost_prefix_budget circuits parameter H B js
        (fun jobs hj => hhalves b (Vector.replicate V (digit 0)) jobs (Or.inr (Or.inl hj)))) zero_le

theorem realTree_bound [Nonempty C.Party] (parameter : PublicParam) (seeds : C.Term → Seed)
    (pairKeys : C.Pair → Seed) (held : HeldTop) (tree : Tree) (o₀ : Option TreeOutput)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s)
    (ho : ∀ h s', Good prims h → s ≤ s' → Agrees h s' → o₀ = ceremonyAt prims circuits parameter
        seeds h held tree)
    (event : (C.Party → Option TreeOutput) → Prop) (hev : ¬ event fun _ => o₀)
    (δ : ℝ≥0∞) (hδ : event (fun _ => none) → 1 ≤ δ)
    (hsize : 0 < settings.batchSize) :
    Pr{let z ← (simulateQ (prims.localAnswer)
      (realTree prims K circuits settings held tree parameter seeds pairKeys)).run' s}[event z] ≤
      δ * chunksBudget E (maxBatch circuits settings fun js => halvings (tupleCount js))
          (treeBatches settings tree) 0 := by
  unfold realTree
  simp only [newTree_eq prims]
  rw [show setupRounds + ceremonyFuel circuits settings =
    (ceremonyBatches settings * maxBatch circuits settings (runRounds settings.mode) + 3) + 3 by
      unfold ceremonyFuel setupRounds; omega]
  refine setup_step prims (noFunctionality) (fun l => l.elim) _ _ _ s hn _
    fun kT kP s' hn' hle hfr => ?_
  exact treeRest_bound prims K circuits settings (noFunctionality) (fun l => l.elim)
    parameter seeds pairKeys kT kP held tree o₀ s' hn' (cacheOK_of_frame hcs hfr)
      (fun h s'' hg hle' ha => ho h s'' hg (hle.trans hle') ha) event hev δ hδ hsize

theorem jointTreeRun_bound [Nonempty C.Party] (held : HeldTop) (tree : Tree)
    (parameter : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) (hsize : 0 < settings.batchSize)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s) :
    Pr{let p ← jointTreeRun prims K circuits settings held tree parameter seeds pairKeys s}[p.1 ≠
        p.2] ≤
      chunksBudget E (maxBatch circuits settings fun js => halvings (tupleCount js))
          (treeBatches settings tree) 0 := by
  unfold jointTreeRun
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  obtain ⟨hn', hcs', o₀, heq, ho⟩ := idealTree_value prims circuits settings parameter seeds held
      tree hsize s hn hcs z hz
  have hbound := realTree_bound prims K circuits settings parameter seeds pairKeys held tree o₀ z.2
      hn' hcs' ho
    (· ≠ fun _ => o₀) (by simp) 1 (fun _ => le_rfl) hsize
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    map_bind, map_pure, heq]
  rw [bind_pure_comp]
  simpa only [StateT.run'_eq, prEvent_map, Function.comp_def, one_mul] using hbound

/-- From a cache with no cell of an MPC input and no coin cell, the real ceremonies of a tree differ
from the dealer of the tree in one joint run with probability at most `treeAbortError tree`. -/
theorem jointTreeRun_toReal_le (held : HeldTop) (tree : Tree) (parameter : PublicParam)
    (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed) (hsize : 0 < settings.batchSize)
    (s : hs.QueryCache) (hn : NoMpc prims s) (hcs : CacheOK prims ∅ 0 s) :
    (Pr{let p ← jointTreeRun prims K circuits settings held tree parameter seeds pairKeys s}[p.1 ≠
        p.2]).toReal ≤
      treeAbortError (E := E) circuits settings tree := by
  let : Nonempty C.Party := ⟨⟨0, by have := C.one_le_t; simp only [Committee.n]; omega⟩⟩
  have hbound := jointTreeRun_bound prims K circuits settings held tree parameter seeds pairKeys
      hsize s hn hcs
  have hreal := ENNReal.toReal_mono (chunksBudget_ne_top (E := E)
    (maxBatch circuits settings fun js => halvings (tupleCount js))
        (treeBatches settings tree) 0) hbound
  rwa [chunksBudget_toReal circuits settings tree] at hreal


end TreeBound

end ThresholdLeanXmssSecurity
