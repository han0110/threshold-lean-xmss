module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCoupling
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneFull

/-!
# Proofs: the simulator of the hidden seeds

The simulator runs the eager signer with a key of zero seeds and a private table of the bases.
An own hash call that names a seed of an index with no reveal is a guess.
The simulator reveals a seed only at a successful `opening` or a successful `tree`.
-/
@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib.Cryptography.Xmss hiding hash
open EthLib EthLib.Cryptography

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashInput HashOutput ofOutputLanes ofDigestLanes)
open XmssSecurity.FirstLaneOracleSimulation

/-- A base input with no seed: `P`, the layer, the key and the signed lanes. -/
abbrev BaseKey := PublicParam × Layer × UInt32 × Array UInt64

/-- The base input of a key with a seed. -/
def BaseKey.input (k : BaseKey) (seed : Digest) : HashInput :=
  baseInput k.1 k.2.1 k.2.2.1 seed k.2.2.2

/-- The index of the seed of key `e` of a layer. -/
def seedIndex (layer : Layer) (e : UInt32) : SI := (Layer.isTop layer, e.toFin)

/-- The bits of a seed, for a guess. -/
def seedBits (seed : Digest) : BitVec 128 :=
  if h : ∃ t : BitVec 128, ofDigestLanes t = seed then Classical.choose h else 0

/-- The monad of the simulator, over the oracles of the experiment. -/
abbrev SimM (σ : Type) := StateT σ (OracleComp (World SI))

/-- The two caches of the hash of the simulator. -/
structure SimHash where
  cache : XmssSecurity.HashSpec.QueryCache
  derived : BaseKey → Option HashOutput

/-- A uniform full answer. -/
def freshOutput {σ : Type} : SimM σ HashOutput :=
  StateT.lift (liftProbComp ($ᵗ HashOutput))

/-- A call of the public cache. -/
def publicHash (x : HashInput) : SimM SimHash HashOutput := do
  match (← get).cache x with
  | some y => pure y
  | none => do
      let y ← freshOutput
      modify fun h => { h with cache := h.cache.cacheQuery x y }
      pure y

/-- A call of the private table at a base input with no seed. -/
def derivedHash (k : BaseKey) : SimM SimHash HashOutput := do
  match (← get).derived k with
  | some y => pure y
  | none => do
      let y ← freshOutput
      modify fun h => { h with derived := Function.update h.derived k (some y) }
      pure y

open Classical in
/-- The hash of the signer in the simulator. A base input reads the private table, with no seed.
Each other input reads the public cache. -/
def signerImpl : QueryImpl XmssSecurity.HashSpec (SimM SimHash) := fun x =>
  if h : ∃ (k : BaseKey) (seed : Digest), x = k.input seed then derivedHash (Classical.choose h)
  else publicHash x

/-- The key with the public parameter and the chain starts of the tables, and zero seeds. -/
def zeroSeedKey (publicParam : BitVec 128) (starts : StartTable) : IdealKey :=
  ⟨ofDigestLanes publicParam,
    fun layer e j => ofOutputLanes (starts (Layer.isTop layer, e.toFin, j)),
    fun _ _ => ⟨0, 0⟩⟩

/-- The state of the simulator. -/
structure SimState where
  publicKey : PublicKeyA
  signer : StateE
  hash : SimHash
  words : Fin UInt32.size → HashOutput
  revealed : SI → Option (BitVec 128)

/-- A step of the hash of the simulator, in the state of the simulator. -/
def onHash {α : Type} (step : SimM SimHash α) : SimM SimState α := fun st => do
  let (a, hash) ← step.run st.hash
  pure (a, { st with hash })

/-- A guess of a seed at an index. -/
def guessAt (i : SI) (seed : Digest) : SimM SimState Unit :=
  StateT.lift (probeQuery i (seedBits seed))

/-- The reveal of a seed. -/
def revealAt (i : SI) : SimM SimState (BitVec 128) := do
  let v ← StateT.lift (revealQuery i)
  modify fun st => { st with revealed := Function.update st.revealed i (some v) }
  pure v

open Classical in
/-- The parts of a commitment input. -/
@[irreducible] def commitmentParts (x : HashInput) : Option (PublicParam × UInt32 × Digest) :=
  if h : ∃ r : PublicParam × UInt32 × Digest, x = commitmentInput r.1 r.2.1 r.2.2 then
    some (Classical.choose h)
  else none

open Classical in
/-- The parts of a base input. -/
@[irreducible] def baseParts (x : HashInput) : Option (BaseKey × Digest) :=
  if h : ∃ r : BaseKey × Digest, x = r.1.input r.2 then some (Classical.choose h) else none

/-- An own hash call that names the seed of index `i`. Before the reveal of `i` it is a guess.
After it, the call with the revealed seed reads `known`. -/
def namedHash (x : HashInput) (i : SI) (seed : Digest) (known : SimM SimState HashOutput) :
    SimM SimState HashOutput := do
  match (← get).revealed i with
  | some v => if ofDigestLanes v = seed then known else onHash (publicHash x)
  | none => do
      guessAt i seed
      onHash (publicHash x)

/-- The planted word of the commitment of key `e`, at the public parameter of the key. -/
def commitmentWord (x : HashInput) (p : PublicParam) (e : UInt32) : SimM SimState HashOutput := do
  let st ← get
  if p = st.publicKey.publicKey.publicParam then pure (st.words e.toFin) else onHash (publicHash x)

/-- An own hash call of the adversary in the simulator. Before the reveal of an index, a call that
names its seed is a guess and reads the public cache. After it, a call with the revealed seed reads
the private table or the planted word of the commitment. -/
def ownHash (x : HashInput) : SimM SimState HashOutput :=
  (commitmentParts x).elim
    ((baseParts x).elim (onHash (publicHash x)) fun r =>
      namedHash x (seedIndex r.1.2.1 r.1.2.2.1) r.2 (onHash (derivedHash r.1)))
    fun r => namedHash x (seedIndex .bottom r.2.1) r.2.2 (commitmentWord x r.1 r.2.1)

/-- The seed of a successful `opening` or `tree` answer, from a reveal. Other answers stay. -/
def restoreSeed : RequestA → Option AnswerA → SimM SimState (Option AnswerA)
  | .opening _ _, some (.opening e _) => do
      let v ← revealAt (seedIndex .bottom e)
      pure (some (.opening e (ofDigestLanes v)))
  | .tree b, some (.tree d) => do
      let v ← revealAt (seedIndex .top (UInt32.ofNat b.val))
      pure (some (.tree { d with topSeed := ofDigestLanes v }))
  | _, reply => pure reply

/-- A request in the simulator. The eager signer of zero seeds answers, and a reveal restores the
seed. -/
def answerSim (request : RequestA) : SimM SimState (Option AnswerA) := do
  let st ← get
  let (reply, signer) ← onHash (simulateQ signerImpl
    (answerEager Unforgeability.H st.signer request))
  modify fun st => { st with signer }
  restoreSeed request reply

/-- The oracles of the adversary in the simulator, with the trace. -/
def simImpl : QueryImpl ASpec (StateT SimState (WriterT (List Event) (OracleComp (World SI))))
  | .inl (.inl n) => StateT.lift (WriterT.mk ((fun u => (u, [])) <$> uniformQuery n))
  | .inl (.inr x) => StateT.mk fun st => WriterT.mk
      ((fun r => (r, [.hash x r.1])) <$> (ownHash x).run st)
  | .inr request => StateT.mk fun st => WriterT.mk
      ((fun r => (r, [.request request r.1])) <$> (answerSim request).run st)

/-- Key generation in the simulator. The commitments are halves of uniform words that the
simulator keeps. -/
def simKeyGen : OracleComp (World SI) (PublicKeyA × SimState) := do
  let publicParam ← liftProbComp ($ᵗ BitVec 128)
  let starts ← liftProbComp ($ᵗ StartTable)
  let key := zeroSeedKey publicParam starts
  let ((publicKey, secretKey, ends), hash) ←
    (simulateQ signerImpl (keyGenBeforeCommitments key)).run ⟨∅, fun _ => none⟩
  let words ← liftProbComp ($ᵗ (Fin UInt32.size → HashOutput))
  let pk : PublicKeyA :=
    ⟨publicKey, ends, Vector.ofFn fun e => halfOf 0 (ofOutputLanes (words e))⟩
  pure (pk, ⟨pk, ⟨⟨key, secretKey, fun _ => none⟩, fun _ => none⟩, hash, words, fun _ => none⟩)

/-- **The simulator.** It runs the adversary on the simulated key and oracles. -/
def sim {α : Type} (main : PublicKeyA → OracleComp ASpec α) : OracleComp (World SI) (View α) := do
  let (pk, st) ← simKeyGen
  let ((output, _), trace) ← ((simulateQ simImpl (main pk)).run st).run
  pure (pk, output, trace)

/-! ## The guesses of the simulator -/

section Guesses

-- Unfolding the tree height would build the whole tree when a bound is checked.
attribute [local irreducible] LAYER_HEIGHT

/-- A computation of the experiment with no guess. -/
abbrev NoGuess {β : Type} (oa : OracleComp (World SI) β) : Prop := IsQueryBoundP oa IsHazardQuery 0

theorem noGuess_liftProbComp {β : Type} (oa : ProbComp β) :
    NoGuess (liftProbComp (Index := SI) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact isQueryBoundP_pure _ _ _
  | query_bind n k ih =>
      rw [liftProbComp, simulateQ_query_bind]
      change IsQueryBoundP (uniformQuery n >>= fun u => liftProbComp (k u)) IsHazardQuery 0
      rw [uniformQuery, isQueryBoundP_query_bind_iff]
      exact ⟨by simp [IsHazardQuery], fun u => by simpa [IsHazardQuery] using ih u⟩

theorem noGuess_publicHash (x : HashInput) (h : SimHash) : NoGuess ((publicHash x).run h) := by
  simp only [publicHash, freshOutput, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind,
      StateT.run_pure]
    exact isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ => isQueryBoundP_pure _ _ _

theorem noGuess_derivedHash (k : BaseKey) (h : SimHash) : NoGuess ((derivedHash k).run h) := by
  simp only [derivedHash, freshOutput, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind,
      StateT.run_pure]
    exact isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ => isQueryBoundP_pure _ _ _

/-- The hash of the signer in the simulator makes no guess. -/
theorem noGuess_signerImpl {β : Type} (oa : OracleComp XmssSecurity.HashSpec β) (h : SimHash) :
    NoGuess ((simulateQ signerImpl oa).run h) := by
  induction oa using OracleComp.inductionOn generalizing h with
  | pure x => exact isQueryBoundP_pure _ _ _
  | query_bind x k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine isQueryBoundP_bind_zero _ _ ?_ fun z => ih z.1 z.2
      unfold signerImpl
      split
      · exact noGuess_derivedHash _ _
      · exact noGuess_publicHash _ _

theorem noGuess_onHash {α : Type} (step : SimM SimHash α) (hstep : ∀ h, NoGuess (step.run h))
    (st : SimState) : NoGuess ((onHash step).run st) :=
  isQueryBoundP_bind_zero _ _ (hstep _) fun z => by
    rcases z with ⟨a, b⟩
    exact isQueryBoundP_pure _ _ _

theorem noGuess_revealAt (i : SI) (st : SimState) : NoGuess ((revealAt i).run st) := by
  simp only [revealAt, StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_assoc, pure_bind,
    revealQuery]
  show IsQueryBoundP _ IsHazardQuery 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨by simp [IsHazardQuery], fun _ => isQueryBoundP_pure _ _ _⟩

theorem noGuess_restoreSeed (request : RequestA) (reply : Option AnswerA) (st : SimState) :
    NoGuess ((restoreSeed request reply).run st) := by
  have hrev : ∀ (i : SI) (f : BitVec 128 → Option AnswerA),
      NoGuess ((revealAt i >>= fun v => (pure (f v) : SimM SimState _)).run st) := fun i f => by
    simp only [StateT.run_bind]
    exact isQueryBoundP_bind_zero _ _ (noGuess_revealAt _ _) fun _ => isQueryBoundP_pure _ _ _
  cases request <;> rcases reply with _ | (_ | _ | _ | _) <;>
    first | exact isQueryBoundP_pure _ _ _ | exact hrev _ _

/-- A request in the simulator makes no guess. -/
theorem noGuess_answerSim (request : RequestA) (st : SimState) :
    NoGuess ((answerSim request).run st) := by
  simp only [answerSim, StateT.run_bind, StateT.run_get, pure_bind]
  refine isQueryBoundP_bind_zero _ _ (noGuess_onHash _ (noGuess_signerImpl _) _) fun z => ?_
  simp only [StateT.run_modify, pure_bind]
  exact noGuess_restoreSeed _ _ _

/-- An own hash call in the simulator makes at most one guess. -/
theorem guess_ownHash (x : HashInput) (st : SimState) :
    IsQueryBoundP ((ownHash x).run st) IsHazardQuery 1 := by
  have hpub : ∀ st, IsQueryBoundP ((onHash (publicHash x)).run st) IsHazardQuery 1 := fun st =>
    (noGuess_onHash _ (noGuess_publicHash x) st).mono (Nat.zero_le _)
  have hnamed : ∀ i seed (known : SimM SimState HashOutput),
      (∀ st, IsQueryBoundP (known.run st) IsHazardQuery 1) →
      IsQueryBoundP ((namedHash x i seed known).run st) IsHazardQuery 1 := by
    intro i seed known hknown
    simp only [namedHash, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · split
      · exact hknown _
      · exact hpub _
    · simp only [guessAt, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, probeQuery]
      show IsQueryBoundP _ IsHazardQuery 1
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr Nat.one_pos, fun _ => ?_⟩
      simp only [IsHazardQuery, ↓reduceIte, Nat.sub_self]
      exact noGuess_onHash _ (noGuess_publicHash x) st
  unfold ownHash
  rcases commitmentParts x with _ | r
  · rcases baseParts x with _ | r
    · exact hpub _
    · exact hnamed _ _ _ fun st =>
        (noGuess_onHash _ (noGuess_derivedHash _) st).mono (Nat.zero_le _)
  · refine hnamed _ _ _ fun st => ?_
    simp only [commitmentWord, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact hpub _

theorem simImpl_hash_run (x : HashInput) (s : SimState) :
    ((simImpl (.inl (.inr x))).run s).run =
      (fun r => (r, [Event.hash x r.1])) <$> (ownHash x).run s := by
  rw [show simImpl (.inl (.inr x)) = StateT.mk fun st => WriterT.mk
    ((fun r => (r, [Event.hash x r.1])) <$> (ownHash x).run st) by unfold simImpl; rfl]
  rw [StateT.run_mk, WriterT.run_mk]

theorem simImpl_request_run (request : RequestA) (s : SimState) :
    ((simImpl (.inr request)).run s).run =
      (fun r => (r, [Event.request request r.1])) <$> (answerSim request).run s := by
  rw [show simImpl (.inr request) = StateT.mk fun st => WriterT.mk
    ((fun r => (r, [Event.request request r.1])) <$> (answerSim request).run st) by
      unfold simImpl; rfl]
  rw [StateT.run_mk, WriterT.run_mk]

/-- **The simulator makes at most one guess for each own hash call of the adversary.** -/
theorem isQueryBoundP_sim {α : Type} (main : PublicKeyA → OracleComp ASpec α) (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk)
      (SufCma.IsAdversaryHash XmssSecurity.HashSpec RequestA AnswerA) q) :
    IsQueryBoundP (sim main) IsHazardQuery q := by
  have hkey : NoGuess simKeyGen := by
    unfold simKeyGen
    exact isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ =>
      isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ =>
        isQueryBoundP_bind_zero _ _ (noGuess_signerImpl _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (noGuess_liftProbComp _) fun _ => isQueryBoundP_pure _ _ _
  unfold sim
  refine (isQueryBoundP_bind (n := 0) (m := q) hkey fun z _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := q) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono
    (by omega)
  have hmain := hq z.1
  rw [isQueryBoundP_iff_isChargeBound] at hmain ⊢
  refine isChargeBound_run_simulateQ simImpl (fun t s => ?_) hmain z.2
  rw [← isQueryBoundP_iff_isChargeBound]
  rcases t with (n | x) | request
  · change IsQueryBoundP (((fun u => (u, [])) <$> uniformQuery n : OracleComp (World SI) _) >>=
      fun a => pure ((a.1, s), a.2)) IsHazardQuery 0
    refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    rw [isQueryBoundP_map_iff, uniformQuery, isQueryBoundP_query_iff]
    simp [IsHazardQuery]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show SufCma.IsAdversaryHash XmssSecurity.HashSpec
      RequestA AnswerA (.inl (.inr x)) from trivial))]
    rw [simImpl_hash_run, isQueryBoundP_map_iff]
    exact guess_ownHash x s
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ SufCma.IsAdversaryHash XmssSecurity.HashSpec
      RequestA AnswerA (.inr request) from id))]
    rw [simImpl_request_run, isQueryBoundP_map_iff]
    exact noGuess_answerSim request s

end Guesses

end LeanXmssStaged
