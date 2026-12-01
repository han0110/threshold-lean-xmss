module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Forger

/-!
# The tables of the forger move into the typed world

`advantage_typedWorld` shows that the forger of the typed world wins `Tsig.game` in the model of
`Th` as often as `forgerWorldGame` wins in `streamWorld`. `forgerWorldGame` runs the dealer first
and then the code of the forger with its tables in the world.
`DealerFirst` states that `dealtGame` with each run emulated wins at most as often as
`forgerWorldGame`, two programs of the world. `tableHop_of_dealerFirst` gives `TableHop` from it.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open EthLib.Cryptography.SufCma (runIn)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

/-! ## The win test over a map of monads -/

section MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))

include map_pure map_bind

theorem forgeryWins_map_monad (H : Tsig.Hash C m) (dealt : Dealt C m) (st : TsigState C)
    (forgery : Tsig.Forgery) :
    φ (forgeryWins H dealt st forgery) = forgeryWins (mapHash φ H) (Dealt.map φ dealt) st forgery := by
  unfold forgeryWins
  rw [map_bind, verifyWith_map_monad φ map_pure map_bind]
  refine bind_congr fun verified => ?_
  split
  · simp only [pure_bind, map_pure]
  · simp only [map_bind, pure_bind, map_pure]
    rfl

end MapMonad

/-! ## The forger in the signing game and in the typed world -/

variable [Field E] [Algebra Bit E] (Th : HashInput → HashOutput) (aes : Aes) (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

theorem liftStreams_liftTyped_liftM {β : Type} (p : ProbComp β) :
    liftStreams (C := C) (liftTyped (C := C) (liftM p : OracleComp SetupSpec β)) =
      (liftM p : OracleComp (unifSpec + StreamWorld (DkgSpec C) C) β) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [liftStreams, liftTyped]
  | query_bind n k ih =>
    simp only [liftM_bind, liftStreams, liftTyped, simulateQ_bind] at ih ⊢
    simp only [ih]
    congr 1

theorem free_dealerKeyGen_typed :
    free (Tsig.dealerKeyGen (Primitives.typed (C := C) Th aes).hash.toHash) =
      freeBytes (Tsig.dealerKeyGen (Tsig.romHash C)) := by
  have h := ThresholdLeanXmss.Reduction.MapMonad.dealerKeyGen_map_monad
    (fun oa => liftStreams (C := C) (liftTyped (C := C) oa))
    (fun b => by simp [liftStreams, liftTyped])
    (fun x f => by simp [liftStreams, liftTyped, simulateQ_bind]) (Tsig.romHash C)
    liftStreams_liftTyped_liftM
  unfold freeBytes
  rw [h]
  rfl

/-- One dealt key. The run of the forger in the signing game, from the cache `s` of the byte oracle,
and the run of `bodyW` in `streamWorld` give the same result. -/
theorem forger_run_typed (D : C.Coalition) (A : Adversary (DkgSpec C) C E) (dealer : Tsig.Dealer C)
    (s : HashSpec.QueryCache) :
    Prod.fst <$> (simulateQ (streamWorld (Primitives.typed Th aes) D) (do
        let ((forgery, _), st) ← ((bodyW (Primitives.typed Th aes) K circuits settings runLimit D
          (dealtOf (worldHash (Primitives.typed Th aes)) dealer) A
            ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩).run []).run (tsigStart ∅)
        forgeryWins (worldHash (Primitives.typed Th aes))
          (dealtOf (worldHash (Primitives.typed Th aes)) dealer) st forgery)).run
          (QueryCache.addEquiv HashSpec (TypedSetupSpec C) (s, ∅), ∅) =
      (simulateQ (localAnswer (thCache Th))
        (tsigGameWith (Tsig.romHash C) (dealtOf (Tsig.romHash C) dealer)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A))).run' s := by
  have hdealt : dealtOf (worldHash (Primitives.typed (C := C) Th aes)) dealer =
      Dealt.map (fun oa => freeBytes oa) (dealtOf (Tsig.romHash C) dealer) := by
    rw [worldHash_typed, dealtOf_map_monad _ (fun b => freeBytes_pure b)
      (fun x f => freeBytes_bind x f)]
  have hbody := couple_body (Th := Th) (aes := aes) (D := D) K circuits settings runLimit dealer A
    ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩ ⟨∅, ∅, ∅, [], []⟩ (tsigStart ∅) s
  simp only [semW, semR, typedImage, List.map_nil] at hbody
  unfold tsigGameWith
  rw [reductionIn_eq]
  simp only [simulateQ_bind, StateT.run_bind, StateT.run'_eq, map_bind]
  rw [hbody]
  simp only [simulateQ_map, StateT.run_map, bind_map_left]
  refine bind_congr fun z => ?_
  rw [hdealt, worldHash_typed, ← forgeryWins_map_monad (fun oa => freeBytes oa)
    (fun b => freeBytes_pure b) (fun x f => freeBytes_bind x f)]
  simp only [image, typedImage]
  rw [streamWorld_freeBytes, Functor.map_map]

/-- The forger of the typed world wins `Tsig.game` in the model of `Th` as often as
`forgerWorldGame` wins in `streamWorld`. -/
theorem advantage_typedWorld (D : C.Coalition) (A : Adversary (DkgSpec C) C E) :
    (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
        (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal =
      streamAccepts (Primitives.typed Th aes) D
        (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A) := by
  have key : Prod.fst <$> (simulateQ (streamWorld (Primitives.typed Th aes) D)
      (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A)).run (∅, ∅) =
      runIn (model Th) (Tsig.game (Tsig.scheme C (Tsig.romHash C))
        (reductionIn (typedWorld aes) D K circuits settings runLimit A)) := by
    rw [game_eq_tsigGameWith, show runIn (model Th) = runIn (lazyFrom (thCache Th)) from rfl,
      ← run'_simulateQ_localAnswer]
    unfold forgerWorldGame
    rw [free_dealerKeyGen_typed, ← QueryCache.addEquiv_empty (spec₁ := HashSpec) (spec₂ := TypedSetupSpec C),
      simulateQ_bind, StateT.run_bind, streamWorld_freeBytes, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, bind_map_left, map_bind, map_bind]
    refine bind_congr fun z => ?_
    exact forger_run_typed Th aes K circuits settings runLimit D A z.1 z.2
  unfold Tsig.advantage streamAccepts
  rw [← key]
  simp

/-- `dealtGame` with each run emulated wins at most as often as `forgerWorldGame`, in the typed
world. Both are programs of the world. -/
def DealerFirst : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
    streamAccepts (Primitives.typed Th aes) D (dealtGame (Primitives.typed Th aes) K circuits settings
        runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
      streamAccepts (Primitives.typed Th aes) D
        (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A)

/-- The table hop of the typed world from `DealerFirst`. -/
theorem tableHop_of_dealerFirst (h : DealerFirst Th aes K circuits settings runLimit) :
    ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
      streamAccepts (Primitives.typed Th aes) D (dealtGame (Primitives.typed Th aes) K circuits
          settings runLimit ⟨true, fun _ => runLimit⟩ D A.liftStreams) ≤
        (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
          (reductionIn (typedWorld aes) D K circuits settings runLimit A)).toReal := fun D A => by
  rw [advantage_typedWorld]
  exact h D A

end ThresholdLeanXmssSecurity.DkgSecurityProof
