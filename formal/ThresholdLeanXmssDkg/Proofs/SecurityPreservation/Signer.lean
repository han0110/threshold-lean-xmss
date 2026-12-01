module

public import ThresholdLeanXmssDkg.Proofs.Game
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.Distinguisher

/-!
# Proofs: the signer of the hop games

The signing oracles and the win test on the keys that each operator holds, for the hop games of
security preservation.
On the keys of the dealer of the signing side they are `Tsig.answer`, `Tsig.operatorOracle` and
`Tsig.checkForgery`, so the game on them is `Tsig.game` (`game_eq_tsigGameWith`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec
open ThresholdLeanXmss.Reduction (signRound2With)

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {m : Type → Type} [Monad m]

/-! ## The dealt keys -/

/-- `KeyGen` of PRAWNS, Section 3.1, for leanXMSS, as the signing phase of a hop game needs it.
Each operator has its own keys.
`part` gives the part of operator `i` of `F(x)` for quorum `J` and a message, `value` gives `F(x)`,
and `honest` gives the signature that every honest quorum outputs. -/
structure Dealt (C : Committee) (m : Type → Type) where
  keys : C.Party → Tsig.Keys C
  publicParam : PublicParam
  top : Tsig.TopTree
  value : Tsig.Point → m Digest
  part : C.Party → C.Quorum → Tsig.Point → Message → m Digest
  bottom : Fin (2 ^ LAYER_HEIGHT) → m (Option Tsig.BottomTree)
  honest : LeafIndex → Message → m (Option Signature)

/-- The dealt keys on the parameter, the seeds and the top tree of a dealer, with the keys `keys`
of the operators.
The values, the bottom trees and the honest signature are those of the dealer of the signing
side. -/
def dealtWith (H : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (keys : C.Party → Tsig.Keys C) (top : Tsig.TopTree) : Dealt C m where
  keys := keys
  publicParam := publicParam
  top := top
  value := Tsig.F H seeds
  part i J x message := Tsig.eval H (keys i) i J x message
  bottom := Tsig.bottomTree H publicParam seeds top
  honest := Tsig.honestSignature H ⟨publicParam, seeds, fun _ => zeroSeed, top⟩

/-- The keys of operator `i` from `P`, the seeds and the pair keys, as `Tsig.Dealer.keys`. -/
def dealtKeys (publicParam : PublicParam) (seeds : C.Term → Seed) (pairKeys : C.Pair → Seed)
    (i : C.Party) : Tsig.Keys C :=
  ⟨publicParam, fun T => if i ∈ C.holders T then seeds T else ⟨0, 0, 0, 0⟩,
    fun j => if h : j = i then ⟨0, 0, 0, 0⟩ else pairKeys (C.pairOf i j (Ne.symm h))⟩

/-- The sampling of `Tsig.dealerKeyGen`: a uniform `P`, uniform seeds and uniform pair keys, as
`KeyGen` of PRAWNS, Section 5.1, with the keys of each operator. -/
def prawnsKeyGen : ProbComp (PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) := do
  let publicParam ← $ᵗ BitVec 128
  let seeds ← $ᵗ (C.Term → BitVec 256)
  let pairKeys ← $ᵗ (C.Pair → BitVec 256)
  pure (Tsig.lanes2 publicParam, fun T => Tsig.lanes4 (seeds T),
    dealtKeys (Tsig.lanes2 publicParam) (fun T => Tsig.lanes4 (seeds T))
      fun p => Tsig.lanes4 (pairKeys p))

/-- The dealt keys of a dealer of the signing side, with the keys that it derives. -/
def dealtOf (H : Tsig.Hash C m) (dealer : Tsig.Dealer C) : Dealt C m :=
  dealtWith H dealer.publicParam dealer.seeds dealer.keys dealer.top

/-! ## The state and the oracles -/

/-- The state of the signing phase of a hop game. -/
structure TsigState (C : Committee) where
  corrupt : Finset C.Party
  /-- The one message that the honest operators sign at a leaf index, over all quorums and
  aborts. -/
  bound : LeafIndex → Option Message
  /-- The honest operators that sent chain parts at a leaf index for a message. -/
  released : List (LeafIndex × Message × C.Party)
  /-- The result of the first build of each bottom tree, `none` before that build. -/
  trees : Fin (2 ^ LAYER_HEIGHT) → Option (Option Tsig.BottomTree)

/-- The corrupt operators and the honest operators that released a chain part at leaf index `e`
for `message`. -/
def signersAt (st : TsigState C) (e : LeafIndex) (message : Message) : Finset C.Party :=
  st.corrupt ∪ ((st.released.filter fun r => r.1 = e ∧ r.2.1 = message).map (·.2.2)).toFinset

/-- Bottom tree `b` of `dealt`, built at the first request and reused after it. -/
def bottomOnce (dealt : Dealt C m) (b : Fin (2 ^ LAYER_HEIGHT)) :
    StateT (TsigState C) m (Option Tsig.BottomTree) := do
  match (← get).trees b with
  | some tree => pure tree
  | none => do
      let tree ← liftM (dealt.bottom b)
      modify fun st => { st with trees := Function.update st.trees b (some tree) }
      pure tree

/-- `OCorrupt` on the dealt keys.
Corruption stops at `t - 1` operators. -/
def corruptOracle (dealt : Dealt C m) (i : C.Party) :
    StateT (TsigState C) m (Option (Tsig.Keys C)) := do
  let st ← get
  if C.t - 1 < (insert i st.corrupt).card then pure none else do
    set { st with corrupt := insert i st.corrupt }
    pure (some (dealt.keys i))

/-- A request of bottom tree `b` on the dealt keys, with the opened value of its top key. -/
def treeOracle (dealt : Dealt C m) (b : Fin (2 ^ LAYER_HEIGHT)) :
    StateT (TsigState C) m (Option (Tsig.BottomTree × Digest)) := do
  let some tree ← bottomOnce dealt b | pure none
  pure (some (tree, ← liftM (dealt.value (.randomizer .top (topKey b)))))

/-- Round 1 of `OSign` on the dealt keys. -/
def round1Oracle (dealt : Dealt C m) (i : C.Party) (J : C.Quorum) (e : LeafIndex)
    (message : Message) : StateT (TsigState C) m (Option Digest) := do
  let st ← get
  if i ∈ st.corrupt ∨ i ∉ J.1 ∨ (st.bound e).any (· ≠ message) then pure none else do
    set { st with bound := Function.update st.bound e (some message) }
    some <$> liftM (dealt.part i J (.randomizer .bottom e) message)

/-- Round 2 of `OSign` on the dealt keys. -/
def round2Oracle (H : Tsig.Hash C m) (dealt : Dealt C m) (i : C.Party) (J : C.Quorum)
    (e : LeafIndex) (message : Message) (parts : C.Party → Digest) :
    StateT (TsigState C) m (Option (Vector (Option Digest) V)) := do
  let st ← get
  if i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message then pure none else do
    let some tree ← bottomOnce dealt (Tsig.treeOf e) | pure none
    let own ← liftM (dealt.part i J (.randomizer .bottom e) message)
    let parts := Function.update parts i own
    let some values ← liftM (signRound2With H (fun x => dealt.part i J x message)
        dealt.publicParam J tree.commitments[Tsig.keyOf e] e message parts) | pure none
    modify fun st => { st with released := st.released ++ [(e, message, i)] }
    pure (some values)

/-- The signing oracles on the dealt keys, adapted from PRAWNS, Figure 3. -/
def tsigOracles (H : Tsig.Hash C m) (dealt : Dealt C m) :
    (request : Tsig.Request C) → StateT (TsigState C) m (Tsig.OperatorSpec C request)
  | .corrupt i => corruptOracle dealt i
  | .tree b => treeOracle dealt b
  | .round1 i J e message => round1Oracle dealt i J e message
  | .round2 i J e message parts => round2Oracle H dealt i J e message parts

/-- The win test.
A verified forgery wins if fewer than `t` operators can give its chain parts, or if it differs
from the honest signature of the dealt keys. -/
def forgeryWins (H : Tsig.Hash C m) (dealt : Dealt C m) (st : TsigState C)
    (forgery : Tsig.Forgery) : m Bool := do
  let verified ← verifyWith H.lanes ⟨dealt.top.root, dealt.publicParam⟩ forgery.message
    forgery.signature
  let fresh ← if (signersAt st forgery.signature.leafIndex forgery.message).card < C.t then
      pure true else do
    let honest ← dealt.honest forgery.signature.leafIndex forgery.message
    pure (decide (honest ≠ some forgery.signature))
  pure (verified && fresh)

/-- The state at the start of a signing phase with the corrupt operators `corrupt`. -/
def tsigStart (corrupt : Finset C.Party) : TsigState C :=
  ⟨corrupt, fun _ => none, [], fun _ => none⟩

/-- The oracles of the forger in a signing phase, namely its coins, its hash calls and the
signing oracles. -/
def tsigImpl (H : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (dealt : Dealt C (OracleComp (unifSpec + hs))) :
    QueryImpl ((unifSpec + hs) + Tsig.OperatorSpec C)
      (StateT (TsigState C) (OracleComp (unifSpec + hs))) :=
  QueryImpl.ofLift (unifSpec + hs) (StateT (TsigState C) (OracleComp (unifSpec + hs))) +
    tsigOracles H dealt

/-- The signing phase on the dealt keys `dealt`: the forger with its coins, its hash calls and the
signing oracles from the state `st`, and the win test. -/
def tsigGameWith (H : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (dealt : Dealt C (OracleComp (unifSpec + hs))) (adversary : Tsig.Adversary hs C) :
    OracleComp (unifSpec + hs) Bool := do
  let (forgery, st) ← (simulateQ (tsigImpl H dealt)
    (adversary.main ⟨⟨dealt.top.root, dealt.publicParam⟩, dealt.top⟩)).run (tsigStart ∅)
  forgeryWins H dealt st forgery

/-! ## The link to the signing game -/

section Link

/-- The state of the operators of the signing side from the state of a signing phase, on the keys
of `dealer`. -/
def signerState (dealer : Tsig.Dealer C) (st : TsigState C) : Tsig.SignerState C :=
  ⟨dealer, st.corrupt, st.bound, st.trees⟩

variable [LawfulMonad m] (H : Tsig.Hash C m) (dealer : Tsig.Dealer C)

/-- On the keys of a dealer, `bottomOnce` is `Tsig.bottomOnce`. -/
theorem bottomOnce_signerState (st : TsigState C) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomOnce H (signerState dealer st) b =
      (fun r => (r.1, signerState dealer r.2)) <$> (bottomOnce (dealtOf H dealer) b).run st := by
  unfold Tsig.bottomOnce bottomOnce
  cases h : st.trees b <;>
    simp [signerState, dealtOf, dealtWith, h, StateT.run_bind]

omit [LawfulMonad m] in
/-- `signRound2With` on the parts of one operator is `Tsig.signRound2`. -/
theorem signRound2With_eval (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (c : Digest)
    (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    signRound2With H (fun x => Tsig.eval H keys i J x message) keys.publicParam J c e message
      parts = Tsig.signRound2 H keys i J c e message parts := rfl

/-- On the keys of a dealer, the signing oracles are `Tsig.answer`. -/
theorem answer_signerState (st : TsigState C) (request : Tsig.Request C) :
    Tsig.answer H (signerState dealer st) request =
      (fun r => (r.1, signerState dealer r.2)) <$>
        (tsigOracles H (dealtOf H dealer) request).run st := by
  cases request with
  | corrupt i =>
      show _ = _ <$> (corruptOracle (dealtOf H dealer) i).run st
      dsimp only [Tsig.answer, Tsig.OperatorSpec]
      simp only [corruptOracle]
      by_cases h : C.t - 1 < (insert i st.corrupt).card <;>
        simp [signerState, dealtOf, dealtWith, h, StateT.run_bind, StateT.run_pure, StateT.run_set]
  | tree b =>
      show _ = _ <$> (treeOracle (dealtOf H dealer) b).run st
      dsimp only [Tsig.answer, Tsig.OperatorSpec]
      simp only [treeOracle, bottomOnce_signerState, StateT.run_bind, map_bind,
        bind_map_left]
      refine bind_congr fun a => ?_
      rcases a with ⟨_ | tree, st'⟩ <;>
        simp [signerState, dealtOf, dealtWith, topKey, StateT.run_pure]
  | round1 i J e message =>
      show _ = _ <$> (round1Oracle (dealtOf H dealer) i J e message).run st
      dsimp only [Tsig.answer, Tsig.OperatorSpec, signerState]
      simp only [round1Oracle, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs with h
      · simp [StateT.run_pure]
      · simp [dealtOf, dealtWith, StateT.run_bind, StateT.run_set]
  | round2 i J e message parts =>
      show _ = _ <$> (round2Oracle H (dealtOf H dealer) i J e message parts).run st
      dsimp only [Tsig.answer, Tsig.OperatorSpec]
      simp only [round2Oracle, StateT.run_bind, StateT.run_get, pure_bind]
      have hc : (i ∈ (signerState dealer st).corrupt ∨ i ∉ J.1 ∨
          (signerState dealer st).bound e ≠ some message) =
            (i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message) := rfl
      simp only [hc]
      split_ifs with h
      · simp [signerState, StateT.run_pure]
      · simp only [bottomOnce_signerState, StateT.run_bind, map_bind, bind_map_left]
        refine bind_congr fun a => ?_
        rcases a with ⟨_ | tree, st'⟩
        · simp [signerState, StateT.run_pure]
        · simp [signerState, dealtOf, dealtWith, StateT.run_bind, ← signRound2With_eval]
          refine bind_congr fun own => ?_
          change _ <$> signRound2With H _ dealer.publicParam J _ e message _ = _
          rw [map_eq_bind_pure_comp]
          refine bind_congr fun values => ?_
          cases values <;> simp [StateT.run_pure, StateT.run_map, StateT.run_modify]

end Link

/-! ## The released operators of a run -/

section Released

variable {κ : Type} {spec : OracleSpec κ} (H : Tsig.Hash C (OracleComp spec))
  (dealt : Dealt C (OracleComp spec))

/-- `bottomOnce` changes neither the corrupt set nor the released operators. -/
theorem bottomOnce_support (b : Fin (2 ^ LAYER_HEIGHT)) (st : TsigState C)
    (r : Option Tsig.BottomTree × TsigState C) (hr : r ∈ support ((bottomOnce dealt b).run st)) :
    r.2.corrupt = st.corrupt ∧ r.2.released = st.released := by
  unfold bottomOnce at hr
  cases h : st.trees b <;> simp [h, StateT.run_bind] at hr
  · obtain ⟨x, -, rfl⟩ := hr
    exact ⟨rfl, rfl⟩
  · subst hr
    exact ⟨rfl, rfl⟩

/-- A successful corruption adds its operator to the corrupt set. -/
theorem corruptOracle_support (i : C.Party) (st : TsigState C)
    (r : Option (Tsig.Keys C) × TsigState C) (hr : r ∈ support ((corruptOracle dealt i).run st)) :
    r.2.corrupt = (if r.1.isSome then insert i st.corrupt else st.corrupt) ∧
      r.2.released = st.released := by
  unfold corruptOracle at hr
  by_cases h : C.t - 1 < (insert i st.corrupt).card <;> simp [h, StateT.run_bind] at hr <;>
    subst hr <;> simp

/-- A tree request changes neither the corrupt set nor the released operators. -/
theorem treeOracle_support (b : Fin (2 ^ LAYER_HEIGHT)) (st : TsigState C)
    (r : Option (Tsig.BottomTree × Digest) × TsigState C)
    (hr : r ∈ support ((treeOracle dealt b).run st)) :
    r.2.corrupt = st.corrupt ∧ r.2.released = st.released := by
  unfold treeOracle at hr
  simp only [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨a, ha, hr⟩ := hr
  have hb := bottomOnce_support dealt b st a ha
  rcases a with ⟨_ | tree, st'⟩ <;> simp at hr
  · subst hr
    exact hb
  · obtain ⟨x, -, rfl⟩ := hr
    exact hb

/-- Round 1 changes neither the corrupt set nor the released operators. -/
theorem round1Oracle_support (i : C.Party) (J : C.Quorum) (e : LeafIndex) (message : Message)
    (st : TsigState C) (r : Option Digest × TsigState C)
    (hr : r ∈ support ((round1Oracle dealt i J e message).run st)) :
    r.2.corrupt = st.corrupt ∧ r.2.released = st.released := by
  unfold round1Oracle at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  split_ifs at hr with h <;> simp [StateT.run_bind] at hr
  · subst hr
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, -, rfl⟩ := hr
    exact ⟨rfl, rfl⟩

/-- A round 2 with chain parts releases its operator at its leaf index and message. -/
theorem round2Oracle_support (i : C.Party) (J : C.Quorum) (e : LeafIndex) (message : Message)
    (parts : C.Party → Digest) (st : TsigState C)
    (r : Option (Vector (Option Digest) V) × TsigState C)
    (hr : r ∈ support ((round2Oracle H dealt i J e message parts).run st)) :
    r.2.corrupt = st.corrupt ∧
      r.2.released = st.released ++ (if r.1.isSome then [(e, message, i)] else []) := by
  unfold round2Oracle at hr
  by_cases h : i ∈ st.corrupt ∨ i ∉ J.1 ∨ st.bound e ≠ some message
  · simp [h, StateT.run_bind] at hr
    subst hr
    simp
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, h, ite_false,
      mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    have hb := bottomOnce_support dealt (Tsig.treeOf e) st a ha
    rcases a with ⟨_ | tree, st'⟩
    · simp at hr
      subst hr
      simpa using hb
    · simp [StateT.run_bind] at hr
      obtain ⟨own, -, values, -, hr⟩ := hr
      rcases values with _ | values <;> simp [StateT.run_map, StateT.run_modify] at hr <;>
        subst hr <;> simpa using hb

/-- The released operators of a state after an answer of the signing oracles are those of the
state before it and the operator that `Tsig.signerOf` reads from the answer. -/
theorem signersAt_of_mem_support (request : Tsig.Request C) (st : TsigState C)
    (r : Tsig.OperatorSpec C request × TsigState C)
    (hr : r ∈ support ((tsigOracles H dealt request).run st)) (e : LeafIndex) (message : Message) :
    signersAt r.2 e message =
      signersAt st e message ∪ (Tsig.signerOf e message request r.1).toFinset := by
  cases request with
  | corrupt i =>
      obtain ⟨hc, hl⟩ := corruptOracle_support dealt i st r hr
      simp only [signersAt, hc, hl, Tsig.signerOf]
      split_ifs <;> ext x <;> simp
  | tree b =>
      obtain ⟨hc, hl⟩ := treeOracle_support dealt b st r hr
      simp [signersAt, hc, hl, Tsig.signerOf]
  | round1 i J e' message' =>
      obtain ⟨hc, hl⟩ := round1Oracle_support dealt i J e' message' st r hr
      simp [signersAt, hc, hl, Tsig.signerOf]
  | round2 i J e' message' parts =>
      obtain ⟨hc, hl⟩ := round2Oracle_support H dealt i J e' message' parts st r hr
      simp only [signersAt, hc, hl, Tsig.signerOf]
      split_ifs with h₁ h₂ h₂ <;> ext x <;> simp [List.filter_append] <;> tauto

end Released

/-! ## The game on the keys of a dealer -/

section Game

variable (H : Tsig.Hash C (OracleComp (unifSpec + hs)))

/-- The entry that `Tsig.operatorOracle` writes for a query of the forger with its answer. -/
def logEntry : (t : ((unifSpec + hs) + Tsig.OperatorSpec C).Domain) →
    ((unifSpec + hs) + Tsig.OperatorSpec C).Range t → QueryLog (Tsig.OperatorSpec C)
  | .inl _, _ => []
  | .inr request, answer => [⟨request, answer⟩]

/-- The oracles of the forger with the log of its requests beside the state. -/
def loggedImpl (dealt : Dealt C (OracleComp (unifSpec + hs))) :
    QueryImpl ((unifSpec + hs) + Tsig.OperatorSpec C)
      (StateT (TsigState C × QueryLog (Tsig.OperatorSpec C)) (OracleComp (unifSpec + hs))) :=
  fun t => StateT.mk fun s =>
    (fun r => (r.1, (r.2, s.2 ++ logEntry t r.1))) <$> (tsigImpl H dealt t).run s.1

variable (dealt : Dealt C (OracleComp (unifSpec + hs)))

/-- The run with the log is the run of the signing phase, with one more component. -/
theorem simulateQ_tsigImpl_run {α : Type}
    (oa : OracleComp ((unifSpec + hs) + Tsig.OperatorSpec C) α) (st : TsigState C)
    (log : QueryLog (Tsig.OperatorSpec C)) :
    (simulateQ (tsigImpl H dealt) oa).run st =
      (fun r => (r.1, r.2.1)) <$> (simulateQ (loggedImpl H dealt) oa).run (st, log) := by
  induction oa using OracleComp.inductionOn generalizing st log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    simp only [loggedImpl, StateT.run_mk, bind_map_left]
    exact bind_congr fun r => ih r.1 r.2 _

/-- The log of the signing side with one more entry releases the operator of that entry. -/
theorem signersAt_append_logEntry (log : QueryLog (Tsig.OperatorSpec C))
    (request : Tsig.Request C) (answer : Tsig.OperatorSpec C request) (e : LeafIndex)
    (message : Message) :
    Tsig.signersAt (log ++ [⟨request, answer⟩]) e message =
      Tsig.signersAt log e message ∪ (Tsig.signerOf e message request answer).toFinset := by
  unfold Tsig.signersAt
  cases h : Tsig.signerOf e message request answer <;> simp [List.filterMap_append, h]

/-- The released operators of the log are those of the state, after each run of the forger. -/
theorem signersAt_of_mem_support_simulateQ {α : Type}
    (oa : OracleComp ((unifSpec + hs) + Tsig.OperatorSpec C) α) (st : TsigState C)
    (log : QueryLog (Tsig.OperatorSpec C))
    (hinv : ∀ e message, Tsig.signersAt log e message = signersAt st e message)
    (r : α × TsigState C × QueryLog (Tsig.OperatorSpec C))
    (hr : r ∈ support ((simulateQ (loggedImpl H dealt) oa).run (st, log))) (e : LeafIndex)
    (message : Message) : Tsig.signersAt r.2.2 e message = signersAt r.2.1 e message := by
  induction oa using OracleComp.inductionOn generalizing st log with
  | pure a =>
    simp at hr
    subst hr
    exact hinv e message
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨x, hx, hr⟩ := hr
    refine ih x.1 x.2.1 x.2.2 ?_ hr
    simp only [loggedImpl, StateT.run_mk, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    intro e message
    rcases t with q | request
    · simp [tsigImpl, StateT.run_monadLift] at hy
      obtain ⟨a, rfl⟩ := hy
      show Tsig.signersAt (log ++ []) e message = signersAt st e message
      rw [List.append_nil]
      exact hinv e message
    · show Tsig.signersAt (log ++ [⟨request, y.1⟩]) e message = signersAt y.2 e message
      rw [signersAt_append_logEntry, hinv, signersAt_of_mem_support H dealt request st y hy]

variable (dealer : Tsig.Dealer C)

/-- The oracles of the forger in `Tsig.game` on the scheme over `H`. -/
abbrev gameImpl : QueryImpl ((unifSpec + hs) + Tsig.OperatorSpec C)
    (StateT (Tsig.SignerState C) (WriterT (QueryLog (Tsig.OperatorSpec C))
      (OracleComp (unifSpec + hs)))) :=
  QueryImpl.ofLift (unifSpec + hs) (StateT (Tsig.SignerState C)
    (WriterT (QueryLog (Tsig.OperatorSpec C)) (OracleComp (unifSpec + hs)))) +
      Tsig.operatorOracle (Tsig.scheme C H)

/-- One query of the forger in `Tsig.game` is its query in the signing phase on the keys of the
dealer, with its log entry. -/
theorem gameImpl_run (t : ((unifSpec + hs) + Tsig.OperatorSpec C).Domain) (st : TsigState C) :
    ((gameImpl H t).run (signerState dealer st)).run =
      (fun r => ((r.1, signerState dealer r.2), logEntry t r.1)) <$>
        (tsigImpl H (dealtOf H dealer) t).run st := by
  rcases t with q | request
  · simp only [QueryImpl.add_apply_inl, tsigImpl, logEntry]
    simp [StateT.run_monadLift]
    rfl
  · simp only [QueryImpl.add_apply_inr, tsigImpl, Tsig.operatorOracle, StateT.run_mk,
      WriterT.run_mk, logEntry]
    have h : (Tsig.scheme C H).answer (signerState dealer st) request =
        Tsig.answer H (signerState dealer st) request := rfl
    rw [h, answer_signerState, Functor.map_map]
    rfl

/-- The run of the forger in `Tsig.game` is its run in the signing phase on the keys of the
dealer, with the log. -/
theorem run_gameImpl {α : Type} (oa : OracleComp ((unifSpec + hs) + Tsig.OperatorSpec C) α)
    (st : TsigState C) (log : QueryLog (Tsig.OperatorSpec C)) :
    Prod.map id (log ++ ·) <$> ((simulateQ (gameImpl H) oa).run (signerState dealer st)).run =
      (fun r => ((r.1, signerState dealer r.2.1), r.2.2)) <$>
        (simulateQ (loggedImpl H (dealtOf H dealer)) oa).run (st, log) := by
  induction oa using OracleComp.inductionOn generalizing st log with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    rw [gameImpl_run]
    simp only [loggedImpl, StateT.run_mk, bind_map_left, Functor.map_map]
    refine bind_congr fun r => ?_
    rw [← ih r.1 r.2 (log ++ logEntry t r.1)]
    congr 1
    funext a
    simp [Prod.map, List.append_assoc]

/-- On the keys of a dealer, the win test is `Tsig.checkForgery`, when the log and the state
release the same operators. -/
theorem checkForgery_eq_forgeryWins (st : TsigState C) (log : QueryLog (Tsig.OperatorSpec C))
    (forgery : Tsig.Forgery)
    (hinv : ∀ e message, Tsig.signersAt log e message = signersAt st e message) :
    Tsig.checkForgery (Tsig.scheme C H) ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩
      (Tsig.initialState dealer) (forgery, log) = forgeryWins H (dealtOf H dealer) st forgery := by
  unfold Tsig.checkForgery forgeryWins
  simp only [hinv]
  rfl

/-- **The link.** `Tsig.game` on the scheme over `H` is `KeyGen` of the dealer and then the
signing phase on the keys that the dealer derives. -/
theorem game_eq_tsigGameWith (adversary : Tsig.Adversary hs C) :
    Tsig.game (Tsig.scheme C H) adversary =
      Tsig.dealerKeyGen H >>= fun dealer => tsigGameWith H (dealtOf H dealer) adversary := by
  unfold Tsig.game
  have hk : (Tsig.scheme C H).keyGen = Tsig.dealerKeyGen H >>= fun dealer =>
      pure (⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩, Tsig.initialState dealer) := rfl
  rw [hk, bind_assoc]
  refine bind_congr fun dealer => ?_
  rw [pure_bind]
  have hrun := run_gameImpl H dealer
    (adversary.main ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩) (tsigStart ∅) []
  have hid : (Prod.map id (([] : QueryLog (Tsig.OperatorSpec C)) ++ ·) :
      (Tsig.Forgery × Tsig.SignerState C) × QueryLog (Tsig.OperatorSpec C) → _) = id := by
    funext x
    rfl
  rw [hid, id_map] at hrun
  change ((simulateQ (gameImpl H) _).run (signerState dealer (tsigStart ∅))).run >>= _ = _
  rw [hrun, bind_map_left]
  unfold tsigGameWith
  rw [simulateQ_tsigImpl_run H (dealtOf H dealer) _ (tsigStart ∅) [], bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun r hr => ?_
  exact checkForgery_eq_forgeryWins H dealer r.2.1 r.2.2 r.1 fun e message =>
    signersAt_of_mem_support_simulateQ H (dealtOf H dealer) _ (tsigStart ∅) []
      (fun e message => by simp [Tsig.signersAt, signersAt, tsigStart]) r hr e message

/-- `KeyGen` of the dealer is the sampling `prawnsKeyGen` and then the top tree, and its dealt
keys are `dealtWith` on the sampled keys. -/
theorem dealerKeyGen_bind_dealtOf {β : Type}
    (g : Dealt C (OracleComp (unifSpec + hs)) → OracleComp (unifSpec + hs) β) :
    (Tsig.dealerKeyGen H >>= fun dealer => g (dealtOf H dealer)) =
      (liftM (prawnsKeyGen (C := C)) : OracleComp (unifSpec + hs) _) >>= fun x =>
        Tsig.topTree H x.1 x.2.1 >>= fun top => g (dealtWith H x.1 x.2.1 x.2.2 top) := by
  simp only [Tsig.dealerKeyGen, prawnsKeyGen, liftM_bind, liftM_pure, bind_assoc, pure_bind]
  rfl

/-- The game `G^tsig` in the form of the hop games: the keys of `prawnsKeyGen`, the top tree of
the dealer, and the signing phase on them. -/
def tsigGame (adversary : Tsig.Adversary hs C) : OracleComp (unifSpec + hs) Bool :=
  (liftM (prawnsKeyGen (C := C)) : OracleComp (unifSpec + hs) _) >>= fun x =>
    Tsig.topTree H x.1 x.2.1 >>= fun top =>
      tsigGameWith H (dealtWith H x.1 x.2.1 x.2.2 top) adversary

/-- **The last game of the hops is the signing game.** -/
theorem game_eq_tsigGame (adversary : Tsig.Adversary hs C) :
    Tsig.game (Tsig.scheme C H) adversary = tsigGame H adversary :=
  (game_eq_tsigGameWith H adversary).trans
    (dealerKeyGen_bind_dealtOf H fun dealt => tsigGameWith H dealt adversary)

end Game

end ThresholdLeanXmss.Dkg
