module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Replay

/-!
# The replay of the bottom trees

`givenAnswerGame` is `givenDealerGame` where a request of bottom tree `b` passes the answer of the
dealer to the run of the tree, as `emulatedTreeRequest` does, in the place of `dealerTree`.
`bottomStage` shows that the two games win with the same probability.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgCorrectnessProof.Ready ThresholdLeanXmssSecurity.DkgCorrectnessProof.WorldSplit

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]
  (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition)

/-! ## The code with the answer passed on -/

/-- `secRunD` with the answer `answer` of the dealer in the place of `dealerTree`. -/
def secRunC (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) (answer : Option (Tsig.BottomTree × Digest)) :
    WorldRealM hs C net.State Unit := do
  let s ← get
  if s.runs tree < m.emulated tree then do
    match tree with
    | .top =>
        worldEmulatedRun prims K circuits settings D net emu (topLeak settings dealer.top) ⟨0, 0⟩
          .top
    | .bottom b => do
      match answer with
      | some (bottom, ρ) =>
          worldEmulatedRun prims K circuits settings D net emu (bottomLeak settings b bottom ρ)
            bottom.topSignature.randomizer (.bottom b)
      | none => pure ()
  else
    treeRun worldRoles prims.hash circuits settings D (treeProgram prims.hash K circuits settings)
      net noMonitor tree

/-- `secRunsD` with the answer `answer`. -/
def secRunsC (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) (answer : Option (Tsig.BottomTree × Digest)) :
    ℕ → WorldRealM hs C net.State Unit
  | 0 => pure ()
  | count + 1 => do
    if mayRun runLimit D (← get) tree then
      secRunC prims K circuits settings D m net dealer emu tree answer
      secRunsC m net dealer emu tree answer count

/-- `secTreeRequestD` with the answer of the dealer passed to the run. -/
def secTreeRequestC (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    StateT (TsigState C) (WorldRealM hs C net.State) (Option (Tsig.BottomTree × Digest)) := do
  let answer : Option (Tsig.BottomTree × Digest) ← signLift (treeOracle dealer b)
  if m.skip = false ∨ answer.isSome then
    StateT.lift (secRunsC prims K circuits settings runLimit D m net dealer emu (.bottom b) answer 1)
  let s ← StateT.lift get
  match heldBottom D s.operators b, answer with
  | some tree, some (_, ρ) => pure (some (tree, ρ))
  | _, _ => pure none

/-- `secOraclesD` with `secTreeRequestC`. -/
def secOraclesC (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    QueryImpl (Tsig.OperatorSpec C) (StateT (TsigState C) (WorldRealM hs C net.State)) := fun q =>
  match q with
  | .corrupt i => pure (noAnswer (.corrupt i))
  | .tree b => secTreeRequestC prims K circuits settings runLimit D m net emu dealer b
  | .round1 i J e message => secSignRequest prims dealer i e (.round1 i J e message)
  | .round2 i J e message parts => secSignRequest prims dealer i e (.round2 i J e message parts)

/-- `secSigningD` with `secOraclesC`. -/
def secSigningC (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    WorldRealM hs C A.net.State Bool := do
  let s ← get
  match topHolder D s with
  | none => pure false
  | some _ => do
    let forger : QueryImpl (LocalSpec hs C) (StateT (TsigState C) (WorldRealM hs C A.net.State)) :=
      fun t => StateT.lift (StateT.lift
        (worldRoles.adversary (OracleComp.lift (OracleSpec.query (spec := LocalSpec hs C) t))))
    let cell : QueryImpl (StateSpec A.net.State)
        (StateT (TsigState C) (WorldRealM hs C A.net.State)) := fun q =>
      match q with
      | .read => StateT.lift ((·.adversary) <$> (get : WorldRealM hs C A.net.State _))
      | .write state =>
          StateT.lift (modify fun s : RealState C A.net.State => { s with adversary := state })
    let (forgery, st) ← (simulateQ
      (forger + (secOraclesC prims K circuits settings runLimit D m A.net emu dealer + cell))
      (A.forge ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩)).run (tsigStart D.1)
    realLift (forgeryWins prims.hash.toHash dealer st forgery)

/-- `secRestD` with `secSigningC`. -/
def secRestC (m : Mode) (A : Adversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    WorldRealM hs C A.net.State Bool := do
  let s ← get
  let (state, ok) ← StateT.lift (voteRound worldRoles D A.net s.adversary fun i =>
    ((s.operators i).keys).map fun k => prims.hash.voteSeed k.publicParam)
  set (votedStart D s state ok)
  secRunsC prims K circuits settings runLimit D m A.net dealer (committed ok emu) .top none runLimit
  secSigningC prims K circuits settings runLimit D m A dealer (committed ok emu)

theorem secRunsD_top (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (emu : C.Party → Option (Tsig.Keys C)) :
    ∀ count, secRunsD prims K circuits settings runLimit D m net dealer emu .top count =
      secRunsC prims K circuits settings runLimit D m net dealer emu .top none count
  | 0 => rfl
  | count + 1 => by
    simp only [secRunsD, secRunsC, secRunsD_top m net dealer emu count]
    rfl

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- `givenDealerGame` with the answer of a tree request passed to the run. -/
def givenAnswerGame (A : Adversary (RoSpec hs C) C E) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let r ← free (liftComp (prawnsKeyGen (C := C)) (LocalSpec hs C))
  let top ← dealerTop prims r.1 r.2.1
  let o ← observe A.net.start
  let te ← seedGenTail prims D A.net o.1 o.2 r.1 r.2.2
  (secRestC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A (dealerOf prims r top)
    te.2).run' (startState D te.1 (keysOf r.2.2 te.2))

/-! ## The dealer as computations of `H` -/

section Ro

omit [Field E] [Algebra Bit E] [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

theorem dealtWith_map_monad {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m]
    [LawfulMonad m'] (φ : ∀ {β : Type}, m β → m' β)
    (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
    (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
    (H : Tsig.Hash C m) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (keys : C.Party → Tsig.Keys C) (top : Tsig.TopTree) :
    Dealt.map φ (dealtWith H publicParam seeds keys top) =
      dealtWith (mapHash φ H) publicParam seeds keys top := by
  simp only [Dealt.map, dealtWith,
    ThresholdLeanXmss.Reduction.MapMonad.F_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.eval_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad φ map_pure map_bind,
    ThresholdLeanXmss.Reduction.MapMonad.honestSignature_map_monad φ map_pure map_bind]

/-- The dealer of a run of its top tree, as computations of `H` and `PRG`. -/
def dealerRo (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree) :
    Dealt C (OracleComp (RoSpec hs C)) :=
  dealtWith (roHash prims) r.1 r.2.1 r.2.2 top

theorem dealerOf_eq (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C))
    (top : Tsig.TopTree) :
    dealerOf prims r top = Dealt.map (fun oa => liftComp oa (LocalSpec hs C)) (dealerRo prims r top) := by
  rw [dealerRo, dealtWith_map_monad _ (fun b => by simp) (fun x f => by simp), mapHash_roHash]
  rfl

theorem realLift_pure {σ β : Type} (b : β) :
    (realLift (pure b : OracleComp (LocalSpec hs C) β) : WorldRealM hs C σ β) = pure b :=
  StateT.ext fun s => by simp [realLift, StateT.run_lift]

theorem realLift_bind {σ β γ : Type} (x : OracleComp (LocalSpec hs C) β)
    (f : β → OracleComp (LocalSpec hs C) γ) :
    (realLift (x >>= f) : WorldRealM hs C σ γ) = realLift x >>= fun b => realLift (f b) :=
  StateT.ext fun s => by simp [realLift, free_bind, StateT.run_lift, StateT.run_bind]

theorem signLift_tsigOracles {σ : Type} (H : Tsig.Hash C (OracleComp (LocalSpec hs C)))
    (dealer : Dealt C (OracleComp (LocalSpec hs C))) (request : Tsig.Request C) :
    (signLift (tsigOracles H dealer request) :
      StateT (TsigState C) (WorldRealM hs C σ) (Tsig.OperatorSpec C request)) =
      tsigOracles (mapHash (realLift (σ := σ)) H) (Dealt.map (realLift (σ := σ)) dealer) request :=
  StateT.ext fun st => tsigOracles_map_monad (realLift (σ := σ)) (fun b => realLift_pure b)
    (fun x f => realLift_bind x f) H dealer request st

include prims in
theorem signLift_treeOracle {σ : Type} (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    (signLift (treeOracle dealer b) :
      StateT (TsigState C) (WorldRealM hs C σ) (Option (Tsig.BottomTree × Digest))) =
      treeOracle (Dealt.map (realLift (σ := σ)) dealer) b :=
  signLift_tsigOracles (prims.hash.toHash) dealer (.tree b)

end Ro

/-! ## The replay of a computation of `H` on the real state -/

section RealLift

variable {σ : Type}

/-- The value `v` of the computation `X` of `H` and `PRG` is fixed by the world `w`. -/
def RoDet {α : Type} (X : OracleComp (RoSpec hs C) α) (v : α) (w : StreamState hs C) : Prop :=
  ∃ w0 z, z ∈ support (freeRun prims D X w0) ∧ z.1 = v ∧ z.2 ≤ w

variable {prims D}

omit [Field E] [Algebra Bit E] in
theorem RoDet.mono {α : Type} {X : OracleComp (RoSpec hs C) α} {v : α} {w w' : StreamState hs C}
    (h : RoDet prims D X v w) (hle : w ≤ w') : RoDet prims D X v w' := by
  obtain ⟨w0, z, hz, hv, hw⟩ := h
  exact ⟨w0, z, hz, hv, hw.trans hle⟩

omit [Field E] [Algebra Bit E] in
theorem realLift_replay {α : Type} {X : OracleComp (RoSpec hs C) α} {v : α}
    {w : StreamState hs C} (h : RoDet prims D X v w) (rs : RealState C σ) :
    (simulateQ (streamWorld prims D)
        ((realLift (liftComp X (LocalSpec hs C)) : WorldRealM hs C σ α).run rs)).run w =
      pure ((v, rs), w) := by
  obtain ⟨w0, z, hz, rfl, hle⟩ := h
  simp only [realLift, StateT.run_lift, simulateQ_bind, StateT.run_bind]
  rw [show (simulateQ (streamWorld prims D) (free (liftComp X (LocalSpec hs C)))).run w =
    freeRun prims D X w from rfl, freeRun_replay_eq prims D X w0 z hz w hle]
  simp

omit [Field E] [Algebra Bit E] in
theorem realLift_support {α : Type} {X : OracleComp (RoSpec hs C) α} (rs : RealState C σ)
    (w : StreamState hs C) (z : (α × RealState C σ) × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      ((realLift (liftComp X (LocalSpec hs C)) : WorldRealM hs C σ α).run rs)).run w)) :
    RoDet prims D X z.1.1 z.2 ∧ z.1.2 = rs ∧ w ≤ z.2 := by
  simp only [realLift, StateT.run_lift, simulateQ_bind, StateT.run_bind] at hz
  rw [show (simulateQ (streamWorld prims D) (free (liftComp X (LocalSpec hs C)))).run w =
    freeRun prims D X w from rfl] at hz
  simp only [simulateQ_pure, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨⟨w, y, hy, rfl, le_rfl⟩, rfl, simulateQ_le prims D _ w y hy⟩

end RealLift

/-! ## Runs of the signing phase under an invariant -/

section Inv

omit [Field E] [Algebra Bit E]

variable {σ : Type} (Inv : TsigState C → StreamState hs C → Prop)

/-- Two computations of the signing phase with the same law from each state that satisfies
`Inv`. -/
def RunEqI {α : Type} (x y : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop :=
  ∀ st rs w, Inv st w →
    (simulateQ (streamWorld prims D) ((x.run st).run rs)).run w =ᵈ
      (simulateQ (streamWorld prims D) ((y.run st).run rs)).run w

/-- A computation of the signing phase that keeps `Inv`. -/
def PresI {α : Type} (y : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop :=
  ∀ st rs w, Inv st w → ∀ z ∈ support ((simulateQ (streamWorld prims D) ((y.run st).run rs)).run w),
    Inv z.1.1.2 z.2

/-- A computation of the signing phase that keeps `Inv` from the state `a`. -/
def PresAt {α : Type} (a : TsigState C) (y : StateT (TsigState C) (WorldRealM hs C σ) α) : Prop :=
  ∀ rs w, Inv a w → ∀ z ∈ support ((simulateQ (streamWorld prims D) ((y.run a).run rs)).run w),
    Inv z.1.1.2 z.2

variable {prims D Inv}

theorem RunEqI.refl {α : Type} (x : StateT (TsigState C) (WorldRealM hs C σ) α) :
    RunEqI prims D Inv x x :=
  fun _ _ _ _ => .rfl

theorem RunEqI.bind_support {α β : Type} {x y : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f g : α → StateT (TsigState C) (WorldRealM hs C σ) β} (h : RunEqI prims D Inv x y)
    (hfg : ∀ st rs w, Inv st w →
      ∀ z ∈ support ((simulateQ (streamWorld prims D) ((y.run st).run rs)).run w),
      (simulateQ (streamWorld prims D) (((f z.1.1.1).run z.1.1.2).run z.1.2)).run z.2 =ᵈ
        (simulateQ (streamWorld prims D) (((g z.1.1.1).run z.1.1.2).run z.1.2)).run z.2) :
    RunEqI prims D Inv (x >>= f) (y >>= g) := fun st rs w hw => by
  simp only [StateT.run_bind, simulateQ_bind]
  refine ((h st rs w hw).bind_left _).trans ?_
  exact OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => hfg st rs w hw z hz

theorem RunEqI.bind {α β : Type} {x y : StateT (TsigState C) (WorldRealM hs C σ) α}
    {f g : α → StateT (TsigState C) (WorldRealM hs C σ) β} (h : RunEqI prims D Inv x y)
    (hp : PresI prims D Inv y) (hfg : ∀ a, RunEqI prims D Inv (f a) (g a)) :
    RunEqI prims D Inv (x >>= f) (y >>= g) :=
  h.bind_support fun st rs w hw z hz => hfg z.1.1.1 z.1.1.2 z.1.2 z.2 (hp st rs w hw z hz)

theorem PresI.pure {α : Type} (a : α) :
    PresI prims D Inv (Pure.pure a : StateT (TsigState C) (WorldRealM hs C σ) α) := by
  intro st rs w hw z hz
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hw

theorem PresI.bind {α β : Type} {y : StateT (TsigState C) (WorldRealM hs C σ) α}
    {g : α → StateT (TsigState C) (WorldRealM hs C σ) β}
    (hp : PresI prims D Inv y) (hg : ∀ a, PresI prims D Inv (g a)) :
    PresI prims D Inv (y >>= g) := by
  intro st rs w hw z hz
  simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨p, hpz, hz⟩ := hz
  exact hg p.1.1.1 p.1.1.2 p.1.2 p.2 (hp st rs w hw p hpz) z hz

theorem PresI.lift (hmono : ∀ st w w', Inv st w → w ≤ w' → Inv st w') {α : Type}
    (x : WorldRealM hs C σ α) :
    PresI prims D Inv (StateT.lift x : StateT (TsigState C) (WorldRealM hs C σ) α) := by
  intro st rs w hw z hz
  simp only [StateT.run_lift, StateT.run_bind, simulateQ_bind, simulateQ_pure, StateT.run_pure,
    support_bind, Set.mem_iUnion] at hz
  obtain ⟨p, hpz, hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hmono st w p.2 hw (simulateQ_le prims D _ w p hpz)

theorem PresAt.of {α : Type} {y : StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : PresI prims D Inv y) (a : TsigState C) : PresAt prims D Inv a y :=
  fun rs w hw z hz => h a rs w hw z hz

theorem PresI.get_bind {α : Type} {g : TsigState C → StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : ∀ a, PresAt prims D Inv a (g a)) : PresI prims D Inv (get >>= g) := by
  intro st rs w hw z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact h st rs w hw z hz

theorem PresAt.set_bind {α : Type} {a b : TsigState C}
    {k : PUnit → StateT (TsigState C) (WorldRealM hs C σ) α}
    (hab : ∀ w, Inv a w → Inv b w) (h : PresAt prims D Inv b (k ())) :
    PresAt prims D Inv a (set b >>= k) := by
  intro rs w hw z hz
  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
  exact h rs w (hab w hw) z hz

theorem PresI.map {α β : Type} (f : α → β) {y : StateT (TsigState C) (WorldRealM hs C σ) α}
    (h : PresI prims D Inv y) : PresI prims D Inv (f <$> y) := by
  intro st rs w hw z hz
  simp only [StateT.run_map, simulateQ_map, support_map, Set.mem_image] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact h st rs w hw p hp

theorem PresI.modify {f : TsigState C → TsigState C} (hf : ∀ st w, Inv st w → Inv (f st) w) :
    PresI prims D Inv (modify f : StateT (TsigState C) (WorldRealM hs C σ) PUnit) := by
  intro st rs w hw z hz
  simp only [StateT.run_modify, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact hf st w hw

theorem RunEqI.simulateQ {κ : Type} {spec : OracleSpec κ}
    {implL implR : QueryImpl spec (StateT (TsigState C) (WorldRealM hs C σ))}
    (h : ∀ t, RunEqI prims D Inv (implL t) (implR t)) (hp : ∀ t, PresI prims D Inv (implR t))
    {α : Type} (oa : OracleComp spec α) :
    RunEqI prims D Inv (simulateQ implL oa) (simulateQ implR oa) ∧
      PresI prims D Inv (simulateQ implR oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using ⟨RunEqI.refl (pure a), PresI.pure a⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact ⟨(h t).bind (hp t) fun u => (ih u).1, (hp t).bind fun u => (ih u).2⟩

end Inv

/-! ## The invariant of the stored bottom trees -/

section Trees

omit [Field E] [Algebra Bit E]

variable {σ : Type} (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C))
  (top : Tsig.TopTree)

/-- Each stored bottom tree is the bottom tree of the dealer, fixed by the world. -/
def TreesInv (st : TsigState C) (w : StreamState hs C) : Prop :=
  ∀ b v, st.trees b = some v → RoDet prims D ((dealerRo prims r top).bottom b) v w

/-- The dealer of the world. -/
abbrev worldDealt (σ : Type) : Dealt C (WorldRealM hs C σ) :=
  Dealt.map (realLift (σ := σ)) (dealerOf prims r top)

variable {prims D r top}

theorem TreesInv.mono {st : TsigState C} {w w' : StreamState hs C}
    (h : TreesInv prims D r top st w) (hle : w ≤ w') : TreesInv prims D r top st w' :=
  fun b v hb => (h b v hb).mono hle

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem worldDealt_bottom (b : Fin (2 ^ LAYER_HEIGHT)) :
    (worldDealt prims r top σ).bottom b =
      realLift (liftComp ((dealerRo prims r top).bottom b) (LocalSpec hs C)) := by
  simp only [worldDealt, dealerOf_eq]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem worldDealt_value (x : Tsig.Point) :
    (worldDealt prims r top σ).value x =
      realLift (liftComp ((dealerRo prims r top).value x) (LocalSpec hs C)) := by
  simp only [worldDealt, dealerOf_eq]
  rfl

theorem presI_bottomOnce (b : Fin (2 ^ LAYER_HEIGHT)) :
    PresI prims D (TreesInv prims D r top) (bottomOnce (worldDealt prims r top σ) b) := by
  intro st rs w hw z hz
  simp only [bottomOnce, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hb : st.trees b with
  | some t =>
    simp only [hb, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hw
  | none =>
    simp only [hb, worldDealt_bottom, liftM, monadLift, MonadLift.monadLift, StateT.run_bind,
      StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
      simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨hdet, -, hle⟩ := realLift_support rs w p hp
    intro b' v hb'
    by_cases e : b' = b
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hb'
      subst hb'
      exact hdet
    · simp only [Function.update_of_ne e] at hb'
      exact (hw b' v hb').mono hle

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem liftM_tsig {α : Type} (x : WorldRealM hs C σ α) :
    (liftM x : StateT (TsigState C) (WorldRealM hs C σ) α) = StateT.lift x := rfl

theorem treesInv_init (w : StreamState hs C) : TreesInv prims D r top (tsigStart D.1) w := by
  intro b v h
  simp [tsigStart] at h

/-- The answer of the dealer to `tree b` is fixed by the world after it. -/
theorem treeAnswer_det (b : Fin (2 ^ LAYER_HEIGHT)) (st : TsigState C) (rs : RealState C σ)
    (w : StreamState hs C) (hw : TreesInv prims D r top st w)
    (z : ((Option (Tsig.BottomTree × Digest) × TsigState C) × RealState C σ) × StreamState hs C)
    (hz : z ∈ support ((simulateQ (streamWorld prims D)
      (((treeOracle (worldDealt prims r top σ) b).run st).run rs)).run w))
    (t : Tsig.BottomTree) (ρ : Digest) (ht : z.1.1.1 = some (t, ρ)) :
    RoDet prims D ((dealerRo prims r top).bottom b) (some t) z.2 ∧
      RoDet prims D ((dealerRo prims r top).value (.randomizer .top (topKey b))) ρ z.2 := by
  simp only [treeOracle, bottomOnce, StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hb : st.trees b with
  | some v =>
    simp only [hb, StateT.run_pure, pure_bind] at hz
    cases v with
    | none =>
      simp at hz
      subst hz
      simp at ht
    | some t' =>
      simp only [liftM_tsig, worldDealt_value, StateT.run_bind, StateT.run_lift, bind_assoc,
        pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨p, hp, hz⟩ := hz
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨hdet, -, hle⟩ := realLift_support rs w p hp
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨(hw b _ hb).mono hle, hdet⟩
  | none =>
    simp only [hb, worldDealt_bottom, liftM_tsig, StateT.run_bind, StateT.run_lift,
      StateT.run_modify, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨hdet1, -, hle1⟩ := realLift_support rs w p hp
    rcases hv : p.1.1 with _ | t'
    · simp [hv] at hz
      subst hz
      simp at ht
    · simp only [hv, StateT.run_pure, simulateQ_pure] at hz
      obtain ⟨q, hq, hz⟩ := hz
      simp only [support_pure, Set.mem_singleton_iff] at hq
      subst hq
      simp only [worldDealt_value, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨q, hq, hz⟩ := hz
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨hdet2, -, hle2⟩ := realLift_support p.1.2 p.2 q hq
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rw [hv] at hdet1
      exact ⟨hdet1.mono hle2, hdet2⟩

/-- With the answer fixed by the world, `dealerTree` gives the answer again and changes no
state. -/
theorem dealerTree_replay (b : Fin (2 ^ LAYER_HEIGHT)) {t : Tsig.BottomTree} {ρ : Digest}
    {w : StreamState hs C} (h1 : RoDet prims D ((dealerRo prims r top).bottom b) (some t) w)
    (h2 : RoDet prims D ((dealerRo prims r top).value (.randomizer .top (topKey b))) ρ w)
    (s : RealState C σ) :
    (simulateQ (streamWorld prims D) ((dealerTree (dealerOf prims r top) b).run s)).run w =
      pure ((some (t, ρ), s), w) := by
  unfold dealerTree
  rw [dealerOf_eq]
  simp only [Dealt.map]
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, realLift_replay h1, pure_bind]
  dsimp only
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, realLift_replay h2, pure_bind]
  simp

theorem presI_tsigOracles (H : Tsig.Hash C (WorldRealM hs C σ)) (q : Tsig.Request C) :
    PresI prims D (TreesInv prims D r top) (tsigOracles H (worldDealt prims r top σ) q) := by
  have hmono : ∀ st w w', TreesInv prims D r top st w → w ≤ w' → TreesInv prims D r top st w' :=
    fun _ _ _ h hle => h.mono hle
  cases q with
  | corrupt i =>
    dsimp only [tsigOracles, corruptOracle]
    refine PresI.get_bind fun a => ?_
    split
    · exact PresAt.of (PresI.pure _) a
    · exact PresAt.set_bind (fun _ h => h) (PresAt.of (PresI.pure _) _)
  | tree b =>
    dsimp only [tsigOracles, treeOracle]
    refine PresI.bind (presI_bottomOnce b) fun o => ?_
    rcases o with _ | tree
    · exact PresI.pure _
    · exact PresI.bind (PresI.lift hmono _) fun _ => PresI.pure _
  | round1 i J e message =>
    dsimp only [tsigOracles, round1Oracle]
    refine PresI.get_bind fun a => ?_
    split
    · exact PresAt.of (PresI.pure _) a
    · refine PresAt.set_bind (fun _ h => h) (PresAt.of ?_ _)
      exact PresI.map _ (PresI.lift hmono _)
  | round2 i J e message parts =>
    dsimp only [tsigOracles, round2Oracle]
    refine PresI.get_bind fun a => ?_
    split
    · exact PresAt.of (PresI.pure _) a
    · refine PresAt.of ?_ a
      refine PresI.bind (presI_bottomOnce _) fun o => ?_
      rcases o with _ | tree
      · exact PresI.pure _
      · refine PresI.bind (PresI.lift hmono _) fun own => ?_
        refine PresI.bind (PresI.lift hmono _) fun o => ?_
        rcases o with _ | values
        · exact PresI.pure _
        · exact PresI.bind (PresI.modify fun _ _ h => h) fun _ => PresI.pure _

theorem presI_secSignRequest (i : C.Party) (e : LeafIndex) (q : Tsig.Request C) :
    PresI prims D (TreesInv prims D r top)
      (secSignRequest prims (σ := σ) (dealerOf prims r top) i e q) := by
  have hmono : ∀ st w w', TreesInv prims D r top st w → w ≤ w' → TreesInv prims D r top st w' :=
    fun _ _ _ h hle => h.mono hle
  unfold secSignRequest
  refine PresI.bind (PresI.lift hmono _) fun _ => PresI.bind (PresI.lift hmono _) fun s => ?_
  split
  · rw [signLift_tsigOracles]
    exact presI_tsigOracles _ q
  · exact PresI.pure _

end Trees

/-! ## The stage -/

section Stage

theorem secRunsD_answer (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree)
    (emu : C.Party → Option (Tsig.Keys C)) (b : Fin (2 ^ LAYER_HEIGHT)) {t : Tsig.BottomTree}
    {ρ : Digest} {w : StreamState hs C}
    (h1 : RoDet prims D ((dealerRo prims r top).bottom b) (some t) w)
    (h2 : RoDet prims D ((dealerRo prims r top).value (.randomizer .top (topKey b))) ρ w)
    (rs : RealState C net.State) :
    (simulateQ (streamWorld prims D)
      ((secRunsD prims K circuits settings runLimit D m net (dealerOf prims r top) emu (.bottom b)
        1).run rs)).run w =
    (simulateQ (streamWorld prims D)
      ((secRunsC prims K circuits settings runLimit D m net (dealerOf prims r top) emu (.bottom b)
        (some (t, ρ)) 1).run rs)).run w := by
  simp only [secRunsD, secRunsC, secRunD, secRunC, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · by_cases hlt : rs.runs (.bottom b) < m.emulated (.bottom b)
    · simp only [StateT.run_get, simulateQ_pure, StateT.run_pure, pure_bind, hlt, ite_true,
        StateT.run_bind, simulateQ_bind, dealerTree_replay b h1 h2]
    · simp only [StateT.run_get, simulateQ_pure, StateT.run_pure, pure_bind, hlt, ite_false,
        StateT.run_bind, simulateQ_bind]
  · rfl

theorem runEqI_secTreeRequest (m : Mode) (hskip : m.skip = true) (net : NetAdversary (RoSpec hs C) C E)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree)
    (emu : C.Party → Option (Tsig.Keys C)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    RunEqI prims D (TreesInv prims D r top)
      (secTreeRequestD prims K circuits settings runLimit D m net emu (dealerOf prims r top) b)
      (secTreeRequestC prims K circuits settings runLimit D m net emu (dealerOf prims r top) b) := by
  unfold secTreeRequestD secTreeRequestC
  rw [signLift_treeOracle prims]
  refine RunEqI.bind_support (RunEqI.refl _) fun st rs w hw z hz => ?_
  obtain ⟨⟨⟨answer, st'⟩, rs'⟩, w'⟩ := z
  rcases answer with _ | ⟨t, ρ⟩
  · simp [hskip]
  · obtain ⟨h1, h2⟩ := treeAnswer_det b st rs w hw _ hz t ρ rfl
    simp only [hskip, Option.isSome_some, or_true, ite_true, StateT.run_bind, StateT.run_lift,
      simulateQ_bind, bind_assoc]
    rw [secRunsD_answer prims K circuits settings runLimit D m net r top emu b h1 h2]
    exact EvalDistEq.refl _

theorem presI_secTreeRequestC (m : Mode) (net : NetAdversary (RoSpec hs C) C E)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree)
    (emu : C.Party → Option (Tsig.Keys C)) (b : Fin (2 ^ LAYER_HEIGHT)) :
    PresI prims D (TreesInv prims D r top)
      (secTreeRequestC prims K circuits settings runLimit D m net emu (dealerOf prims r top) b) := by
  have hmono : ∀ st w w', TreesInv prims D r top st w → w ≤ w' → TreesInv prims D r top st w' :=
    fun _ _ _ h hle => h.mono hle
  unfold secTreeRequestC
  rw [signLift_treeOracle prims]
  refine PresI.bind (presI_tsigOracles (mapHash (realLift (σ := net.State)) prims.hash.toHash) (.tree b)) fun answer => ?_
  have hk : ∀ s : RealState C net.State, PresI prims D (TreesInv prims D r top)
      (match heldBottom D s.operators b, answer with
        | some tree, some (_, ρ) =>
            (pure (some (tree, ρ)) : StateT (TsigState C) (WorldRealM hs C net.State) _)
        | _, _ => pure none) := fun s => by
    split <;> exact PresI.pure _
  dsimp only
  split
  · exact PresI.bind (PresI.lift hmono _) fun _ => PresI.bind (PresI.lift hmono _) hk
  · exact PresI.bind (PresI.lift hmono _) hk

theorem secSigning_bottom (A : Adversary (RoSpec hs C) C E)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C)) (top : Tsig.TopTree)
    (emu : C.Party → Option (Tsig.Keys C)) (rs : RealState C A.net.State) (w : StreamState hs C) :
    (simulateQ (streamWorld prims D)
      ((secSigningD prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A
        (dealerOf prims r top) emu).run rs)).run w =ᵈ
    (simulateQ (streamWorld prims D)
      ((secSigningC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A
        (dealerOf prims r top) emu).run rs)).run w := by
  have hmono : ∀ st w w', TreesInv prims D r top st w → w ≤ w' → TreesInv prims D r top st w' :=
    fun _ _ _ h hle => h.mono hle
  unfold secSigningD secSigningC
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  generalize topHolder D rs = o
  rcases o with _ | holder
  · exact EvalDistEq.refl _
  · simp only [StateT.run_bind, simulateQ_bind]
    refine EvalDistEq.bind_left ?_ _
    refine (RunEqI.simulateQ (fun t => ?_) (fun t => ?_) _).1 _ rs w (treesInv_init (prims := prims) (r := r) (top := top) w)
    · rcases t with t | q | q
      · simp only [QueryImpl.add_apply_inl]
        exact RunEqI.refl _
      · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
        rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact RunEqI.refl _
        · exact runEqI_secTreeRequest prims K circuits settings runLimit D _ rfl A.net r top emu b
        · exact RunEqI.refl _
        · exact RunEqI.refl _
      · simp only [QueryImpl.add_apply_inr]
        exact RunEqI.refl _
    · rcases t with t | q | q
      · simp only [QueryImpl.add_apply_inl]
        exact PresI.lift hmono _
      · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
        rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
        · exact PresI.pure _
        · exact presI_secTreeRequestC prims K circuits settings runLimit D _ A.net r top emu b
        · exact presI_secSignRequest i e _
        · exact presI_secSignRequest i e _
      · simp only [QueryImpl.add_apply_inr]
        rcases q with _ | _
        · exact PresI.lift hmono _
        · exact PresI.lift hmono _

end Stage

/-- `givenDealerGame` and `givenAnswerGame` win with the same probability. -/
def BottomStage : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E),
    streamAccepts prims D (givenDealerGame prims K circuits settings runLimit D A) =
      streamAccepts prims D (givenAnswerGame prims K circuits settings runLimit D A)

theorem bottomStage : BottomStage prims K circuits settings runLimit := fun D A => by
  unfold streamAccepts
  suffices h : WorldRun (streamWorld prims D) (givenDealerGame prims K circuits settings runLimit D A)
      (givenAnswerGame prims K circuits settings runLimit D A) by
    rw [(h (∅, ∅)).prEvent_eq]
  unfold givenDealerGame givenAnswerGame
  refine WorldRun.bind_right _ _ fun r => WorldRun.bind_right _ _ fun top =>
    WorldRun.bind_right _ _ fun o => WorldRun.bind_right _ _ fun te => fun w => ?_
  simp only [StateT.run'_eq, secRestD, secRestC, secRunsD_top, StateT.run_bind, simulateQ_map,
    simulateQ_bind, StateT.run_map]
  refine EvalDistEq.map_congr _ ?_
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun v =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun p =>
      secSigning_bottom prims K circuits settings runLimit D A r top (committed v.1.1.2 te.2) p.1.2 p.2

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ) (Th : HashInput → HashOutput)
  (aes : Aes)

/-- `givenAnswerGame` wins at most as often as `forgerWorldGame` in the typed world, for a
positive run limit. -/
def ShapeStage : Prop :=
  0 < runLimit → ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
    streamAccepts (Primitives.typed Th aes) D
        (givenAnswerGame (Primitives.typed Th aes) K circuits settings runLimit D A.liftStreams) ≤
      streamAccepts (Primitives.typed Th aes) D
        (forgerWorldGame (Primitives.typed Th aes) K circuits settings runLimit D A)

/-- `StructureStage` from the two stages. -/
theorem structureStage_of_shapeStage (shape : ShapeStage K circuits settings runLimit Th aes) :
    StructureStage K circuits settings runLimit Th aes := fun hrun D A =>
  ((bottomStage (Primitives.typed Th aes) K circuits settings runLimit) D A.liftStreams).trans_le
    (shape hrun D A)

end ThresholdLeanXmssSecurity.DkgSecurityProof
