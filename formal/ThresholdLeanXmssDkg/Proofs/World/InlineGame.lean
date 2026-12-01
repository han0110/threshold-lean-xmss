module

public import ThresholdLeanXmssDkg.Proofs.World.InlinePrograms
public import ThresholdLeanXmssDkg.Proofs.World.Streams

/-!
# Proofs: the game under a change of the local oracles

The game over a hash and an adversary, after a change `φ` of the local oracles, is the game over
the images of the hash and of the adversary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec
open EthLib.Cryptography.SufCma (runIn)
open ThresholdLeanXmss.Reduction.MapMonad

attribute [local instance] Classical.propDecidable

variable {ι ι' : Type} {hs : OracleSpec ι} {hs' : OracleSpec ι'} {C : Committee} {E : Type}

/-! ## The signing side over the image of the hash -/

section MapMonad

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (f : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), f (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), f (x >>= g) = f x >>= fun b => f (g b))
  (H : Tsig.Hash C m)

include map_pure map_bind

theorem heldAnswer_map_monad (coalition : C.Coalition) (operator : OperatorState C)
    (log : SignLog C) (request : Tsig.Request C) :
    f (heldAnswer H coalition operator log request) =
      heldAnswer (mapHash f H) coalition operator log request := by
  cases request with
  | corrupt i => exact map_pure _
  | tree b => exact map_pure _
  | round1 i J leafIndex message =>
    simp only [heldAnswer]
    split
    · split_ifs
      · exact map_pure _
      · simp only [map_bind, map_pure, eval_map_monad f map_pure map_bind]
    · exact map_pure _
  | round2 i J leafIndex message parts =>
    simp only [heldAnswer]
    split
    · split_ifs
      · exact map_pure _
      · simp only [map_bind, map_pure, eval_map_monad f map_pure map_bind,
          signRound2_map_monad f map_pure map_bind]
    · exact map_pure _

theorem heldSignature_map_monad (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tsig.BottomTree) (leafIndex : LeafIndex) (message : Message) :
    f (heldSignature H publicParam seeds tree leafIndex message) =
      heldSignature (mapHash f H) publicParam seeds tree leafIndex message := by
  simp only [heldSignature, map_bind, F_map_monad f map_pure map_bind,
    signCodeword_map_monad f map_pure map_bind]
  refine bind_congr fun opened => bind_congr fun found => ?_
  rcases found with _ | ⟨randomizer, x⟩
  · exact map_pure _
  · simp only [map_bind, map_pure, HashSig.ofFnInOrder_map_monad f map_pure map_bind,
      treePath_map_monad f map_pure map_bind]
    congr 2
    funext l
    split
    · rw [HashSig.map_monad_map f map_pure map_bind, F_map_monad f map_pure map_bind]
    · exact map_pure _

theorem checkHeld_map_monad {σ : Type} (coalition : C.Coalition) (s : RealState C σ)
    (publicKey : PublicKey) (forgery : Tsig.Forgery) :
    f (checkHeld H coalition s publicKey forgery) =
      checkHeld (mapHash f H) coalition s publicKey forgery := by
  simp only [checkHeld, map_bind, verifyWith_map_monad f map_pure map_bind]
  refine bind_congr fun verified => ?_
  split_ifs
  · simp only [map_pure, pure_bind]
  · split
    · simp only [map_pure, pure_bind]
    · simp only [map_bind, map_pure, heldSignature_map_monad f map_pure map_bind]

end MapMonad

/-! ## The game -/

section Game

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))

theorem simulateQ_wrongOutput (hash : Tsig.Hash C (OracleComp (unifSpec + hs'))) (D : C.Coalition)
    (keys : C.Party → Option (Tsig.Keys C)) (tree : Tree) (outputs : C.Party → Option TreeOutput) :
    simulateQ φ (wrongOutput hash D keys tree outputs) =
      wrongOutput (mapHash (simulateQ φ) hash) D keys tree outputs := by
  simp only [wrongOutput, simulateQ_bind,
    topTree_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
  refine bind_congr fun top => ?_
  cases tree with
  | top =>
    simp only [simulateQ_bind, simulateQ_map, simulateQ_pure,
      topLeaves_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
  | bottom b =>
    simp only [simulateQ_bind, simulateQ_map, simulateQ_pure,
      bottomTree_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]

/-- The oracles of a forger after `φ`. -/
def forgeMap (σ : Type) :
    QueryImpl ((unifSpec + hs') + (Tsig.OperatorSpec C + StateSpec σ))
      (OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ))) :=
  fun t => match t with
    | .inl q => liftComp (φ q) _
    | .inr q => OracleComp.lift
        (OracleSpec.query (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)) (.inr q))

/-- The adversary after `φ`. -/
abbrev Adversary.mapImpl (A : Adversary hs' C E) : Adversary hs C E :=
  ⟨A.net.mapImpl φ, fun out => simulateQ (forgeMap φ A.net.State) (A.forge out)⟩

/-- The monitor after `φ`. -/
def TreeMonitor.mapImpl (monitor : TreeMonitor hs' C) : TreeMonitor hs C :=
  fun keys tree outputs => simulateQ φ (monitor keys tree outputs)

theorem map_bind_treeVote (hash : Hash C (OracleComp (unifSpec + hs'))) (tree : Tree)
    (output : Option TreeOutput) :
    (output.bind (treeVote hash tree)).map (simulateQ φ) =
      output.bind (treeVote (hash.map (simulateQ φ)) tree) := by
  rcases output with _ | output
  · rfl
  · cases tree <;> cases output <;> rfl

theorem simulateQ_signRequest_mapImpl (hash : Hash C (OracleComp (unifSpec + hs')))
    (D : C.Coalition) {σ : Type} (i : C.Party) (leafIndex : LeafIndex) (request : Tsig.Request C)
    (s : RealState C σ) :
    simulateQ φ ((signRequest publicRoles hash D i leafIndex request).run s) =
      (signRequest publicRoles (hash.map (simulateQ φ)) D i leafIndex request).run s := by
  simp only [signRequest, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_modify, simulateQ_bind, pure_bind, bind_assoc]
  simp only [publicRoles, heldAnswer_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
  rfl

variable (hash : Hash C (OracleComp (unifSpec + hs'))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM hs' C E RealSpec TreeOutput)
  (program₁ : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)
  (hprogram : ∀ i operator tree, mapParty φ (program i operator tree) = program₁ i operator tree)

include hprogram

theorem simulateQ_treeRun_mapImpl (A : NetAdversary hs' C E) (monitor : TreeMonitor hs' C)
    (tree : Tree) (s : RealState C A.State) :
    simulateQ φ ((treeRun publicRoles hash circuits settings D program A monitor tree).run s) =
      (treeRun publicRoles (hash.map (simulateQ φ)) circuits settings D program₁ (A.mapImpl φ)
        (monitor.mapImpl φ) tree).run s := by
  simp only [treeRun, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc, simulateQ_executePhase_mapImpl,
    hprogram]
  refine bind_congr fun r => ?_
  simp only [simulateQ_voteRound_mapImpl, map_bind_treeVote]
  rfl

theorem simulateQ_treeRuns_mapImpl (A : NetAdversary hs' C E) (monitor : TreeMonitor hs' C)
    (tree : Tree) (count : ℕ) (s : RealState C A.State) :
    simulateQ φ ((treeRuns publicRoles hash circuits settings D runLimit program A monitor tree
        count).run s) =
      (treeRuns publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit program₁
        (A.mapImpl φ) (monitor.mapImpl φ) tree count).run s := by
  induction count generalizing s with
  | zero => simp [treeRuns]
  | succ count ih =>
    simp only [treeRuns, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_bind, simulateQ_bind,
        simulateQ_treeRun_mapImpl φ hash circuits settings D program program₁ hprogram, ih]
    · simp

theorem simulateQ_treeRequest_mapImpl (A : NetAdversary hs' C E) (monitor : TreeMonitor hs' C)
    (b : Fin (2 ^ LAYER_HEIGHT)) (s : RealState C A.State) :
    simulateQ φ
        ((treeRequest publicRoles hash circuits settings D runLimit program A monitor b).run s) =
      (treeRequest publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit program₁
        (A.mapImpl φ) (monitor.mapImpl φ) b).run s := by
  simp only [treeRequest, StateT.run_bind, StateT.run_get, simulateQ_bind, pure_bind,
    simulateQ_treeRuns_mapImpl φ hash circuits settings D runLimit program program₁ hprogram]
  refine bind_congr fun x => ?_
  split
  · simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, pure_bind,
      bind_assoc, publicRoles, F_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
    rfl
  · simp

theorem simulateQ_realOracles_mapImpl (A : NetAdversary hs' C E) (monitor : TreeMonitor hs' C)
    (request : Tsig.Request C) (s : RealState C A.State) :
    simulateQ φ ((realOracles publicRoles hash circuits settings D runLimit program A monitor
        request).run s) =
      (realOracles publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit program₁
        (A.mapImpl φ) (monitor.mapImpl φ) request).run s := by
  cases request with
  | corrupt i => exact simulateQ_pure φ _
  | tree b =>
    exact simulateQ_treeRequest_mapImpl φ hash circuits settings D runLimit program program₁
      hprogram A monitor b s
  | round1 i J leafIndex message => exact simulateQ_signRequest_mapImpl φ hash D i leafIndex _ s
  | round2 i J leafIndex message parts =>
    exact simulateQ_signRequest_mapImpl φ hash D i leafIndex _ s

omit hprogram in
theorem simulateQ_forgeImpl_liftComp (A : Adversary hs C E) (monitor : TreeMonitor hs C)
    (hash₁ : Hash C (OracleComp (unifSpec + hs)))
    {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (forgeImpl publicRoles hash₁ circuits settings D runLimit program₁ A monitor)
        (liftComp oa ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State))) =
      StateT.lift oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp; rfl
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, simulateQ_bind,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, ih]
    have hq : (liftM (OracleSpec.query t) :
        OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State)) _) =
        OracleComp.lift (OracleSpec.query
          (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State)) (.inl t)) := by
      rcases t with n | x <;> rfl
    rw [hq, simulateQ_lift_query]
    apply StateT.ext
    intro s
    simp [forgeImpl, publicRoles, StateT.run_bind, StateT.run_lift]

theorem simulateQ_run_forgeImpl_mapImpl (A : Adversary hs' C E) (monitor : TreeMonitor hs' C)
    {α : Type}
    (oa : OracleComp ((unifSpec + hs') + (Tsig.OperatorSpec C + StateSpec A.net.State)) α)
    (s : RealState C A.net.State) :
    simulateQ φ ((simulateQ (forgeImpl publicRoles hash circuits settings D runLimit program A
        monitor) oa).run s) =
      (simulateQ (forgeImpl publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit
        program₁ (A.mapImpl φ) (monitor.mapImpl φ))
        (simulateQ (forgeMap φ A.net.State) oa)).run s := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oa]
  refine simulateQ_run_simulateQ φ _ _ (fun t s => ?_) oa s
  rcases t with t | request | _ | state
  · rw [show forgeMap φ A.net.State (.inl t) = liftComp (φ t) _ from rfl,
      simulateQ_forgeImpl_liftComp]
    simp [forgeImpl, publicRoles, StateT.run_lift]
  · rw [show forgeMap φ A.net.State (.inr (.inl request)) = OracleComp.lift (OracleSpec.query
        (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        (.inr (.inl request))) from rfl, simulateQ_lift_query]
    exact simulateQ_realOracles_mapImpl φ hash circuits settings D runLimit program program₁
      hprogram A.net monitor request s
  · rw [show forgeMap φ A.net.State (.inr (.inr .read)) = OracleComp.lift (OracleSpec.query
        (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        (.inr (.inr .read))) from rfl, simulateQ_lift_query]
    change simulateQ φ (StateT.run ((·.adversary) <$> (get : RealM C A.net.State _ _)) s) =
      StateT.run ((·.adversary) <$> (get : RealM C A.net.State _ _)) s
    simp only [StateT.run_map, StateT.run_get, map_pure, simulateQ_pure]
  · rw [show forgeMap φ A.net.State (.inr (.inr (.write state))) = OracleComp.lift (OracleSpec.query
        (spec := (unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec A.net.State))
        (.inr (.inr (.write state)))) from rfl, simulateQ_lift_query]
    change simulateQ φ (StateT.run (modify _ : RealM C A.net.State _ _) s) =
      StateT.run (modify _ : RealM C A.net.State _ _) s
    simp only [StateT.run_modify, simulateQ_pure]

theorem simulateQ_signingPhase_mapImpl (A : Adversary hs' C E) (monitor : TreeMonitor hs' C)
    (s : RealState C A.net.State) :
    simulateQ φ
        ((signingPhase publicRoles hash circuits settings D runLimit program A monitor).run s) =
      (signingPhase publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit program₁
        (A.mapImpl φ) (monitor.mapImpl φ)).run s := by
  simp only [signingPhase, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, simulateQ_bind, simulateQ_pure,
      pure_bind, simulateQ_run_forgeImpl_mapImpl φ hash circuits settings D runLimit program
        program₁ hprogram]
    refine bind_congr fun x => ?_
    simp only [publicRoles, checkHeld_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ)]
    rfl

variable (hcoins : ∀ {β : Type} (oa : ProbComp β),
  simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))

include hcoins in
/-- The game after `φ` is the game over the images of the hash, the programs, the adversary and
the monitor. -/
theorem simulateQ_gameRun_mapImpl (A : Adversary hs' C E) (monitor : TreeMonitor hs' C) :
    simulateQ φ (gameRun publicRoles hash circuits settings D runLimit program A monitor) =
      gameRun publicRoles (hash.map (simulateQ φ)) circuits settings D runLimit program₁
        (A.mapImpl φ) (monitor.mapImpl φ) := by
  simp only [gameRun, StateT.run_bind, simulateQ_bind, simulateQ_pure,
    simulateQ_executePhase_mapImpl, mapParty_seedGen φ hash hcoins]
  refine bind_congr fun state => bind_congr fun keys => ?_
  simp only [simulateQ_voteRound_mapImpl, Option.map_map]
  refine bind_congr fun vote => ?_
  simp only [simulateQ_treeRuns_mapImpl φ hash circuits settings D runLimit program program₁
      hprogram,
    simulateQ_signingPhase_mapImpl φ hash circuits settings D runLimit program program₁ hprogram]

omit hprogram in
/-- The honest run of `honestDkgWith` against the network adversary `net` from `state`. -/
def honestRunFrom {hs₀ : OracleSpec ι} (hash₀ : Hash C (OracleComp (unifSpec + hs₀)))
    (program₀ : C.Party → OperatorState C → Tree → PartyM hs₀ C E RealSpec TreeOutput)
    (net : NetAdversary hs₀ C E) (state : net.State) (b : Fin (2 ^ LAYER_HEIGHT)) :
    OracleComp (unifSpec + hs₀) (SetupOutputs C) := do
  let (state, keys) ← executePhase publicRoles noCoalition net setupRounds state fun i =>
    (seedGen hash₀ i : PartyM hs₀ C E RealSpec (Tsig.Keys C))
  let (state, ok) ← voteRound publicRoles noCoalition net state fun i =>
      (keys i).map fun k => hash₀.voteSeed k.publicParam
  let (_, s) ← (do
      treeRuns publicRoles hash₀ circuits settings noCoalition runLimit program₀ net noMonitor .top
          runLimit
      treeRuns publicRoles hash₀ circuits settings noCoalition runLimit program₀ net noMonitor
          (.bottom b) runLimit).run
    (seedState noCoalition state keys ok)
  pure fun i => ((s.operators i).keys,
    (s.topOutput i).bind fun opened => (s.operators i).top.map fun held => (opened, held.leaves),
    (s.operators i).bottom b)

include hcoins in
theorem simulateQ_honestRunFrom_mapImpl (net : NetAdversary hs' C E) (state : net.State)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ φ (honestRunFrom circuits settings runLimit hash program net state b) =
      honestRunFrom circuits settings runLimit (hash.map (simulateQ φ)) program₁ (net.mapImpl φ)
        state b := by
  have hm : (noMonitor : TreeMonitor hs' C).mapImpl φ = noMonitor := by
    funext keys tree outputs
    exact simulateQ_pure φ false
  simp only [honestRunFrom, StateT.run_bind, simulateQ_bind, simulateQ_pure,
    simulateQ_executePhase_mapImpl, mapParty_seedGen φ hash hcoins]
  refine bind_congr fun r => ?_
  simp only [simulateQ_voteRound_mapImpl, Option.map_map]
  refine bind_congr fun vote => ?_
  simp only [simulateQ_treeRuns_mapImpl φ hash circuits settings noCoalition runLimit program
    program₁ hprogram, hm]

include hcoins in
/-- The honest run after `φ` is the honest run over the images of the hash and the programs. -/
theorem simulateQ_honestDkgWith_mapImpl (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ φ (honestDkgWith (E := E) hash circuits settings runLimit program b) =
      honestDkgWith (hash.map (simulateQ φ)) circuits settings runLimit program₁ b :=
  simulateQ_honestRunFrom_mapImpl φ hash circuits settings runLimit program program₁ hprogram
    hcoins honestNet () b

end Game

/-! ## The games of the claims -/

section Claims

variable (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
  (hcoins : ∀ {β : Type} (oa : ProbComp β),
    simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))
  (hash : Hash C (OracleComp (unifSpec + hs'))) (circuits : Circuits) (settings : Settings)
  (D : C.Coalition) (runLimit : ℕ) [Field E] [Algebra Bit E] (K : Constants C E)

include hcoins

theorem simulateQ_dkgGame_mapImpl (A : Adversary hs' C E) :
    simulateQ φ (dkgGame hash circuits settings D runLimit K A) =
      dkgGame (hash.map (simulateQ φ)) circuits settings D runLimit K (A.mapImpl φ) := by
  have hm : (noMonitor : TreeMonitor hs' C).mapImpl φ = noMonitor := by
    funext keys tree outputs
    exact simulateQ_pure φ false
  rw [dkgGame, dkgGame, simulateQ_map,
    simulateQ_gameRun_mapImpl φ hash circuits settings D runLimit _ _
      (mapParty_treeProgram φ hash K hcoins circuits settings) hcoins, hm]

theorem simulateQ_dkgTreeGame_mapImpl (A : Adversary hs' C E) :
    simulateQ φ (dkgTreeGame hash circuits settings D runLimit K A) =
      dkgTreeGame (hash.map (simulateQ φ)) circuits settings D runLimit K (A.mapImpl φ) := by
  have hm : (wrongOutput hash.toHash D).mapImpl φ =
      wrongOutput (hash.map (simulateQ φ)).toHash D := by
    funext keys tree outputs
    exact simulateQ_wrongOutput φ hash.toHash D keys tree outputs
  rw [dkgTreeGame, dkgTreeGame, simulateQ_map,
    simulateQ_gameRun_mapImpl φ hash circuits settings D runLimit _ _
      (mapParty_treeProgram φ hash K hcoins circuits settings) hcoins, hm]

end Claims

/-! ## The streams of the game as queries -/

section Inline

variable {hs : OracleSpec ι} (real : Hash C (OracleComp (unifSpec + hs)))

theorem simulateQ_eq_self_of_apply {κ₀ : Type} {spec : OracleSpec κ₀}
    (impl : QueryImpl spec (OracleComp spec)) (h : ∀ t, impl t = liftM (OracleSpec.query t))
    {α : Type} (oa : OracleComp spec α) : simulateQ impl oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [h, ih]

theorem simulateQ_inlineStreams_liftStreams {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    simulateQ (inlineStreams real) (liftStreams (C := C) oa) = oa := by
  rw [liftStreams, QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oa]
  refine simulateQ_eq_self_of_apply _ (fun t => ?_) oa
  rcases t with n | x <;> simp [inlineStreams]

theorem simulateQ_inlineStreams_liftComp {β : Type} (oa : ProbComp β) :
    simulateQ (inlineStreams real) (liftComp oa (unifSpec + StreamWorld hs C)) =
      liftComp oa (unifSpec + hs) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_bind, simulateQ_bind]
    congr 1
    funext u
    exact ih u

theorem map_hiddenHash (D : C.Coalition) :
    (hiddenHash real D).map (simulateQ (inlineStreams real)) = real := by
  rcases real with ⟨⟨lanes, prf, mask⟩, commit, derive, sharedKeys, copy, history, digest, coinKey,
    expand, voteSeed, voteTop, voteBottom, stream⟩
  simp only [Hash.map, hiddenHash, mapHash, simulateQ_inlineStreams_liftStreams,
    apply_ite (simulateQ _), simulateQ_HasQuery_query, inlineStreams, ite_self]

theorem simulateQ_forgeMap_of_apply (σ : Type)
    (ψ : QueryImpl ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ))
      (OracleComp ((unifSpec + StreamWorld hs C) + (Tsig.OperatorSpec C + StateSpec σ))))
    (h : ∀ t, simulateQ (forgeMap (inlineStreams real) σ) (ψ t) = liftM (OracleSpec.query t))
    {α : Type} (oa : OracleComp ((unifSpec + hs) + (Tsig.OperatorSpec C + StateSpec σ)) α) :
    simulateQ (forgeMap (inlineStreams real) σ) (simulateQ ψ oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [h, ih]

theorem mapImpl_liftStreams (A : Adversary hs C E) :
    (A.liftStreams).mapImpl (inlineStreams real) = A := by
  obtain ⟨net, forge⟩ := A
  simp only [Adversary.mapImpl, Adversary.liftStreams, NetAdversary.mapImpl]
  congr 1
  · obtain ⟨State, start, round⟩ := net
    rw [simulateQ_inlineStreams_liftStreams]
    congr 1
    funext state sent
    exact simulateQ_inlineStreams_liftStreams real _
  · funext out
    refine simulateQ_forgeMap_of_apply real net.State _ (fun t => ?_) (forge out)
    rcases t with (n | x) | t <;> simp [forgeMap, inlineStreams] <;> rfl

end Inline

end ThresholdLeanXmss.Dkg
