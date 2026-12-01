module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.Shape

/-!
# `ShapeStage`

`givenAnswerGame` and `forgerWorldGame` both start with the keys of `prawnsKeyGen` and the top tree
of the dealer. `SeedGenShape` gives the seed generation of the forger the law of the start of `A`
and `seedGenTail`. Then both games vote on the same ballots, and the forger wins at least as
often, because it also wins with no top holder when the idle forgery wins.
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

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C) (D : C.Coalition)

/-! ## The corruption calls -/

/-- A corruption call of the forger. -/
def corruptW (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) (i : C.Party) :
    WorldM hs C (Option (Tsig.Keys C)) :=
  worldTsig prims dealt (.corrupt i)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem corruptCall_run (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) (i : C.Party)
    (S : Finset C.Party) (hcard : ¬ C.t - 1 < (insert i S).card) (log : CallLog hs) :
    ((corruptW prims dealt i).run log).run ⟨S, fun _ => none, [], fun _ => none⟩ =
      pure ((some (dealt.keys i), log), ⟨insert i S, fun _ => none, [], fun _ => none⟩) := by
  change ((StateT.lift (corruptOracle dealt i) : WorldM hs C (Option (Tsig.Keys C))).run log).run
    ⟨S, fun _ => none, [], fun _ => none⟩ = _
  unfold corruptOracle
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, pure_bind, hcard, ↓reduceIte,
    StateT.run_set, StateT.run_pure, bind_assoc]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The corruption calls of the forger for the operators of `l`. -/
theorem corrupt_mapM (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) :
    ∀ (l : List C.Party) (S : Finset C.Party), S ∪ (l.filter (· ∈ D.1)).toFinset ⊆ D.1 →
      ∀ log : CallLog hs,
      ((l.mapM fun i => if i ∈ D.1 then corruptW prims dealt i else pure none).run log).run
          ⟨S, fun _ => none, [], fun _ => none⟩ =
        pure ((l.map fun i => if i ∈ D.1 then some (dealt.keys i) else none, log),
          ⟨S ∪ (l.filter (· ∈ D.1)).toFinset, fun _ => none, [], fun _ => none⟩)
  | [], S, _, log => by simp
  | i :: l, S, hS, log => by
    rw [List.mapM_cons]
    by_cases hi : i ∈ D.1
    · have hcard : ¬ C.t - 1 < (insert i S).card := not_lt.2 ((Finset.card_le_card
        (Finset.insert_subset hi (fun x hx => hS (Finset.mem_union_left _ hx)))).trans D.2)
      have hset : S ∪ ((i :: l).filter (· ∈ D.1)).toFinset =
          insert i S ∪ (l.filter (· ∈ D.1)).toFinset := by
        ext x
        by_cases hx : x = i
        · subst hx
          simp [hi]
        · simp [hx, hi]
      have hS' : insert i S ∪ (l.filter (· ∈ D.1)).toFinset ⊆ D.1 := hset ▸ hS
      simp only [hi, ↓reduceIte, StateT.run_bind, corruptCall_run prims dealt i S hcard, pure_bind,
        corrupt_mapM dealt l (insert i S) hS' log, StateT.run_pure, List.map_cons, hset]
    · have hset : S ∪ ((i :: l).filter (· ∈ D.1)).toFinset = S ∪ (l.filter (· ∈ D.1)).toFinset := by
        simp [hi]
      have hS' : S ∪ (l.filter (· ∈ D.1)).toFinset ⊆ D.1 := hset ▸ hS
      simp only [hi, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind,
        corrupt_mapM dealt l S hS' log, List.map_cons, hset]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem corrupt_parties (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C)))) (log : CallLog hs) :
    ((C.parties.mapM fun i => if i ∈ D.1 then corruptW prims dealt i else pure none).run log).run
        (tsigStart ∅) =
      pure ((C.parties.map fun i => if i ∈ D.1 then some (dealt.keys i) else none, log),
        tsigStart D.1) := by
  have hset : (∅ : Finset C.Party) ∪ (C.parties.filter (· ∈ D.1)).toFinset = D.1 := by
    ext x
    simp [Committee.parties]
  have h := corrupt_mapM prims D dealt C.parties ∅ (by rw [hset]) log
  rw [hset] at h
  exact h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem corrupt_getD (g : C.Party → Option (Tsig.Keys C)) (i : C.Party) :
    (C.parties.map g).getD i.val none = g i := by
  simp [Committee.parties]

/-! ## The keys of the dealer -/

section Keys

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- `forgerWorldGame` after the keys of the dealer. -/
def forgerFrom (A : Adversary hs C E) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    OracleComp (WorldSpec (RoSpec hs C)) Bool := do
  let dealt := Dealt.map (fun oa => free oa) dealer
  let ((forgery, _), st) ← ((bodyW prims K circuits settings runLimit D dealt A
    ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩).run []).run (tsigStart ∅)
  forgeryWins (worldHash prims) dealt st forgery

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem forgerWorldGame_eq (A : Adversary hs C E) :
    forgerWorldGame prims K circuits settings runLimit D A =
      free (Tsig.dealerKeyGen prims.hash.toHash) >>= fun dealer =>
        forgerFrom prims D K circuits settings runLimit A (dealtOf prims.hash.toHash dealer) := by
  unfold forgerWorldGame forgerFrom
  refine bind_congr fun dealer => ?_
  rw [dealtOf_map_monad (fun oa => free oa) (fun b => free_pure b) (fun x f => free_bind x f)]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem free_dealerKeyGen_bind {β : Type}
    (G : Dealt C (OracleComp (LocalSpec hs C)) → OracleComp (WorldSpec (RoSpec hs C)) β) :
    (free (Tsig.dealerKeyGen prims.hash.toHash) >>= fun dealer =>
        G (dealtOf prims.hash.toHash dealer)) =
      free (liftComp (prawnsKeyGen (C := C)) (LocalSpec hs C)) >>= fun r =>
        dealerTop prims r.1 r.2.1 >>= fun top => G (dealerOf prims r top) := by
  have h := dealerKeyGen_bind_dealtOf prims.hash.toHash
    (fun d => (pure d : OracleComp (LocalSpec hs C) _))
  have h2 := congrArg (fun x => free x >>= G) h
  simp only [free_bind, free_pure, bind_assoc, pure_bind] at h2
  rw [h2]
  simp only [← free_topTree]
  rfl

end Keys

/-! ## The probability of a win -/

/-- The probability that `P` gives `true` in `streamWorld` from the world `w`. -/
def evt (P : OracleComp (WorldSpec (RoSpec hs C)) Bool) (w : StreamState hs C) : ENNReal :=
  Pr{let z ← (simulateQ (streamWorld prims D) P).run w}[z.1 = true]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem mem_support_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) {z : α}
    (hz : z ∈ support my) : z ∈ support mx := by
  have hp := (prEvent_pos_iff my (· = z)).2 ⟨z, hz, rfl⟩
  rw [← h.prEvent_eq] at hp
  obtain ⟨x, hx, rfl⟩ := (prEvent_pos_iff mx _).1 hp
  exact hx

theorem evt_bind_mono_of_support {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) Bool}
    (h : ∀ a ∈ support x, ∀ w, evt prims D (f a) w ≤ evt prims D (g a) w) (w : StreamState hs C) :
    evt prims D (x >>= f) w ≤ evt prims D (x >>= g) w := by
  unfold evt
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a ha => ?_
  exact h a.1 (OracleComp.support_simulateQ_run'_subset
    (streamWorld prims D) _ w (by rw [StateT.run'_eq, support_map]; exact ⟨a, ha, rfl⟩)) a.2

theorem evt_bind_mono {α : Type} (x : OracleComp (WorldSpec (RoSpec hs C)) α)
    {f g : α → OracleComp (WorldSpec (RoSpec hs C)) Bool}
    (h : ∀ a w, evt prims D (f a) w ≤ evt prims D (g a) w) (w : StreamState hs C) :
    evt prims D (x >>= f) w ≤ evt prims D (x >>= g) w :=
  evt_bind_mono_of_support prims D x (fun a _ w => h a w) w

/-- A computation of the world against a computation of the forger with the law of its run, the
log dropped and the state `st` of the signing phase kept. A bound after each result gives the
bound for the whole. -/
theorem evt_drop_le {α : Type} {x : OracleComp (WorldSpec (RoSpec hs C)) α} {y : WorldM hs C α}
    {log : CallLog hs} {st : TsigState C}
    (hxy : ∀ w, (fun z => ((z.1.1.1, z.1.2), z.2)) <$>
        (simulateQ (streamWorld prims D) ((y.run log).run st)).run w =ᵈ
      (fun p => ((p.1, st), p.2)) <$> (simulateQ (streamWorld prims D) x).run w)
    {G : α → OracleComp (WorldSpec (RoSpec hs C)) Bool}
    {F : (α × CallLog hs) × TsigState C → OracleComp (WorldSpec (RoSpec hs C)) Bool}
    (h : ∀ q : (α × CallLog hs) × TsigState C, q.2 = st → ∀ w,
      evt prims D (G q.1.1) w ≤ evt prims D (F q) w) (w : StreamState hs C) :
    evt prims D (x >>= G) w ≤ evt prims D (((y.run log).run st) >>= F) w := by
  have hst : ∀ q ∈ support ((simulateQ (streamWorld prims D) ((y.run log).run st)).run w),
      q.1.2 = st := by
    intro q hq
    have hm : ((q.1.1.1, q.1.2), q.2) ∈ support ((fun p => ((p.1, st), p.2)) <$>
        (simulateQ (streamWorld prims D) x).run w) := by
      refine mem_support_of_evalDistEq (hxy w).symm ?_
      rw [support_map]
      exact ⟨q, hq, rfl⟩
    rw [support_map] at hm
    obtain ⟨p, -, hp⟩ := hm
    simp only [Prod.mk.injEq] at hp
    exact hp.1.2.symm
  unfold evt
  simp only [simulateQ_bind, StateT.run_bind]
  calc Pr{let z ← (simulateQ (streamWorld prims D) x).run w >>= fun p =>
          (simulateQ (streamWorld prims D) (G p.1)).run p.2}[z.1 = true]
      = Pr{let z ← ((fun p => ((p.1, st), p.2)) <$> (simulateQ (streamWorld prims D) x).run w) >>=
          fun q => (simulateQ (streamWorld prims D) (G q.1.1)).run q.2}[z.1 = true] := by
        rw [bind_map_left]
    _ = Pr{let z ← ((fun z => ((z.1.1.1, z.1.2), z.2)) <$>
          (simulateQ (streamWorld prims D) ((y.run log).run st)).run w) >>=
          fun q => (simulateQ (streamWorld prims D) (G q.1.1)).run q.2}[z.1 = true] :=
        (((hxy w).symm).bind_left _).prEvent_eq _
    _ = Pr{let z ← (simulateQ (streamWorld prims D) ((y.run log).run st)).run w >>=
          fun q => (simulateQ (streamWorld prims D) (G q.1.1.1)).run q.2}[z.1 = true] := by
        rw [bind_map_left]
    _ ≤ _ := by
        simp only [map_bind]
        refine prEvent_bind_mono_of_support _ _ _ fun q hq => ?_
        exact h q.1 (hst q hq) q.2

/-! ## The forger after the corruption calls -/

section Rest

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

/-- The start of `A` and the seed generation of the forger in the world. -/
def seedGenW (A : Adversary hs C E) (publicParam : PublicParam) (k : C.Party → Tsig.Keys C) :
    WorldM hs C (A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C))) := do
  let state ← (forgerWorldRoles prims).adversary A.liftStreams.net.start
  seedGenWorld prims D publicParam (fun i => if i ∈ D.1 then some (k i) else none)
    A.liftStreams.net state

/-- The seed generation of the forger in the world, with its log dropped, has the law of the start
of `A` and `seedGenTail`, and it keeps the state of the signing phase. -/
def SeedGenShape : Prop :=
  ∀ (A : Adversary hs C E) (publicParam : PublicParam) (k : C.Party → Tsig.Keys C)
    (st : TsigState C) (w : StreamState hs C),
    (fun z => ((z.1.1.1, z.1.2), z.2)) <$> (simulateQ (streamWorld prims D)
        (((seedGenW prims D A publicParam k).run []).run st)).run w =ᵈ
      (fun p => ((p.1, st), p.2)) <$> (simulateQ (streamWorld prims D)
        (observe A.liftStreams.net.start >>= fun o =>
          seedGenTail prims D A.liftStreams.net o.1 o.2 publicParam k)).run w

/-- The vote of the forger after the seed generation. -/
def voteW (A : Adversary hs C E) (publicParam : PublicParam) (state : A.liftStreams.net.State)
    (keys : C.Party → Option (Tsig.Keys C)) : WorldM hs C (A.liftStreams.net.State × Bool) :=
  voteRound (forgerWorldRoles prims) D A.liftStreams.net state fun i =>
    (keys i).map fun _ => (hiddenHash prims.real D).voteSeed publicParam

/-- The state of the forger after the vote of the seed generation. -/
def startW {σ : Type} (state : σ) (keys : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    RealState C σ :=
  { seedState D state keys ok with flag := false }

/-- The forger after the vote of the seed generation. -/
def tailW (A : Adversary hs C E) (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C))))
    (out : Tsig.PublicOutput) (start : RealState C A.liftStreams.net.State) :
    WorldM hs C Tsig.Forgery := do
  let s ← Prod.snd <$> (emulatedRuns (hiddenHash prims.real D) K circuits settings D
    (forgerWorldRoles prims) runLimit A.liftStreams.net (topLeak settings out.top) ⟨0, 0⟩ .top
      runLimit).run start
  match topHolder D s with
  | none => pure idleForgery
  | some _ => (simulateQ (forgeOraclesW prims K circuits settings runLimit D dealt
      A.liftStreams.net) (A.forge out)).run' s

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem bodyW_run (A : Adversary hs C E) (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C))))
    (out : Tsig.PublicOutput) :
    ((bodyW prims K circuits settings runLimit D dealt A out).run []).run (tsigStart ∅) =
      (((seedGenW prims D A out.publicKey.publicParam dealt.keys).run []).run (tsigStart D.1)) >>=
        fun z => (((voteW prims D A out.publicKey.publicParam z.1.1.1 z.1.1.2).run z.1.2).run z.2) >>=
          fun y =>
          ((tailW prims D K circuits settings runLimit A dealt out
            (startW D y.1.1.1 z.1.1.2 y.1.1.2)).run y.1.2).run y.2 := by
  unfold bodyW
  erw [StateT.run_bind, StateT.run_bind, corrupt_parties, pure_bind]
  simp only [corrupt_getD]
  unfold setupWorld seedGenW voteW tailW startW
  simp only [StateT.run_bind, bind_assoc, bind_map_left]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem forgerFrom_eq (A : Adversary hs C E) (dealer : Dealt C (OracleComp (LocalSpec hs C))) :
    forgerFrom prims D K circuits settings runLimit A dealer =
      (((seedGenW prims D A dealer.publicParam dealer.keys).run []).run (tsigStart D.1)) >>= fun z =>
        (((voteW prims D A dealer.publicParam z.1.1.1 z.1.1.2).run z.1.2).run z.2) >>= fun y =>
          ((tailW prims D K circuits settings runLimit A (Dealt.map (fun oa => free oa) dealer)
            ⟨⟨dealer.top.root, dealer.publicParam⟩, dealer.top⟩
            (startW D y.1.1.1 z.1.1.2 y.1.1.2)).run y.1.2).run y.2 >>= fun u =>
              forgeryWins (worldHash prims) (Dealt.map (fun oa => free oa) dealer) u.2 u.1.1 := by
  unfold forgerFrom
  dsimp only
  rw [bodyW_run prims D K circuits settings runLimit A]
  simp only [bind_assoc]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem seedState_keysOf {σ : Type} (state : σ) (k : C.Party → Tsig.Keys C)
    (emu : C.Party → Option (Tsig.Keys C)) (ok : Bool) :
    seedState D state (keysOf k emu) ok =
      keysProj k (seedsDiffer D (keysOf k emu) || split D (committed ok (keysOf k emu)))
        (startW D state emu ok) := by
  cases ok <;> simp [seedState, keysProj, startW, committed, keysOf]

theorem forgerRest_le (A : Adversary hs C E) (dealt : Dealt C (OracleComp (WorldSpec (RoSpec hs C))))
    (rs : RealState C A.liftStreams.net.State) (log : CallLog hs) (st : TsigState C)
    (w : StreamState hs C) :
    Pr{let z ← semFW prims D (forgerRest prims D K circuits settings runLimit A dealt) rs log st w}[
        z.1.1.1.1 = true] ≤
      evt prims D ((((tailW prims D K circuits settings runLimit A dealt
        ⟨⟨dealt.top.root, dealt.publicParam⟩, dealt.top⟩ rs).run log).run st) >>= fun u =>
          forgeryWins (worldHash prims) dealt u.2 u.1.1) w := by
  unfold semFW forgerRest tailW evt
  simp only [StateT.run_bind, simulateQ_bind, map_bind, bind_assoc,
    bind_map_left, StateT.run_get, pure_bind, StateT.run'_eq]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  cases topHolder D a.1.1.1.2 with
  | none => simp
  | some holder =>
    simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, map_bind, bind_assoc,
      StateT.run_get, pure_bind, toWorld, simulateQ_pure, StateT.run_pure, map_pure,
      StateT.run_map, simulateQ_map, bind_map_left]
    apply le_of_eq
    simp only [bind_pure_comp]

end Rest

/-! ## The rest of the two games -/

section Stage

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem hiddenHash_voteSeed (publicParam : PublicParam) :
    (hiddenHash prims.real D).voteSeed publicParam =
      simulateQ (hiddenRoute prims.real D) (prims.hash.voteSeed publicParam) := by
  rw [← map_prgHash_hiddenRoute]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
theorem voteW_eq (A : Adversary hs C E) (publicParam : PublicParam)
    (state : A.liftStreams.net.State) (keys : C.Party → Option (Tsig.Keys C)) :
    voteW prims D A publicParam state keys =
      voteRound (routedRoles prims.real D (forgerWorldRoles prims)) D A.liftStreams.net state
        fun i => (keys i).map fun _ => prims.hash.voteSeed publicParam := by
  rw [← voteRound_routed prims.real D (forgerWorldRoles prims) A]
  unfold voteW
  congr 1
  funext j
  cases keys j <;> simp [hiddenHash_voteSeed]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem secRestC_run (A : Adversary hs C E) (dealer : Dealt C (OracleComp (LocalSpec hs C)))
    (te : A.liftStreams.net.State × (C.Party → Option (Tsig.Keys C)))
    (k : C.Party → Tsig.Keys C) :
    (secRestC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A.liftStreams dealer
        te.2).run' (startState D te.1 (keysOf k te.2)) =
      voteRound worldRoles D A.liftStreams.net te.1
          (fun i => (keysOf k te.2 i).map fun k' => prims.hash.voteSeed k'.publicParam) >>= fun v =>
        (Prod.fst <$> (answerRest prims D K circuits settings runLimit (committed v.2 te.2)
          A.liftStreams dealer).run (tsigStart D.1)).run' (seedState D v.1 (keysOf k te.2) v.2) := by
  rw [secRestC_eq]
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
    bind_assoc, map_bind]
  refine bind_congr fun v => ?_
  rfl

theorem rest_le (hseed : SeedGenShape prims D (E := E)) (A : Adversary hs C E)
    (r : PublicParam × (C.Term → Seed) × (C.Party → Tsig.Keys C))
    (hpar : ∀ i, (r.2.2 i).publicParam = r.1) (top : Tsig.TopTree) (w : StreamState hs C) :
    evt prims D (observe A.liftStreams.net.start >>= fun o =>
        seedGenTail prims D A.liftStreams.net o.1 o.2 r.1 r.2.2 >>= fun te =>
          (secRestC prims K circuits settings runLimit D ⟨true, fun _ => runLimit⟩ A.liftStreams
            (dealerOf prims r top) te.2).run' (startState D te.1 (keysOf r.2.2 te.2))) w ≤
      evt prims D (forgerFrom prims D K circuits settings runLimit A (dealerOf prims r top)) w := by
  rw [forgerFrom_eq, ← bind_assoc]
  refine evt_drop_le prims D (hseed A r.1 r.2.2 (tsigStart D.1)) (fun q hq w' => ?_) w
  obtain ⟨⟨te, log⟩, st⟩ := q
  dsimp only at hq ⊢
  subst hq
  have hvote : (fun i => (keysOf r.2.2 te.2 i).map fun k' => prims.hash.voteSeed k'.publicParam) =
      fun i => (te.2 i).map fun _ => prims.hash.voteSeed r.1 := by
    funext i
    cases h : te.2 i <;> simp [keysOf, h, hpar]
  rw [secRestC_run, hvote]
  refine evt_drop_le prims D (fun w'' => ?_) (fun y hy w'' => ?_) w'
  · rw [voteW_eq]
    rw [dropRel_voteRound A te.1 _ log (tsigStart D.1) w'']
    exact EvalDistEq.refl _
  obtain ⟨⟨⟨state', ok⟩, log'⟩, st'⟩ := y
  dsimp only at hy ⊢
  subst hy
  rw [seedState_keysOf]
  have hrel := (rel_answerRest (prims := prims) (D := D) K circuits settings runLimit A
    (dealerOf prims r top) (k := r.2.2)
    (fl := seedsDiffer D (keysOf r.2.2 te.2) || split D (committed ok (keysOf r.2.2 te.2)))
    (emu := committed ok te.2) (startW D state' te.2 ok) log' (tsigStart D.1) w''
    (fun _ => rfl)).1
  refine le_trans (le_of_eq ?_) (forgerRest_le prims D K circuits settings runLimit A _
    (startW D state' te.2 ok) log' (tsigStart D.1) w'')
  have e1 : evt prims D ((Prod.fst <$> (answerRest prims D K circuits settings runLimit
      (committed ok te.2) A.liftStreams (dealerOf prims r top)).run (tsigStart D.1)).run'
        (keysProj r.2.2 (seedsDiffer D (keysOf r.2.2 te.2) || split D (committed ok (keysOf r.2.2 te.2)))
          (startW D state' te.2 ok))) w'' =
      Pr{let z ← semGL prims D (answerRest prims D K circuits settings runLimit (committed ok te.2)
        A.liftStreams (dealerOf prims r top)) (tsigStart D.1)
          (keysProj r.2.2 (seedsDiffer D (keysOf r.2.2 te.2) || split D (committed ok (keysOf r.2.2 te.2)))
            (startW D state' te.2 ok)) w''}[z.1.1.1 = true] := by
    unfold evt semGL
    simp only [StateT.run'_eq, StateT.run_map, simulateQ_map, Functor.map_map]
  rw [e1, hrel.prEvent_eq, prEvent_map]
  rfl

theorem shape_le (hseed : SeedGenShape prims D (E := E)) (A : Adversary hs C E) :
    streamAccepts prims D (givenAnswerGame prims K circuits settings runLimit D A.liftStreams) ≤
      streamAccepts prims D (forgerWorldGame prims K circuits settings runLimit D A) := by
  unfold streamAccepts
  refine ENNReal.toReal_mono (prEvent_ne_top _) ?_
  rw [forgerWorldGame_eq, free_dealerKeyGen_bind]
  unfold givenAnswerGame
  change evt prims D _ (∅, ∅) ≤ evt prims D _ (∅, ∅)
  refine evt_bind_mono_of_support prims D _ (fun r hr w => evt_bind_mono prims D _
    (fun top w => rest_le prims D K circuits settings runLimit hseed A r ?_ top w) w) (∅, ∅)
  have hr' : r ∈ support (prawnsKeyGen (C := C)) := by
    have h := support_simulateQ_subset _ _ hr
    rwa [support_liftComp] at h
  unfold prawnsKeyGen at hr'
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
  obtain ⟨_, -, _, -, pairKeys, -, rfl⟩ := hr'
  intro i
  rfl

end Stage

end ThresholdLeanXmssSecurity.DkgSecurityProof

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E)
  (circuits : Circuits) (settings : Settings) (runLimit : ℕ) (Th : HashInput → HashOutput)
  (aes : Aes)

/-- `ShapeStage` from `SeedGenShape` in the typed world. -/
theorem shapeStage_of_seedGenShape
    (hseed : ∀ D : C.Coalition, SeedGenShape (Primitives.typed Th aes) D (E := E)) :
    ShapeStage K circuits settings runLimit Th aes := fun _ D A =>
  shape_le (Primitives.typed Th aes) D K circuits settings runLimit (hseed D) A

end ThresholdLeanXmssSecurity.DkgSecurityProof
