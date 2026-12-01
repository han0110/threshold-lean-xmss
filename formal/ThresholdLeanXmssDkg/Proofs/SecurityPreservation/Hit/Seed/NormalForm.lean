module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Clash
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Rounds

/-!
# The normal form of the seed generation after the draw of the parts

`seedGenRest_eq_normal` writes `seedGenRest` as one explicit program of three rounds,
`seedGenNormal`. In its local step `revealNext` after round 2 the message of an honest sender is
the message that the sender computes from its parts, so each address of an honest free call is a
function of the operator, the term and the parts (`termAddress_hidden`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## The addresses -/

/-- The commit cell of operator `i` for operator `j`. -/
def commitAddress (parts : C.Party → Parts C) (i j : C.Party) : SetupQuery C :=
  .commit .seedGen i j (revealTo .seedGen (parts i) i j)

/-- The reveals that operator `i` reads in round 2. A corrupt sender gives the entry of the inbox.
An honest sender gives its reveal from its parts. -/
def normRevealed (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party) (inbox : Mail C E) :
    Mail C E :=
  fun k => if k ∈ D.1 then inbox k else revealOutbox .seedGen k (parts k) i

/-- The open cell that operator `i` asks for the commitment of operator `k`. -/
def openAddress (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party) (inbox : Mail C E)
    (k : C.Party) : SetupQuery C :=
  .commit .seedGen k i (Msg.hashesOf (normRevealed D parts i inbox k))

/-- The parts that operator `i` uses for operator `k` after round 2. A corrupt `k` gives the reveal
in the inbox. An honest `k` gives its own parts. -/
def normView (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party) (inbox : Mail C E) :
    C.Party → Parts C :=
  fun k => if k ∈ D.1 then readReveal .seedGen (Msg.hashesOf (inbox k)) i k else parts k

/-- The derive cell of the term `T` at operator `i`. -/
def termAddress (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party) (inbox : Mail C E)
    (T : C.Term) : SetupQuery C :=
  .derive .seedGen .term ((seedGenHolderList T).map fun k => (normView D parts i inbox k).term T)

/-- The shared key cell of operator `i` for operator `j`, from the seeds `seeds` of `i`. -/
def sharedAddress (i j : C.Party) (seeds : C.Term → Seed) : SetupQuery C :=
  .sharedKeys .seedGen ((sharedTerms i j).map seeds)

/-! ## The program -/

/-- The commit calls of the honest operators on the free copy. A corrupt operator has no
commitment. -/
def commitDraws (D : C.Coalition) (parts : C.Party → Parts C) :
    OracleComp (WorldSpec (RoSpec hs C)) (C.Party → List Seed) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    free (C.parties.mapM fun j => liftComp (roSetup prims (commitAddress parts i j)) (LocalSpec hs
        C))

/-- The mail that the adversary reads in round 1. -/
def commitMail (D : C.Coalition) (commitments : C.Party → List Seed) :
    C.Party → C.Party → Option (Msg E) :=
  fun c i => if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none

/-- The inbox of operator `j` after round 1, with the mail `sent` of the corrupt operators. -/
def commitInbox (D : C.Coalition) (commitments : C.Party → List Seed)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  fun k => if k ∈ D.1 then sent k j else commitOutbox k (commitments k) j

/-- The programming block of `seedGenRest` after round 1, with the log `log` and the mail
`sent`. -/
def programBlock (D : C.Coalition) (log : CallLog hs) (sent : C.Party → C.Party → Option (Msg E))
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    OracleComp (WorldSpec (RoSpec hs C)) Unit := do
  let view := fun (i j : C.Party) =>
    if j ∈ D.1 then readReveal .seedGen (extractReveal prims .seedGen log sent j i) i j
    else parts j
  let high ← free (liftComp ($ᵗ Seed) _)
  let _ ← programSeed prims (.derive .seedGen .parameter (C.parties.map fun j =>
    (view (seedGenFirstHonest D Finset.univ) j).parameter)) (seedGenFullParameter high publicParam)
  let _ ← C.terms.mapM fun T => match (C.parties.find? fun j => j ∈ D.1 ∧ j ∈ C.holders T) with
    | some j =>
      programSeed prims (.derive .seedGen .term ((C.parties.filter (· ∈ C.holders T)).map fun k =>
        (view (seedGenFirstHonest D (C.holders T)) k).term T)) ((dealt j).seed T)
    | none => pure true
  let _ ← C.parties.mapM fun j => C.parties.mapM fun i =>
    if h : j ∈ D.1 ∧ i ∉ D.1 then
      let p := C.pairOf i j (fun e => h.2 (e ▸ h.1))
      programSeed prims (.derive .seedGen .pair
        [(view i p.1.1).pair p.1.2, (view i p.1.2).pair p.1.1]) ((dealt j).pairKey i)
    else pure true
  pure ()

/-- The abort pattern of round 2. An operator with an abort frame in its inbox of round 1
aborts. -/
def revealReady (committed : C.Party → Mail C E) : C.Party → Option Unit :=
  fun i => if anyAbort (committed i) then none else some ()

/-- The local step of operator `i` after round 2 in the library form. It reads the inbox
`inbox`. -/
def revealBody (parts : C.Party → Parts C) (committed : C.Party → Mail C E) (i : C.Party)
    (inbox : Mail C E) : OracleComp (LocalSpec hs C) (Option (SeedGenEchoData C)) :=
  openQueries prims.hash .seedGen i inbox >>= fun opens =>
    if openCheck .seedGen i (parts i) (committed i) inbox opens then
      deriveKeys prims.hash .seedGen i (setupView .seedGen i (parts i) inbox) >>= fun keys =>
        sharedQueries prims.hash .seedGen i keys >>= fun shared => pure (some (keys, shared))
    else pure none

/-- The local step of operator `i` after round 2 in the normal form. It asks the open cells, tests
them, asks the derive cells on the view `normView` and asks the shared key cells. -/
def revealNext (D : C.Coalition) (parts : C.Party → Parts C) (committed : C.Party → Mail C E)
    (i : C.Party) (inbox : Mail C E) : OracleComp (LocalSpec hs C) (Option (SeedGenEchoData C)) :=
  C.parties.mapM (fun k => liftComp (roSetup prims (openAddress D parts i inbox k))
      (LocalSpec hs C)) >>= fun opens =>
    if openCheck .seedGen i (parts i) (committed i) (normRevealed D parts i inbox) opens then
      deriveKeys prims.hash .seedGen i (normView D parts i inbox) >>= fun keys =>
        C.parties.mapM (fun j => liftComp (roSetup prims (sharedAddress i j keys.2.1))
          (LocalSpec hs C)) >>= fun shared =>
          pure (some (keys, shared))
    else pure none

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The local step of operator `i` after round 3, the echo test. -/
def echoNext (i : C.Party) (x : SeedGenEchoData C) (inbox : Mail C E) :
    OracleComp (LocalSpec hs C) (Option (Tsig.Keys C)) :=
  pure (if echoCheck .seedGen i x.1 x.2 inbox then
    some (_root_.ThresholdLeanXmssSecurity.keysOf x.1) else none)

/-- The seed generation after the draw of the parts as three explicit rounds, with the local step
`next` after round 2. -/
def seedGenNormalWith (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C)
    (next : (C.Party → Mail C E) → C.Party → Mail C E →
      OracleComp (LocalSpec hs C) (Option (SeedGenEchoData C))) :
    OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option (Tsig.Keys C))) :=
  commitDraws prims D parts >>= fun commitments =>
  observe (net.round state (commitMail D commitments)) >>= fun r =>
  programBlock prims D (early ++ r.2) r.1.2 publicParam dealt parts >>= fun _ =>
  levelRound D net (setupRounds - 1) r.1.1 (revealReady (commitInbox D commitments r.1.2))
    (fun i _ => revealOutbox .seedGen i (parts i))
    (fun i _ inbox => next (commitInbox D commitments r.1.2) i inbox) fun f2 s2 d2 =>
  levelRound D net f2 s2 d2 (fun i x => echoOutbox .seedGen i x.1 x.2) echoNext fun _ s3 d3 =>
  pure (s3, fun j => if j ∈ D.1 then none else d3 j)

/-- The normal form of the seed generation after the draw of the parts. -/
def seedGenNormal (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) :
    OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option (Tsig.Keys C))) :=
  seedGenNormalWith prims D net state early publicParam dealt parts (revealNext prims D parts)

/-! ## The raw closed form -/

section Raw

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The commit calls of a seed generation are one call of `H` at each commit cell. -/
theorem commitQueries_eq (parts : C.Party → Parts C) (i : C.Party) :
    commitQueries prims.hash .seedGen i (parts i) =
      C.parties.mapM fun j => liftComp (roSetup prims (commitAddress parts i j)) (LocalSpec hs C) :=
          by
  unfold commitQueries
  congr 1
  funext j
  exact liftStreams_setupCall prims _ rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem startSteps_seedGen (D : C.Coalition) (parts : C.Party → Parts C) :
    startSteps worldRoles D (fun i =>
        (seedGenWith prims.hash i (parts i) : PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C))) =
      commitDraws prims D parts >>= fun commitments =>
        pure (setupInitialSteps prims .seedGen D parts commitments) := by
  have hstart : ∀ i, (if i ∈ D.1 then pure (Step.done none) else
      worldRoles.honest (advance (seedGenWith prims.hash i (parts i) :
        PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)).run) :
        OracleComp (WorldSpec (RoSpec hs C)) _) =
      (if i ∈ D.1 then pure [] else
        free (C.parties.mapM fun j => liftComp (roSetup prims (commitAddress parts i j))
          (LocalSpec hs C))) >>= fun c =>
        pure (if i ∈ D.1 then Step.done none else setupStart prims .seedGen i (parts i) c) := by
    intro i
    by_cases hi : i ∈ D.1
    · simp [hi]
    · have h : (seedGenWith prims.hash i (parts i) :
          PartyM (RoSpec hs C) C E RealSpec (Tsig.Keys C)) = setupWith prims .seedGen i (parts i) :=
        rfl
      simp only [hi, ite_false, h, advance_setupWith, worldRoles, free_bind, free_pure,
        commitQueries_eq]
  unfold startSteps
  simp only [hstart, sequenceFin_bind_pure]
  rfl

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
theorem setupCommitInbox_eq (D : C.Coalition) (parts : C.Party → Parts C)
    (commitments : C.Party → List Seed) (sent : C.Party → C.Party → Option (Msg E)) :
    setupCommitInbox prims .seedGen D parts commitments sent = commitInbox D commitments sent := by
  funext j k
  unfold setupCommitInbox roundInbox commitInbox
  by_cases hk : k ∈ D.1
  · simp [hk]
  · simp [hk, setupInitialSteps, setupStart]

/-- The resume of operator `j` after round 2. -/
def revealResume (parts : C.Party → Parts C) (committed : C.Party → Mail C E) (j : C.Party) :
    Unit → Mail C E → OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option (Tsig.Keys C)) :=
  fun _ => exchangeResume fun revealed =>
    setupRest prims.hash .seedGen j (parts j) (committed j) revealed >>= fun keys =>
      pure (_root_.ThresholdLeanXmssSecurity.keysOf keys)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The resume of operator `j` after round 3. -/
def echoResume (j : C.Party) : SeedGenEchoData C → Mail C E →
    OracleComp (PartySpec (RoSpec hs C) C E RealSpec) (Option (Tsig.Keys C)) :=
  fun x => exchangeResume fun received =>
    require (echoCheck .seedGen j x.1 x.2 received) >>= fun _ =>
      pure (_root_.ThresholdLeanXmssSecurity.keysOf x.1)

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
theorem setupRevealSteps_eq (D : C.Coalition) (parts : C.Party → Parts C)
    (committed : C.Party → Mail C E) :
    setupRevealSteps prims .seedGen D parts committed = fun j => if j ∈ D.1 then .done none else
      stageStep (fun _ => revealOutbox .seedGen j (parts j)) (revealResume prims parts committed j)
        (revealReady committed j) := by
  funext j
  unfold setupRevealSteps revealReady anyAbort
  by_cases hj : j ∈ D.1
  · simp [hj]
  · by_cases ha : (C.parties.any fun k => Msg.isAbort (committed j k)) = true
    · simp [hj, ha, stageStep]
    · simp [hj, ha, stageStep, revealResume]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem setupEchoDataStep_eq (j : C.Party) (y : Option (SeedGenEchoData C)) :
    (setupEchoDataStep .seedGen j y : Step (RoSpec hs C) C E RealSpec (Tsig.Keys C)) =
      stageStep (fun x => echoOutbox .seedGen j x.1 x.2) (echoResume j) y := by
  rcases y with _ | ⟨keys, shared⟩ <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem advance_revealResume (parts : C.Party → Parts C) (committed : C.Party → Mail C E)
    (j : C.Party) (x : Unit) (inbox : Mail C E) :
    advance (revealResume prims parts committed j x inbox) =
      if anyAbort inbox then pure (.done none) else
        revealBody prims parts committed j inbox >>= fun y =>
          pure (setupEchoDataStep .seedGen j y) := by
  unfold revealResume
  rw [advance_exchangeResume]
  split_ifs
  · rfl
  rw [advance_setupRest]
  unfold revealBody
  rw [bind_assoc]
  refine bind_congr fun opens => ?_
  split_ifs
  · simp only [bind_assoc, pure_bind]
    rfl
  · rw [pure_bind]
    rfl

theorem advance_echoResume (j : C.Party) (x : SeedGenEchoData C) (inbox : Mail C E) :
    advance (echoResume (hs := hs) (E := E) j x inbox) =
      if anyAbort inbox then pure (.done none) else
        echoNext j x inbox >>= fun y => pure (Step.done y) := by
  unfold echoResume echoNext
  rw [advance_setupEchoResume, pure_bind]
  unfold anyAbort
  split_ifs <;> rfl

/-- Rounds 2 and 3 for each fuel and each pattern of aborts, with the local step `revealBody`. -/
theorem executeRounds_reveal (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (fuel : ℕ)
    (state : net.State) (parts : C.Party → Parts C) (committed : C.Party → Mail C E) :
    executeRounds worldRoles D net fuel state (setupRevealSteps prims .seedGen D parts committed) =
      levelRound D net fuel state (revealReady committed)
        (fun i _ => revealOutbox .seedGen i (parts i))
        (fun i _ inbox => revealBody prims parts committed i inbox) fun f2 s2 d2 =>
      levelRound D net f2 s2 d2 (fun i x => echoOutbox .seedGen i x.1 x.2) echoNext fun _ s3 d3 =>
      pure (s3, fun j => if j ∈ D.1 then none else d3 j) := by
  rw [setupRevealSteps_eq]
  refine (executeRounds_level D net fuel state (revealReady committed) _
    (revealResume prims parts committed) _ (fun j => setupEchoDataStep .seedGen j) (fun _ => rfl)
    (fun j x inbox => advance_revealResume prims parts committed j x inbox)).trans ?_
  refine levelRound_congr D net _ _ _ _ _ _ _ fun f2 s2 d2 => ?_
  simp only [setupEchoDataStep_eq]
  refine (executeRounds_level D net f2 s2 d2 _ echoResume echoNext
    (fun _ y => (Step.done y : Step (RoSpec hs C) C E RealSpec (Tsig.Keys C)))
    (fun _ => rfl) (fun j x inbox => advance_echoResume j x inbox)).trans ?_
  refine levelRound_congr D net _ _ _ _ _ _ _ fun f3 s3 d3 => ?_
  have hdone : ∀ (f : ℕ) (steps : C.Party → Step (RoSpec hs C) C E RealSpec (Tsig.Keys C)),
      (∀ j, j ∉ D.1 → (steps j).isDone) →
        executeRounds worldRoles D net f s3 steps = pure (s3, fun j => (steps j).output) := by
    intro f steps h
    cases f with
    | zero => rfl
    | succ f => rw [executeRounds, ite_eq_left h]
  rw [hdone _ _ fun j _ => by by_cases hj : j ∈ D.1 <;> simp [hj, Step.isDone]]
  congr 2
  funext j
  by_cases hj : j ∈ D.1 <;> simp [hj, Step.output]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem eraseLog_run {α β : Type}
    (p : WriterT (CallLog hs) (OracleComp (WorldSpec (RoSpec hs C))) (α × β)) :
    (p.run >>= fun x => match x with
      | ((a, b), _) => (pure (a, b) : OracleComp (WorldSpec (RoSpec hs C)) (α × β))) =
      seedGenEraseLog p := by
  unfold seedGenEraseLog
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨a, b⟩, w⟩
  rfl

/-- The closed form of `seedGenRest` with the local step `revealBody` of the library after
round 2. -/
theorem seedGenRest_eq_raw [Field E] [Algebra Bit E] (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (state : net.State) (early : CallLog hs)
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    seedGenRest prims D net state early publicParam dealt parts =
      seedGenNormalWith prims D net state early publicParam dealt parts (revealBody prims parts) :=
          by
  unfold seedGenRest seedGenNormalWith
  rw [startSteps_seedGen]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun commitments => ?_
  rw [stepRound_setupInitialSteps_observed]
  simp only [observedRoles, WriterT.run_bind, WriterT.run_pure, map_pure, pure_bind, bind_assoc,
    show (∅ : CallLog hs) = [] from rfl, List.append_nil, WriterT.run_mk]
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨st, sent⟩, calls⟩
  simp only [programBlock, bind_assoc, pure_bind]
  refine bind_congr fun high => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  rw [eraseLog_run]
  refine (seedGenEraseLog_executeRounds D net (setupRounds - 1) st _).trans ?_
  rw [setupCommitInbox_eq, executeRounds_reveal]

end Raw

/-! ## The normal form -/

section Normal

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `deriveKeys` reads only the parts of `P`, the term parts of the held terms at their holders,
and the pair parts of the pairs of `i`. -/
theorem deriveKeys_congr (phase : Phase) (i : C.Party) (v w : C.Party → Parts C)
    (hpar : ∀ k, (v k).parameter = (w k).parameter)
    (hterm : ∀ T k, i ∈ C.holders T → k ∈ C.holders T → (v k).term T = (w k).term T)
    (hpair : ∀ a b, a = i ∨ b = i → (v a).pair b = (w a).pair b) :
    deriveKeys prims.hash phase i v = deriveKeys prims.hash phase i w := by
  have hP : (C.parties.map fun j => (v j).parameter) = C.parties.map fun j => (w j).parameter :=
    List.map_congr_left fun k _ => hpar k
  have h1 : C.terms.mapM (fun T => if i ∈ C.holders T then
      prims.hash.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j =>
        (v j).term T) else pure zeroSeed) =
      C.terms.mapM (fun T => if i ∈ C.holders T then
      prims.hash.derive phase .term ((C.parties.filter (· ∈ C.holders T)).map fun j =>
        (w j).term T) else pure zeroSeed) := by
    congr 1
    funext T
    split_ifs with hiT
    · rw [List.map_congr_left fun k hk => hterm T k hiT (by simpa using (List.mem_filter.1 hk).2)]
    · rfl
  have h2 : C.parties.mapM (fun j => if h : j = i then pure zeroSeed else
      prims.hash.derive phase .pair [(v (C.pairOf i j (Ne.symm h)).1.1).pair
        (C.pairOf i j (Ne.symm h)).1.2,
        (v (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) =
      C.parties.mapM (fun j => if h : j = i then pure zeroSeed else
      prims.hash.derive phase .pair [(w (C.pairOf i j (Ne.symm h)).1.1).pair
        (C.pairOf i j (Ne.symm h)).1.2,
        (w (C.pairOf i j (Ne.symm h)).1.2).pair (C.pairOf i j (Ne.symm h)).1.1]) := by
    congr 1
    funext j
    split_ifs with h
    · rfl
    · have hor := pairOf_left_or_right i j (Ne.symm h)
      rw [hpair _ _ hor, hpair _ _ hor.symm]
  simp only [deriveKeys]
  rw [hP, h1, h2]

/-- The inbox of operator `j` after round 2, when no honest operator aborted. -/
abbrev revealInbox (D : C.Coalition) (parts : C.Party → Parts C) (committed : C.Party → Mail C E)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  levelInbox D (revealReady committed) (fun i _ => revealOutbox .seedGen i (parts i)) sent j

theorem normRevealed_eq (D : C.Coalition) (parts : C.Party → Parts C)
    (committed : C.Party → Mail C E) (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party)
    (hsome : ∀ k, k ∉ D.1 → revealReady committed k ≠ none) :
    normRevealed D parts j (revealInbox D parts committed sent j) =
      revealInbox D parts committed sent j := by
  funext k
  unfold normRevealed revealInbox levelInbox
  by_cases hk : k ∈ D.1
  · simp [hk]
  · have h := hsome k hk
    rcases hr : revealReady committed k with _ | u
    · exact absurd hr h
    · simp [hk]

theorem setupView_revealInbox (D : C.Coalition) (parts : C.Party → Parts C)
    (committed : C.Party → Mail C E) (sent : C.Party → C.Party → Option (Msg E)) (j k : C.Party)
    (hsome : ∀ k, k ∉ D.1 → revealReady committed k ≠ none) (hk : k ∉ D.1) :
    setupView .seedGen j (parts j) (revealInbox D parts committed sent j) k =
      honestView (E := E) .seedGen parts j k := by
  unfold honestView setupView honestReveals
  by_cases hkj : k = j
  · simp [hkj]
  · have h := congrFun (normRevealed_eq D parts committed sent j hsome) k
    simp only [normRevealed, hk, ite_false] at h
    simp only [hkj, ite_false, ← h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- On the inbox of round 2 with no honest abort, the library step `revealBody` is the normal step
`revealNext`. -/
theorem revealBody_eq_next (D : C.Coalition) (parts : C.Party → Parts C)
    (committed : C.Party → Mail C E) (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party)
    (hj : j ∉ D.1) (hsome : ∀ k, k ∉ D.1 → revealReady committed k ≠ none) :
    revealBody prims parts committed j (revealInbox D parts committed sent j) =
      revealNext prims D parts committed j (revealInbox D parts committed sent j) := by
  have hL := normRevealed_eq D parts committed sent j hsome
  have hopen : openQueries prims.hash .seedGen j (revealInbox D parts committed sent j) =
      C.parties.mapM fun k => liftComp (roSetup prims
        (openAddress D parts j (revealInbox D parts committed sent j) k)) (LocalSpec hs C) := by
    unfold openQueries openAddress
    rw [hL]
    congr 1
    funext k
    exact liftStreams_setupCall prims _ rfl
  have hshared : ∀ keys : Seed × (C.Term → Seed) × (C.Party → Seed),
      sharedQueries prims.hash .seedGen j keys =
        C.parties.mapM fun i => liftComp (roSetup prims (sharedAddress j i keys.2.1))
          (LocalSpec hs C) := fun keys => by
    unfold sharedQueries sharedAddress
    congr 1
    funext i
    exact liftStreams_setupCall prims _ rfl
  have hview : deriveKeys prims.hash .seedGen j
      (setupView .seedGen j (parts j) (revealInbox D parts committed sent j)) =
      deriveKeys prims.hash .seedGen j (normView D parts j (revealInbox D parts committed sent
          j)) := by
    have hD : ∀ k, k ∈ D.1 → setupView .seedGen j (parts j) (revealInbox D parts committed sent j) k
        =
        normView D parts j (revealInbox D parts committed sent j) k := fun k hk => by
      have hkj : k ≠ j := fun e => hj (e ▸ hk)
      simp [setupView, normView, hk, hkj]
    refine deriveKeys_congr prims .seedGen j _ _ (fun k => ?_) (fun T k hjT hkT => ?_)
      (fun a b hab => ?_)
    · by_cases hk : k ∈ D.1
      · rw [hD k hk]
      · rw [setupView_revealInbox D parts committed sent j k hsome hk, honestView_parameter]
        simp [normView, hk]
    · by_cases hk : k ∈ D.1
      · rw [hD k hk]
      · rw [setupView_revealInbox D parts committed sent j k hsome hk,
          honestView_term .seedGen parts hkT hjT]
        simp [normView, hk]
    · by_cases ha : a ∈ D.1
      · rw [hD a ha]
      · rw [setupView_revealInbox D parts committed sent j a hsome ha,
          honestView_pair .seedGen parts hab]
        simp [normView, ha]
  unfold revealBody revealNext
  rw [hopen, hL, hview]
  simp only [hshared]

omit [∀ t, SampleableType (hs.Range t)] [DecidableEq ι] in
/-- The local step after round 2 can be taken in its normal form. -/
theorem seedGenNormalWith_body_eq_next (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E)
    (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    seedGenNormalWith prims D net state early publicParam dealt parts (revealBody prims parts) =
      seedGenNormal prims D net state early publicParam dealt parts := by
  unfold seedGenNormal seedGenNormalWith
  refine bind_congr fun commitments => bind_congr fun r => bind_congr fun _ => ?_
  refine levelRound_congr_next D net _ _ _ _ _ _ _ fun sent j x hj hd hsome _ => ?_
  exact revealBody_eq_next prims D parts _ sent j hj hsome

/-- The normal form of `seedGenRest`, for each coalition, each adversary and each pattern of
aborts. -/
theorem seedGenRest_eq_normal [Field E] [Algebra Bit E] (D : C.Coalition)
    (net : NetAdversary (RoSpec hs C) C E) (state : net.State) (early : CallLog hs)
    (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) :
    seedGenRest prims D net state early publicParam dealt parts =
      seedGenNormal prims D net state early publicParam dealt parts :=
  (seedGenRest_eq_raw prims D net state early publicParam dealt parts).trans
    (seedGenNormalWith_body_eq_next prims D net state early publicParam dealt parts)

end Normal

/-! ## The addresses in the normal form -/

section Addresses

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The derive calls of operator `i` in the normal form. The call of a held term `T` asks
`termAddress D parts i inbox T`. -/
theorem deriveKeys_normView (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party)
    (inbox : Mail C E) :
    deriveKeys prims.hash .seedGen i (normView D parts i inbox) =
      liftComp (roSetup prims (.derive .seedGen .parameter
        (C.parties.map fun k => (normView D parts i inbox k).parameter))) (LocalSpec hs C) >>=
        fun parameter =>
      C.terms.mapM (fun T => if i ∈ C.holders T then
        liftComp (roSetup prims (termAddress D parts i inbox T)) (LocalSpec hs C)
        else pure zeroSeed) >>= fun term =>
      C.parties.mapM (fun j => if h : j = i then pure zeroSeed else
        liftComp (roSetup prims (.derive .seedGen .pair
          [(normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.1).pair
              (C.pairOf i j (Ne.symm h)).1.2,
            (normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.2).pair
              (C.pairOf i j (Ne.symm h)).1.1])) (LocalSpec hs C)) >>= fun pair =>
      pure (parameter, fun T => term.getD (C.terms.idxOf T) zeroSeed,
        fun j => pair.getD j.val zeroSeed) := by
  have hd : ∀ (kind : KeyKind) (l : List Seed), prims.hash.derive .seedGen kind l =
      liftComp (roSetup prims (.derive .seedGen kind l)) (LocalSpec hs C) := fun kind l =>
    liftStreams_setupCall prims (.derive _ _ _) rfl
  simp only [deriveKeys, ↓reduceIte, hd]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The derive address of a term with no corrupt holder is `hiddenInput parts T` at each
operator. -/
theorem termAddress_hidden (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party)
    (inbox : Mail C E) (T : C.Term) (hT : ¬ KnownTo D.1 T) :
    termAddress D parts i inbox T = hiddenInput parts T := by
  unfold termAddress hiddenInput
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hkT : k ∈ C.holders T := by simpa [seedGenHolderList] using (List.mem_filter.1 hk).2
  have hkD : k ∉ D.1 := fun h => hT ⟨k, h, hkT⟩
  simp [normView, hkD]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The derive address of `T` reads the parts only at the term parts of `T` of its honest
holders. -/
theorem termAddress_congr (D : C.Coalition) (parts parts' : C.Party → Parts C) (i : C.Party)
    (inbox : Mail C E) (T : C.Term)
    (h : ∀ k, k ∉ D.1 → k ∈ C.holders T → (parts k).term T = (parts' k).term T) :
    termAddress D parts i inbox T = termAddress D parts' i inbox T := by
  unfold termAddress
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hkT : k ∈ C.holders T := by simpa [seedGenHolderList] using (List.mem_filter.1 hk).2
  by_cases hkD : k ∈ D.1
  · simp [normView, hkD]
  · simp [normView, hkD, h k hkD hkT]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The open address of an honest operator `i` for an honest sender `k ≠ i` is the commit address
of `k` for `i`. -/
theorem openAddress_honest (D : C.Coalition) (parts : C.Party → Parts C) (i k : C.Party)
    (inbox : Mail C E) (hk : k ∉ D.1) (hki : k ≠ i) :
    openAddress D parts i inbox k = commitAddress parts k i := by
  simp [openAddress, normRevealed, commitAddress, hk, revealOutbox, Ne.symm hki, Msg.hashesOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The open address of an honest operator `i` for itself has the empty reveal. -/
theorem openAddress_self (D : C.Coalition) (parts : C.Party → Parts C) (i : C.Party)
    (inbox : Mail C E) (hi : i ∉ D.1) : openAddress D parts i inbox i = .commit .seedGen i i [] :=
        by
  simp [openAddress, normRevealed, hi, revealOutbox, Msg.hashesOf]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The open address of a corrupt sender `k` reads only the inbox. -/
theorem openAddress_corrupt (D : C.Coalition) (parts : C.Party → Parts C) (i k : C.Party)
    (inbox : Mail C E) (hk : k ∈ D.1) :
    openAddress D parts i inbox k = .commit .seedGen k i (Msg.hashesOf (inbox k)) := by
  simp [openAddress, normRevealed, hk]

end Addresses

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
