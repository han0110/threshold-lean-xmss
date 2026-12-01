module

public import ThresholdLeanXmssDkg.Proofs.World.InlineGame

/-!
# Proofs: lanes calls that change only off the arrays of the scheme

Each lanes call of the scheme hashes an array whose fourth lane has a low byte other than `95`.
So the games do not change when the lanes calls change only on the other arrays.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes2 Lanes4)
open OracleComp OracleSpec

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-- `L` is `H` on each array whose fourth lane has a low byte other than `95`.
Each lanes call of the scheme has such an array. -/
def LanesAgree {m : Type → Type} (H L : Array UInt64 → m Lanes4) : Prop :=
  ∀ (a b c d : UInt64) (rest : List UInt64), d.toUInt8 ≠ 95 →
    L ⟨a :: b :: c :: d :: rest⟩ = H ⟨a :: b :: c :: d :: rest⟩

/-- The hash calls with the lanes calls `L`. -/
def Hash.withLanes {m : Type → Type} (hash : Hash C m) (L : Array UInt64 → m Lanes4) : Hash C m :=
  { hash with toHash := { hash.toHash with lanes := L } }

/-! ## The functions of EthLib -/

section EthLib

variable {m : Type → Type} [Monad m] {H L : Array UInt64 → m Lanes4} (hL : LanesAgree H L)
include hL

omit [Monad m] in
theorem LanesAgree.thInput_eq (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) :
    L (thInput publicParam address payload) = H (thInput publicParam address payload) := by
  rw [show thInput publicParam address payload =
    ⟨publicParam.lo :: publicParam.hi :: address.encode.lo :: address.encode.hi ::
      payload.toList⟩ by simp [thInput]]
  exact hL _ _ _ _ _ (by simp [Address.encode])

theorem LanesAgree.th_eq : th L = th H := by
  funext publicParam address payload
  simp only [th, hL.thInput_eq]

theorem LanesAgree.chainStep_eq : chainStep L = chainStep H := by
  funext publicParam layer e i mu value
  simp only [chainStep, hL.th_eq]

theorem LanesAgree.chain_eq : chain L = chain H := by
  funext publicParam layer e i start steps h value
  simp only [chain, hL.chainStep_eq]

theorem LanesAgree.otsLeafHash_eq : otsLeafHash L = otsLeafHash H := by
  funext publicParam layer e ends
  simp only [otsLeafHash, hL.th_eq]

theorem LanesAgree.messageDigest_eq : messageDigest L = messageDigest H := by
  funext publicParam layer e msg rho
  simp only [messageDigest, hL.th_eq]

theorem LanesAgree.nodeHash_eq : nodeHash L = nodeHash H := by
  funext publicParam layer p left right
  simp only [nodeHash, hL.th_eq]

theorem LanesAgree.hashTrials_eq (publicParam : PublicParam) (address : Address)
    (msg : Array UInt64) :
    hashTrials L (thInput publicParam address msg) =
      hashTrials H (thInput publicParam address msg) := by
  simp only [hashTrials]
  congr 1
  funext rho
  rw [show thInput publicParam address msg ++ rho.toArray =
    thInput publicParam address (msg ++ rho.toArray) by simp [thInput, Array.append_assoc],
    hL.thInput_eq]

theorem LanesAgree.findCodeword_eq (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    Internal.findCodeword L publicParam layer e msg base c fuel =
      Internal.findCodeword H publicParam layer e msg base c fuel := by
  simp only [Internal.findCodeword, hL.hashTrials_eq]

theorem LanesAgree.otsSign_eq (publicParam : PublicParam) (prf : SeedPrf m) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    otsSign L publicParam prf layer e msg = otsSign H publicParam prf layer e msg := by
  simp only [otsSign, Internal.otsSignTrials, hL.findCodeword_eq, hL.chain_eq]

theorem LanesAgree.otsLeaf_eq : otsLeaf L = otsLeaf H := by
  funext publicParam layer e msg rho y
  simp only [otsLeaf, hL.messageDigest_eq, hL.chain_eq, hL.otsLeafHash_eq]

theorem LanesAgree.fold_eq : fold L = fold H := by
  funext publicParam layer e leaf pi
  simp only [fold, hL.nodeHash_eq]

theorem LanesAgree.layerRoot_eq : layerRoot L = layerRoot H := by
  funext publicParam layer e msg sig
  simp only [layerRoot, hL.otsLeaf_eq, hL.fold_eq]

theorem LanesAgree.verifyWith_eq : verifyWith L = verifyWith H := by
  funext pk msg sig
  simp only [verifyWith, hL.layerRoot_eq]

end EthLib

/-! ## The signing side -/

section Tsig

variable {m : Type → Type} [Monad m] {T : Tsig.Hash C m} {L : Array UInt64 → m Lanes4}
  (hL : LanesAgree T.lanes L)

theorem F_withLanes (seeds : C.Term → Seed) (x : Tsig.Point) :
    Tsig.F { T with lanes := L } seeds x = Tsig.F T seeds x := rfl

theorem eval_withLanes (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (x : Tsig.Point)
    (message : Message) :
    Tsig.eval { T with lanes := L } keys i J x message = Tsig.eval T keys i J x message := rfl

include hL

theorem thresholdPrf_withLanes (seeds : C.Term → Seed) :
    Tsig.thresholdPrf { T with lanes := L } seeds = Tsig.thresholdPrf T seeds := by
  funext publicParam address suffix
  cases address <;> first | rfl | simp only [Tsig.thresholdPrf, F_withLanes, hL.thInput_eq]

theorem chainEnds_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed) (layer : Layer)
    (e : UInt32) :
    Tsig.chainEnds { T with lanes := L } publicParam seeds layer e =
      Tsig.chainEnds T publicParam seeds layer e := by
  simp only [Tsig.chainEnds, thresholdPrf_withLanes hL, hL.chain_eq]

theorem treeRoot_withLanes (publicParam : PublicParam) (layer : Layer)
    (ends : ℕ → Vector Digest V) (j : ℕ) :
    Tsig.treeRoot { T with lanes := L } publicParam layer ends j =
      Tsig.treeRoot T publicParam layer ends j := by
  simp only [Tsig.treeRoot, hL.nodeHash_eq, hL.otsLeafHash_eq]

theorem treePath_withLanes (publicParam : PublicParam) (layer : Layer)
    (ends : ℕ → Vector Digest V) (e : ℕ) :
    Tsig.treePath { T with lanes := L } publicParam layer ends e =
      Tsig.treePath T publicParam layer ends e := by
  simp only [Tsig.treePath, hL.nodeHash_eq, hL.otsLeafHash_eq]

theorem topTree_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed) :
    Tsig.topTree { T with lanes := L } publicParam seeds = Tsig.topTree T publicParam seeds := by
  simp only [Tsig.topTree, chainEnds_withLanes hL, treeRoot_withLanes hL]

theorem chainRow_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed) (e : UInt32)
    (i : Fin V) :
    Tsig.chainRow { T with lanes := L } publicParam seeds e i =
      Tsig.chainRow T publicParam seeds e i := by
  simp only [Tsig.chainRow, F_withLanes, hL.chainStep_eq]

theorem commitment_withLanes (publicParam : PublicParam) (e : UInt32) (ρ : Digest) :
    Tsig.commitment { T with lanes := L } publicParam e ρ = Tsig.commitment T publicParam e ρ := by
  simp only [Tsig.commitment]
  rw [hL _ _ _ _ _ (by simp [Tsig.tweak])]

theorem bottomTree_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed)
    (top : Tsig.TopTree) (b : Fin (2 ^ LAYER_HEIGHT)) :
    Tsig.bottomTree { T with lanes := L } publicParam seeds top b =
      Tsig.bottomTree T publicParam seeds top b := by
  simp only [Tsig.bottomTree, chainRow_withLanes hL, commitment_withLanes hL, F_withLanes,
    treeRoot_withLanes hL, thresholdPrf_withLanes hL, hL.otsSign_eq, treePath_withLanes hL,
    hL.layerRoot_eq]

theorem dealerKeyGen_withLanes [MonadLiftT ProbComp m] :
    (Tsig.dealerKeyGen { T with lanes := L } : m (Tsig.Dealer C)) = Tsig.dealerKeyGen T := by
  simp only [Tsig.dealerKeyGen, topTree_withLanes hL]

theorem signCodeword_withLanes (publicParam : PublicParam) (c : Digest) (e : UInt32)
    (message : Message) (ρ : Digest) :
    Tsig.signCodeword { T with lanes := L } publicParam c e message ρ =
      Tsig.signCodeword T publicParam c e message ρ := by
  simp only [Tsig.signCodeword, commitment_withLanes hL, hL.thInput_eq, hL.findCodeword_eq]

theorem signRound2_withLanes (keys : Tsig.Keys C) (i : C.Party) (J : C.Quorum) (c : Digest)
    (e : UInt32) (message : Message) (parts : C.Party → Digest) :
    Tsig.signRound2 { T with lanes := L } keys i J c e message parts =
      Tsig.signRound2 T keys i J c e message parts := by
  simp only [Tsig.signRound2, signCodeword_withLanes hL, eval_withLanes]

end Tsig

/-! ## The DKG side -/

section Dkg

variable {m : Type → Type} [Monad m] {T : Tsig.Hash C m} {L : Array UInt64 → m Lanes4}
  (hL : LanesAgree T.lanes L)
include hL

theorem topLeaves_withLanes (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    topLeaves { T with lanes := L } publicParam chainEnds = topLeaves T publicParam chainEnds := by
  simp only [topLeaves, hL.otsLeafHash_eq]

theorem heldPath_withLanes (publicParam : PublicParam) (held : HeldTop)
    (b : Fin (2 ^ LAYER_HEIGHT)) :
    heldPath { T with lanes := L } publicParam held b = heldPath T publicParam held b := by
  simp only [heldPath, hL.nodeHash_eq]

theorem topOutputOf_withLanes (publicParam : PublicParam)
    (chainEnds : Vector (Vector Digest V) (2 ^ LAYER_HEIGHT)) :
    topOutputOf { T with lanes := L } publicParam chainEnds =
      topOutputOf T publicParam chainEnds := by
  simp only [topOutputOf, topLeaves_withLanes hL, hL.nodeHash_eq]

theorem ceremonyOutput_withLanes (publicParam : PublicParam)
    (run : List Job → m (Option (List (List Bit)))) (held : HeldTop) (tree : Tree) :
    ceremonyOutput { T with lanes := L } publicParam run held tree =
      ceremonyOutput T publicParam run held tree := by
  cases tree <;> simp only [ceremonyOutput, topOutputOf_withLanes hL, treeRoot_withLanes hL,
    hL.thInput_eq, hL.findCodeword_eq, heldPath_withLanes hL, hL.layerRoot_eq]

theorem heldAnswer_withLanes (coalition : C.Coalition) (operator : OperatorState C)
    (log : SignLog C) (request : Tsig.Request C) :
    heldAnswer { T with lanes := L } coalition operator log request =
      heldAnswer T coalition operator log request := by
  cases request <;> simp only [heldAnswer, eval_withLanes, signRound2_withLanes hL]

theorem heldSignature_withLanes (publicParam : PublicParam) (seeds : C.Term → Seed)
    (tree : Tsig.BottomTree) (leafIndex : LeafIndex) (message : Message) :
    heldSignature { T with lanes := L } publicParam seeds tree leafIndex message =
      heldSignature T publicParam seeds tree leafIndex message := by
  simp only [heldSignature, F_withLanes, signCodeword_withLanes hL, treePath_withLanes hL]

theorem checkHeld_withLanes {σ : Type} (coalition : C.Coalition) (s : RealState C σ)
    (publicKey : PublicKey) (forgery : Tsig.Forgery) :
    checkHeld { T with lanes := L } coalition s publicKey forgery =
      checkHeld T coalition s publicKey forgery := by
  simp only [checkHeld, hL.verifyWith_eq, heldSignature_withLanes hL]

end Dkg

/-! ## The games -/

section Game

variable {κ : Type} {G : OracleSpec κ} {h : Hash C (OracleComp (unifSpec + hs))}
  {L : Array UInt64 → OracleComp (unifSpec + hs) Lanes4}

theorem toHash_withLanes : (h.withLanes L).toHash = { h.toHash with lanes := L } := rfl

theorem ceremonyHash_withLanes :
    ceremonyHash (E := E) (G := G) (h.withLanes L) =
      { ceremonyHash (E := E) (G := G) h with
        lanes := fun input => StateT.lift (localStep (L input)) } := rfl

variable (hL : LanesAgree h.lanes L)
include hL

theorem LanesAgree.ceremonyHash :
    LanesAgree (ceremonyHash (E := E) (G := G) h).lanes
      fun input => StateT.lift (localStep (L input)) := fun a b c d rest hd => by
  simp only [ThresholdLeanXmss.Dkg.ceremonyHash, hL a b c d rest hd]

variable [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits) (settings : Settings)

omit hL [Field E] [Algebra Bit E] in
theorem prssSetup_withLanes : prssSetup (E := E) (G := G) (h.withLanes L) = prssSetup h := rfl

omit hL [Field E] [Algebra Bit E] in
theorem inputShares_withLanes : inputShares (E := E) (G := G) (h.withLanes L) = inputShares h :=
  rfl

omit hL [Field E] [Algebra Bit E] in
theorem bitCodec_withLanes : bitCodec (E := E) (h.withLanes L) = bitCodec h := rfl

omit hL in
theorem elementCodec_withLanes : elementCodec (h.withLanes L) K = elementCodec h K := rfl

omit hL in
theorem reshareWith_withLanes (ctx : Context C) :
    reshareWith (G := G) (h.withLanes L) K ctx = reshareWith h K ctx := rfl

omit hL in
theorem openRep_withLanes (ctx : Context C) :
    openRep (G := G) (h.withLanes L) K ctx = openRep h K ctx := rfl

omit hL in
theorem coinKey_withLanes : coinKey (G := G) (h.withLanes L) K = coinKey h K := rfl

omit hL in
theorem expand_withLanes : expand (G := G) (h.withLanes L) K = expand h K := rfl

omit hL in
theorem findChallenge_withLanes (key : Seed) (tries index : ℕ) :
    findChallenge (h.withLanes L) K key tries index = findChallenge h K key tries index := by
  induction tries generalizing index with
  | zero => rfl
  | succ tries ih => simp only [findChallenge, ih]; rfl

omit hL in
theorem challenge_withLanes : challenge (G := G) (h.withLanes L) K = challenge h K := by
  funext buildingBlocks
  simp only [challenge, coinKey_withLanes, findChallenge_withLanes]

omit hL [Field E] [Algebra Bit E] in
theorem compareDigests_withLanes :
    compareDigests (E := E) (G := G) (h.withLanes L) = compareDigests h := rfl

omit hL in
theorem check_withLanes (ctx : Context C) :
    check (G := G) (h.withLanes L) K ctx = check h K ctx := by
  funext buildingBlocks tuples
  simp only [check, coinKey_withLanes, expand_withLanes, challenge_withLanes,
    compareDigests_withLanes]

omit hL in
theorem realCheckBuildingBlocks_withLanes (ctx : Context C) :
    realCheckBuildingBlocks (G := G) (h.withLanes L) K ctx = realCheckBuildingBlocks h K ctx := rfl

omit hL in
theorem realRunBuildingBlocks_withLanes (ctx : Context C) (mode : ReshareMode) :
    realRunBuildingBlocks (G := G) (h.withLanes L) K ctx mode =
      realRunBuildingBlocks h K ctx mode := by
  simp only [realRunBuildingBlocks, bitCodec_withLanes, reshareWith_withLanes, openRep_withLanes,
    check_withLanes, realCheckBuildingBlocks_withLanes]

omit hL in
theorem ceremonyRun_withLanes :
    ceremonyRun (G := G) (h.withLanes L) K circuits settings =
      ceremonyRun h K circuits settings := by
  funext buildingBlocks i keys jobs
  simp only [ceremonyRun, prssSetup_withLanes, inputShares_withLanes]

theorem treeProgram_withLanes :
    treeProgram (h.withLanes L) K circuits settings = treeProgram h K circuits settings := by
  funext i operator tree
  have hc := ceremonyOutput_withLanes (hL.ceremonyHash (E := E) (G := RealSpec))
  cases tree <;> simp only [treeProgram, newTree, newTreeWith, ceremonyHash_withLanes, hc,
    ceremonyRun_withLanes, realRunBuildingBlocks_withLanes]

variable (Ro : Roles hs (OracleComp (unifSpec + hs))) (D : C.Coalition) (runLimit : ℕ)
  (program : C.Party → OperatorState C → Tree → PartyM hs C E RealSpec TreeOutput)

omit hL in
theorem treeVote_withLanes : treeVote (h.withLanes L) = treeVote h := rfl

omit hL [Field E] [Algebra Bit E] in
theorem treeRun_withLanes (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree) :
    treeRun Ro (h.withLanes L) circuits settings D program A monitor tree =
      treeRun Ro h circuits settings D program A monitor tree := by
  simp only [treeRun, treeVote_withLanes]

omit hL [Field E] [Algebra Bit E] in
theorem treeRuns_withLanes (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) (tree : Tree)
    (count : ℕ) :
    treeRuns Ro (h.withLanes L) circuits settings D runLimit program A monitor tree count =
      treeRuns Ro h circuits settings D runLimit program A monitor tree count := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [treeRuns, treeRun_withLanes, ih]

omit [Field E] [Algebra Bit E] in
theorem realOracles_withLanes (A : NetAdversary hs C E) (monitor : TreeMonitor hs C) :
    realOracles Ro (h.withLanes L) circuits settings D runLimit program A monitor =
      realOracles Ro h circuits settings D runLimit program A monitor := by
  funext request
  cases request <;> simp only [realOracles, treeRequest, signRequest, treeRuns_withLanes,
    toHash_withLanes, F_withLanes, heldAnswer_withLanes hL]
  rfl

omit [Field E] [Algebra Bit E] in
theorem forgeImpl_withLanes (A : Adversary hs C E) (monitor : TreeMonitor hs C) :
    forgeImpl Ro (h.withLanes L) circuits settings D runLimit program A monitor =
      forgeImpl Ro h circuits settings D runLimit program A monitor := by
  funext t
  rcases t with t | request | _ | _ <;> simp only [forgeImpl, realOracles_withLanes hL]
  rfl

omit [Field E] [Algebra Bit E] in
theorem gameRun_withLanes (A : Adversary hs C E) (monitor : TreeMonitor hs C) :
    gameRun Ro (h.withLanes L) circuits settings D runLimit program A monitor =
      gameRun Ro h circuits settings D runLimit program A monitor := by
  simp only [gameRun, signingPhase, treeRuns_withLanes, forgeImpl_withLanes hL, toHash_withLanes,
    checkHeld_withLanes hL]
  rfl

omit [Field E] [Algebra Bit E] in
theorem wrongOutput_withLanes : wrongOutput (h.withLanes L).toHash D = wrongOutput h.toHash D := by
  funext keys tree outputs
  simp only [wrongOutput, toHash_withLanes, topTree_withLanes hL, topLeaves_withLanes hL,
    bottomTree_withLanes hL]

theorem dkgGame_withLanes (A : Adversary hs C E) :
    dkgGame (h.withLanes L) circuits settings D runLimit K A =
      dkgGame h circuits settings D runLimit K A := by
  simp only [dkgGame, treeProgram_withLanes hL, gameRun_withLanes hL]

theorem dkgTreeGame_withLanes (A : Adversary hs C E) :
    dkgTreeGame (h.withLanes L) circuits settings D runLimit K A =
      dkgTreeGame h circuits settings D runLimit K A := by
  simp only [dkgTreeGame, treeProgram_withLanes hL, wrongOutput_withLanes hL, gameRun_withLanes hL]

theorem honestDkg_withLanes (b : Fin (2 ^ LAYER_HEIGHT)) :
    honestDkg (E := E) (h.withLanes L) circuits settings runLimit K b =
      honestDkg h circuits settings runLimit K b := by
  simp only [honestDkg, honestDkgWith, treeProgram_withLanes hL, treeRuns_withLanes]
  rfl

omit [Field E] [Algebra Bit E] in
theorem dealerDkg_withLanes (b : Fin (2 ^ LAYER_HEIGHT)) :
    dealerDkg (h.withLanes L).toHash b = dealerDkg h.toHash b := by
  simp only [dealerDkg, toHash_withLanes, dealerKeyGen_withLanes hL, topLeaves_withLanes hL,
    bottomTree_withLanes hL]

end Game

end ThresholdLeanXmss.Dkg
