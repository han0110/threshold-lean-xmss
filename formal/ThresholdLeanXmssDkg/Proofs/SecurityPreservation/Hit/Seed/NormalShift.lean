module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.NormalForm
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Vector

/-!
# The shift statement on the normal form of the seed generation

`seedGenAt` is the normal form `seedGenNormal` with the commit addresses `commitAt` and the derive
addresses `termAt` as parameters. `PartsShift` states that the normal form on the parts with the
term part of a hidden term shifted is `seedGenAt` on the unshifted parts with the addresses of the
shifted parts.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open ThresholdLeanXmssSecurity.DkgSecurityProof.SeedCompare (shiftAll)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)] {E : Type} (prims : Primitives hs C)

/-! ## The parts of a hidden term -/

/-- The commit calls of the honest operators with the commit addresses `commitAt`. -/
def commitDrawsAt (D : C.Coalition) (commitAt : C.Party → C.Party → SetupQuery C) :
    OracleComp (WorldSpec (RoSpec hs C)) (C.Party → List Seed) :=
  OverPermutation.sequenceFin fun i => if i ∈ D.1 then pure [] else
    free (C.parties.mapM fun j => liftComp (roSetup prims (commitAt i j)) (LocalSpec hs C))

/-- The derive calls of operator `i` with the derive addresses `termAt i inbox` of the held
terms. -/
def deriveAt (D : C.Coalition) (parts : C.Party → Parts C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C) (i : C.Party) (inbox : Mail C E) :
    OracleComp (LocalSpec hs C) (Seed × (C.Term → Seed) × (C.Party → Seed)) :=
  liftComp (roSetup prims (.derive .seedGen .parameter
    (C.parties.map fun k => (normView D parts i inbox k).parameter))) (LocalSpec hs C) >>=
    fun parameter =>
  C.terms.mapM (fun T => if i ∈ C.holders T then
    liftComp (roSetup prims (termAt i inbox T)) (LocalSpec hs C) else pure zeroSeed) >>= fun term =>
  C.parties.mapM (fun j => if h : j = i then pure zeroSeed else
    liftComp (roSetup prims (.derive .seedGen .pair
      [(normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.1).pair
          (C.pairOf i j (Ne.symm h)).1.2,
        (normView D parts i inbox (C.pairOf i j (Ne.symm h)).1.2).pair
          (C.pairOf i j (Ne.symm h)).1.1])) (LocalSpec hs C)) >>= fun pair =>
  pure (parameter, fun T => term.getD (C.terms.idxOf T) zeroSeed, fun j => pair.getD j.val zeroSeed)

/-- The local step of operator `i` after round 2 with the commit addresses `commitAt` and the
derive addresses `termAt`. -/
def revealNextAt (D : C.Coalition) (parts : C.Party → Parts C)
    (commitAt : C.Party → C.Party → SetupQuery C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C) (committed : C.Party → Mail C E)
    (i : C.Party) (inbox : Mail C E) : OracleComp (LocalSpec hs C) (Option (SeedGenEchoData C)) :=
  C.parties.mapM (fun k => liftComp (roSetup prims
      (if k ∈ D.1 ∨ k = i then openAddress D parts i inbox k else commitAt k i))
      (LocalSpec hs C)) >>= fun opens =>
    if openCheck .seedGen i (parts i) (committed i) (normRevealed D parts i inbox) opens then
      deriveAt prims D parts termAt i inbox >>= fun keys =>
        C.parties.mapM (fun j => liftComp (roSetup prims (sharedAddress i j keys.2.1))
          (LocalSpec hs C)) >>= fun shared =>
          pure (some (keys, shared))
    else pure none

/-- The normal form with the commit addresses `commitAt` and the derive addresses `termAt`. -/
def seedGenAt (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) (state : net.State)
    (early : CallLog hs) (publicParam : PublicParam) (dealt : C.Party → Tsig.Keys C)
    (parts : C.Party → Parts C) (commitAt : C.Party → C.Party → SetupQuery C)
    (termAt : C.Party → Mail C E → C.Term → SetupQuery C) :
    OracleComp (WorldSpec (RoSpec hs C)) (net.State × (C.Party → Option (Tsig.Keys C))) :=
  commitDrawsAt prims D commitAt >>= fun commitments =>
  observe (net.round state (commitMail D commitments)) >>= fun r =>
  programBlock prims D (early ++ r.2) r.1.2 publicParam dealt parts >>= fun _ =>
  levelRound D net (setupRounds - 1) r.1.1 (revealReady (commitInbox D commitments r.1.2))
    (fun i _ => revealOutbox .seedGen i (parts i))
    (fun i _ inbox => revealNextAt prims D parts commitAt termAt (commitInbox D commitments r.1.2)
      i inbox) fun f2 s2 d2 =>
  levelRound D net f2 s2 d2 (fun i x => echoOutbox .seedGen i x.1 x.2) echoNext fun _ s3 d3 =>
  pure (s3, fun j => if j ∈ D.1 then none else d3 j)

/-- For a term `T` with no corrupt holder and each shift `c`, the normal form on the parts with the
term part of `T` of each operator `k` shifted by `c k` is the normal form on the unshifted parts in
which the commit calls and the derive calls ask the addresses of the shifted parts. -/
def PartsShift (D : C.Coalition) (net : NetAdversary (RoSpec hs C) C E) : Prop :=
  ∀ (state : net.State) (early : CallLog hs) (publicParam : PublicParam)
    (dealt : C.Party → Tsig.Keys C) (parts : C.Party → Parts C) (T : C.Term) (c : C.Party → Seed),
    ¬ KnownTo D.1 T →
    seedGenNormal prims D net state early publicParam dealt (shiftAll T c parts) =
      seedGenAt prims D net state early publicParam dealt parts (commitAddress (shiftAll T c parts))
        (termAddress D (shiftAll T c parts))

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
