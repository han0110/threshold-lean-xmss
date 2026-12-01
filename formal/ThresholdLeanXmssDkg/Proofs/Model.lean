module

public import ThresholdLeanXmssDkg.Layouts
public import ThresholdLeanXmssDkg.Trees
public import ThresholdLeanXmss.Proofs.Correctness.Statement

/-!
# Proofs: the oracle model of the DKG claims

The random-oracle model on bytes from the table of a fixed `Th`, the classes of the byte inputs,
and the model with the setup hashes on a typed oracle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (Model runIn)
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes)
open EthLib.Cryptography.Hash.Keccak (digestEquiv lanesBytes)
open EthLib.Base (listEquivByteArray)
open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The model on bytes -/

/-- The inputs of `H` that the MPC evaluates as a circuit, namely a chain step and the commitment
`c_e`. -/
def MpcInput (input : HashInput) : Prop :=
  (∃ (P : PublicParam) (layer : Layer) (e : UInt32) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1))
      (value : Digest),
    input = lanesBytes (thInput P (.chain layer e mu) #[value.lo, value.hi, i.val.toUInt64, 0])) ∨
  ∃ (P : PublicParam) (e : UInt32) (ρ : Digest),
    input = lanesBytes #[P.lo, P.hi, (Tsig.tweak 7 1 (layerHi .bottom 0) e).lo,
      (Tsig.tweak 7 1 (layerHi .bottom 0) e).hi, ρ.lo, ρ.hi, 0, 0]

/-- The tag blocks of the hash inputs that only the setup uses. -/
def setupTags : List (List UInt8) :=
  ["thlxmss-commit", "thlxmss-derive", "thlxmss-shared-keys", "thlxmss-vote", "thlxmss-copy",
    "thlxmss-history", "thlxmss-digest", "thlxmss-coin", "thlxmss-expand", "rss-prss"].map Tsig.tag

/-- A byte input that starts with a tag block of the setup.

A malformed input with such a tag block is one. -/
def IsSetupInput (input : HashInput) : Prop := ∃ block ∈ setupTags, block <+: input

/-- The table of a fixed function `Th` on the inputs that the MPC evaluates. -/
def thCache (Th : HashInput → HashOutput) : HashSpec.QueryCache :=
  open Classical in QueryCache.ofFn fun input => if MpcInput input then some (Th input) else none

/-- The model of the DKG claims, the random-oracle model on bytes from the table of `Th`.

`H` on an input of the MPC is the fixed function `Th`, and `H` on each other input is lazy. -/
def model (Th : HashInput → HashOutput) : Model HashSpec := Tsig.romFrom (thCache Th)

/-- The hash calls of the DKG in the model.
Each hash is one query to the byte oracle. -/
def romHash (C : Committee) (aes : Aes) : Hash C (OracleComp (unifSpec + HashSpec)) :=
  Hash.ofBytes aes (Tsig.romHash C)
    fun input => digestEquiv <$> liftM (HashSpec.query (listEquivByteArray.symm input))

/-- The hash calls of the signing with `H` as the fixed function `Th`.

No job calls the PRF or a mask. -/
def fixedHash (C : Committee) (Th : HashInput → HashOutput) : Tsig.Hash C Id :=
  Tsig.Hash.ofBytes (fun input => pure (ofOutputLanes (Th (lanesBytes input))))
    fun input => pure (digestEquiv (Th input.toList))

/-- The circuits compute the jobs of leanXMSS with the fixed function `Th`.

The jobs are the chain steps and the commitment. -/
def CircuitsCompute (C : Committee) (circuits : Circuits) (Th : HashInput → HashOutput) : Prop :=
  ∀ (publicParam : PublicParam) (job : Job) (F : Tsig.Point → Digest),
    job.points.length = job.kind.arity →
    (circuits publicParam job.kind).eval ((job.points.map F).flatMap bitsOfDigest) =
      (referenceJob (fixedHash C Th) (fun x => pure (F x)) publicParam job).run

/-- The lazy random-oracle model of a world from a given table. -/
def lazyFrom [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (cache : hs.QueryCache) :
    Model hs where
  State := hs.QueryCache
  setup := pure cache
  handler := hs.romImpl

/-! ## The model with a typed setup oracle -/

/-- An input of a hash of the setup.
Each constructor is one domain. -/
inductive SetupQuery (C : Committee)
  | commit (phase : Phase) (sender receiver : C.Party) (reveal : List Seed)
  | derive (phase : Phase) (kind : KeyKind) (parts : List Seed)
  | sharedKeys (phase : Phase) (keys : List Seed)
  | copy (values : List Bit)
  | history (values : List Bit)
  | digest (salt : List Bit) (history : Seed)
  | streamKey (key : Seed)
  | coinKey (tag label : ℕ) (value : List Bit)
  | expand (key : Seed) (index : ℕ)
  | voteSeed (publicParam : PublicParam)
  | voteTop (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest)
  | voteBottom (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree)

instance : DecidableEq (SetupQuery C) := Classical.decEq _

/-- The oracle of the setup hashes. -/
abbrev TypedSetupSpec (C : Committee) := SetupQuery C →ₒ HashOutput

/-- The byte oracle of EthLib and the oracle of the setup hashes. -/
abbrev DkgSpec (C : Committee) := HashSpec + TypedSetupSpec C

instance : ∀ t : (DkgSpec C).Domain, SampleableType ((DkgSpec C).Range t)
  | .inl _ => inferInstanceAs (SampleableType HashOutput)
  | .inr _ => inferInstanceAs (SampleableType HashOutput)

/-- A hash of the setup as one query to its oracle. -/
def setupHash (q : SetupQuery C) : OracleComp (unifSpec + DkgSpec C) Seed :=
  ofOutputLanes <$> (query (spec := unifSpec + DkgSpec C) (.inr (.inr q)) : OracleComp _ HashOutput)

/-- A computation on coins and the byte oracle, in the world with the oracle of the setup hashes. -/
def liftTyped {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) :
    OracleComp (unifSpec + DkgSpec C) α :=
  simulateQ (fun t => match t with
    | .inl n => query (spec := unifSpec + DkgSpec C) (.inl n)
    | .inr x => query (spec := unifSpec + DkgSpec C) (.inr (.inl x))) oa

/-- The hash calls of the signing, on the byte oracle, in the world with the typed oracle. -/
def signingHash (C : Committee) : Tsig.Hash C (OracleComp (unifSpec + DkgSpec C)) where
  lanes input := liftTyped ((Tsig.romHash C).lanes input)
  prf seed x := liftTyped ((Tsig.romHash C).prf seed x)
  mask key x message J := liftTyped ((Tsig.romHash C).mask key x message J)

/-- The hash calls of the DKG, with the signing calls on bytes and each setup hash on its typed
oracle. -/
def typedHash (C : Committee) (aes : Aes) : Hash C (OracleComp (unifSpec + DkgSpec C)) where
  toHash := signingHash C
  commit phase i j reveal := setupHash (.commit phase i j reveal)
  derive phase kind parts := setupHash (.derive phase kind parts)
  sharedKeys phase keys := setupHash (.sharedKeys phase keys)
  copy values := setupHash (.copy values)
  history values := setupHash (.history values)
  digest salt history := setupHash (.digest salt history)
  coinKey tag label values := setupHash (.coinKey tag label values)
  expand key index := setupHash (.expand key index)
  voteSeed publicParam := setupHash (.voteSeed publicParam)
  voteTop leaves root := setupHash (.voteTop leaves root)
  voteBottom b tree := setupHash (.voteBottom b tree)
  stream _ key ρ idx position :=
    (fun k => aes.eval (keyOfDigest (halfOf 0 k)) (ρ, idx, position)) <$> setupHash (.streamKey key)

/-- The table of the typed model, `Th` on the inputs of the MPC and nothing on the typed oracle.

The typed model is `lazyFrom (typedCache Th)`. -/
def typedCache (Th : HashInput → HashOutput) : (DkgSpec C).QueryCache :=
  open Classical in QueryCache.ofFn fun t => match t with
    | .inl input => if MpcInput input then some (Th input) else none
    | .inr _ => none

end ThresholdLeanXmss.Dkg
