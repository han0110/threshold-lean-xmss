module

public import ThresholdLeanXmssDkg.Proofs.World.InlineGame
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Proofs.HashSig.Permutation

/-!
# Proofs: the world with a stream query for each key

The hash oracles and the oracle `PRG` of one bit for each stream input, the world on them with
its count, the games in it, and their bridges to the games of the claims.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg

open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.SufCma (runIn)
open OracleComp OracleSpec ENNReal
open ThresholdLeanXmss.Reduction.MapMonad (mapHash)

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}

/-! ## The oracles -/

/-- An input `((name, key), ρ, idx, position)` of `PRG`. -/
abbrev PrgInput (C : Committee) := StreamInput C

/-- The hash oracles `hs`, and `PRG` of one bit. -/
abbrev RoSpec (hs : OracleSpec ι) (C : Committee) := StreamWorld hs C

/-- Private sampling, the hash oracles and `PRG`. -/
abbrev LocalSpec (hs : OracleSpec ι) (C : Committee) := unifSpec + RoSpec hs C

/-- One query of `PRG`. -/
def prgQuery (x : PrgInput C) : OracleComp (LocalSpec hs C) Bit :=
  query (spec := LocalSpec hs C) (.inr (.inr x))

/-- The hash calls of `real`, and each stream as one query of `PRG`. -/
def prgHash (real : Hash C (OracleComp (unifSpec + hs))) : Hash C (OracleComp (LocalSpec hs C)) :=
  { lanes := fun input => liftStreams (real.lanes input)
    prf := fun seed x => liftStreams (real.prf seed x)
    mask := fun key x message J => liftStreams (real.mask key x message J)
    commit := fun phase i j reveal => liftStreams (real.commit phase i j reveal)
    derive := fun phase kind parts => liftStreams (real.derive phase kind parts)
    sharedKeys := fun phase keys => liftStreams (real.sharedKeys phase keys)
    copy := fun values => liftStreams (real.copy values)
    history := fun values => liftStreams (real.history values)
    digest := fun salt history => liftStreams (real.digest salt history)
    coinKey := fun tag label values => liftStreams (real.coinKey tag label values)
    expand := fun key index => liftStreams (real.expand key index)
    voteSeed := fun publicParam => liftStreams (real.voteSeed publicParam)
    voteTop := fun leaves root => liftStreams (real.voteTop leaves root)
    voteBottom := fun b tree => liftStreams (real.voteBottom b tree)
    stream := fun name key ρ idx position => prgQuery ((name, key), ρ, idx, position) }

open EthLib.Cryptography.HashSig (HashOutput) in
open EthLib.Cryptography.Hash.Keccak (digestEquiv lanes4BytesEquiv) in
/-- An answer of 256 bits as a seed of four lanes. -/
def seedEquiv : HashOutput ≃ Seed := digestEquiv.trans lanes4BytesEquiv.symm

instance : Fintype Seed := Fintype.ofEquiv _ seedEquiv

instance : SampleableType Seed := SampleableType.ofEquiv seedEquiv

/-- The hash call of `real` at a setup input that gives a seed.
A stream key gives no seed, since its stream gives bits. -/
def setupCall {m : Type → Type} (real : Hash C m) : SetupQuery C → Option (m Seed)
  | .commit phase i j reveal => some (real.commit phase i j reveal)
  | .derive phase kind parts => some (real.derive phase kind parts)
  | .sharedKeys phase keys => some (real.sharedKeys phase keys)
  | .copy values => some (real.copy values)
  | .history values => some (real.history values)
  | .digest salt history => some (real.digest salt history)
  | .streamKey _ => none
  | .coinKey tag label values => some (real.coinKey tag label values)
  | .expand key index => some (real.expand key index)
  | .voteSeed publicParam => some (real.voteSeed publicParam)
  | .voteTop leaves root => some (real.voteTop leaves root)
  | .voteBottom b tree => some (real.voteBottom b tree)

/-- The table of the fixed hash inputs, and the hash calls whose streams answer `PRG`.
Each setup and signing hash of `real` is one decoded query at a distinct cell outside the table.
A stream is `aes` under the first half of the decoded hash of its key.
The lanes, PRF and mask cells are distinct, and the PRF decoder is not constant. -/
structure Primitives (hs : OracleSpec ι) (C : Committee) where
  fixed : hs.QueryCache
  real : Hash C (OracleComp (unifSpec + hs))
  aes : Aes
  setupCell : SetupQuery C → ι
  setupEquiv : (q : SetupQuery C) → hs.Range (setupCell q) ≃ Seed
  setup_eq : ∀ q oa, setupCall real q = some oa → oa = setupEquiv q <$>
    (query (spec := unifSpec + hs) (.inr (setupCell q)) : OracleComp (unifSpec + hs) _)
  stream_eq : ∀ name key ρ idx position, real.stream name key ρ idx position =
    (fun v => aes.eval (keyOfDigest (halfOf 0 (setupEquiv (.streamKey key) v))) (ρ, idx, position))
      <$> (query (spec := unifSpec + hs) (.inr (setupCell (.streamKey key))) :
        OracleComp (unifSpec + hs) _)
  setupCell_injective : Function.Injective setupCell
  fixed_setupCell : ∀ q, fixed (setupCell q) = none
  setupEquiv_heq : ∀ q q' u u', setupEquiv q u = setupEquiv q' u' → HEq u u'
  lanesCell : Array UInt64 → ι
  lanesDecode : (x : Array UInt64) → hs.Range (lanesCell x) → EthLib.Cryptography.Hash.Keccak.Lanes4
  lanes_eq : ∀ x, real.lanes x = lanesDecode x <$>
    (query (spec := unifSpec + hs) (.inr (lanesCell x)) : OracleComp (unifSpec + hs) _)
  prfCell : Seed → Tsig.Point → ι
  prfDecode : (seed : Seed) → (x : Tsig.Point) → hs.Range (prfCell seed x) → Digest
  prf_eq : ∀ seed x, real.prf seed x = prfDecode seed x <$>
    (query (spec := unifSpec + hs) (.inr (prfCell seed x)) : OracleComp (unifSpec + hs) _)
  maskCell : Seed → Tsig.Point → Message → C.Quorum → ι
  maskDecode : (key : Seed) → (x : Tsig.Point) → (message : Message) → (J : C.Quorum) →
    hs.Range (maskCell key x message J) → Digest
  mask_eq : ∀ key x message J, real.mask key x message J = maskDecode key x message J <$>
    (query (spec := unifSpec + hs) (.inr (maskCell key x message J)) : OracleComp (unifSpec + hs) _)
  lanesCell_ne_setupCell : ∀ a b c d rest q, d.toUInt8 ≠ 95 →
    lanesCell ⟨a :: b :: c :: d :: rest⟩ ≠ setupCell q
  prfCell_ne_setupCell : ∀ seed x q, prfCell seed x ≠ setupCell q
  maskCell_ne_setupCell : ∀ key x message J q, maskCell key x message J ≠ setupCell q
  lanesCell_ne_prfCell : ∀ a b c d rest seed x, d.toUInt8 ≠ 95 →
    lanesCell ⟨a :: b :: c :: d :: rest⟩ ≠ prfCell seed x
  lanesCell_ne_maskCell : ∀ a b c d rest key x message J, d.toUInt8 ≠ 95 →
    lanesCell ⟨a :: b :: c :: d :: rest⟩ ≠ maskCell key x message J
  prfCell_ne_maskCell : ∀ seed x key y message J, prfCell seed x ≠ maskCell key y message J
  fixed_prfCell : ∀ seed x, fixed (prfCell seed x) = none
  prfDecode_ne : ∀ seed x u, ∃ v, prfDecode seed x v ≠ prfDecode seed x u

namespace Primitives

/-- The cell of the hash of a stream key. -/
abbrev streamCell (prims : Primitives hs C) (key : Seed) : ι := prims.setupCell (.streamKey key)

/-- The AES key of a stream from the answer at the cell of its key. -/
abbrev decode (prims : Primitives hs C) (key : Seed) (v : hs.Range (prims.streamCell key)) :
    BitVec 128 :=
  keyOfDigest (halfOf 0 (prims.setupEquiv (.streamKey key) v))

section SetupCalls

variable (prims : Primitives hs C)

/-- The query of `real` at the cell of a setup input. -/
abbrev setupQuery (q : SetupQuery C) :
    OracleComp (unifSpec + hs) (hs.Range (prims.setupCell q)) :=
  query (spec := unifSpec + hs) (.inr (prims.setupCell q))

theorem commit_eq (phase : Phase) (i j : C.Party) (reveal : List Seed) :
    prims.real.commit phase i j reveal = prims.setupEquiv (.commit phase i j reveal) <$>
      prims.setupQuery (.commit phase i j reveal) := prims.setup_eq _ _ rfl

theorem derive_eq (phase : Phase) (kind : KeyKind) (parts : List Seed) :
    prims.real.derive phase kind parts = prims.setupEquiv (.derive phase kind parts) <$>
      prims.setupQuery (.derive phase kind parts) := prims.setup_eq _ _ rfl

theorem sharedKeys_eq (phase : Phase) (keys : List Seed) :
    prims.real.sharedKeys phase keys = prims.setupEquiv (.sharedKeys phase keys) <$>
      prims.setupQuery (.sharedKeys phase keys) := prims.setup_eq _ _ rfl

theorem expand_eq (key : Seed) (index : ℕ) :
    prims.real.expand key index = prims.setupEquiv (.expand key index) <$>
      prims.setupQuery (.expand key index) := prims.setup_eq _ _ rfl

theorem voteSeed_eq (publicParam : PublicParam) :
    prims.real.voteSeed publicParam = prims.setupEquiv (.voteSeed publicParam) <$>
      prims.setupQuery (.voteSeed publicParam) := prims.setup_eq _ _ rfl

theorem voteTop_eq (leaves : Vector Digest (2 ^ LAYER_HEIGHT)) (root : Digest) :
    prims.real.voteTop leaves root = prims.setupEquiv (.voteTop leaves root) <$>
      prims.setupQuery (.voteTop leaves root) := prims.setup_eq _ _ rfl

theorem voteBottom_eq (b : Fin (2 ^ LAYER_HEIGHT)) (tree : Tsig.BottomTree) :
    prims.real.voteBottom b tree = prims.setupEquiv (.voteBottom b tree) <$>
      prims.setupQuery (.voteBottom b tree) := prims.setup_eq _ _ rfl

/-- The decoded uniform answer at a setup cell is a uniform seed. -/
theorem setupEquiv_uniform [∀ t, SampleableType (hs.Range t)] (q : SetupQuery C) :
    prims.setupEquiv q <$> ($ᵗ hs.Range (prims.setupCell q)) =ᵈ ($ᵗ Seed) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (prims.setupEquiv q).bijective

end SetupCalls

/-- The hash calls of the honest operators in the world, with each stream as one query. -/
abbrev hash (prims : Primitives hs C) : Hash C (OracleComp (LocalSpec hs C)) := prgHash prims.real

section World

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

/-- `H` answers an input of the table with its value, and every other input as a lazy random
oracle. -/
abbrev hashAnswer : QueryImpl hs (StateT hs.QueryCache ProbComp) := Dkg.hashAnswer prims.fixed

/-- `H` answers a setup cell as a lazy random oracle. -/
theorem hashAnswer_setupCell (q : SetupQuery C) :
    prims.hashAnswer (prims.setupCell q) = hs.randomOracle (prims.setupCell q) := by
  simp [Dkg.hashAnswer, prims.fixed_setupCell q]

/-- `H` answers a setup cell with no cached value by a fresh uniform answer, which it caches. -/
theorem hashAnswer_setupCell_run_fresh (q : SetupQuery C) {s : hs.QueryCache}
    (hfresh : s (prims.setupCell q) = none) :
    (prims.hashAnswer (prims.setupCell q)).run s =
      (fun u => (u, s.cacheQuery (prims.setupCell q) u)) <$> ($ᵗ hs.Range (prims.setupCell q)) := by
  rw [hashAnswer_setupCell, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hfresh]
  rfl

/-- `PRG` answers with `aes` under the decoded answer of `H` at the cell of the stream key. -/
def prgAnswer : QueryImpl (PrgInput C →ₒ Bit) (StateT hs.QueryCache ProbComp) := fun x => do
  let derived ← prims.hashAnswer (prims.streamCell x.1.2)
  pure (prims.aes.eval (prims.decode x.1.2 derived) x.2)

/-- Private sampling, `H` and `PRG`. -/
def localAnswer : QueryImpl (LocalSpec hs C) (StateT hs.QueryCache ProbComp) :=
  unifFwdImpl hs + (prims.hashAnswer + prims.prgAnswer)

/-- A programming query of `H`, as `Dkg.programAnswer`.
`PRG` has no programming. -/
def programAnswer : QueryImpl (ProgramSpec (RoSpec hs C)) (StateT hs.QueryCache ProbComp) :=
  fun x => match x with
    | ⟨.inl t, u⟩ => Dkg.programAnswer prims.fixed ⟨t, u⟩
    | ⟨.inr _, _⟩ => pure false

/-- The world without the query count. -/
abbrev worldAnswer : QueryImpl (WorldSpec (RoSpec hs C)) (StateT hs.QueryCache ProbComp) :=
  prims.localAnswer + prims.programAnswer + prims.localAnswer

/-- The cost of a query in the world.
A counted call of `H` outside the table, of `PRG` and of the programming costs one. -/
def cost : (WorldSpec (RoSpec hs C)).Domain → ℕ
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr (.inl t))) => if (prims.fixed t).isSome then 0 else 1
  | .inl _ => 1
  | .inr _ => 0

/-- The world of the claims of the setup with `PRG`.
The adversary calls the counted copy and the honest parties call the free copy, on one cache. -/
def world : QueryImpl (WorldSpec (RoSpec hs C)) (AddWriterT ℕ (StateT hs.QueryCache ProbComp)) :=
  QueryImpl.withAddCost prims.worldAnswer prims.cost

/-- Run a computation in `world` from an empty cache, with its count of counted queries. -/
def runWorld {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) : ProbComp (α × ℕ) :=
  (simulateQ prims.world oa).run.run' ∅

/-- The probability that a computation outputs `true` in `world`. -/
def accepts (oa : OracleComp (WorldSpec (RoSpec hs C)) Bool) : ℝ :=
  (Pr{let r ← prims.runWorld oa}[r.1 = true]).toReal

end World

end Primitives

/-! ## The primitives of the claims -/

section Claims

open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput ofOutputLanes
  digestEquiv_eq_ofOutput bytes_ofOutputLanes queryLanes oracleHash)
open EthLib.Cryptography.Hash.Keccak (digestEquiv Lanes2 Lanes4 lanes4BytesEquiv lanesBytes)
open EthLib.Base (listEquivByteArray)

theorem coe_seedEquiv : (⇑seedEquiv : HashOutput → Seed) = ofOutputLanes := by
  funext v
  apply lanes4BytesEquiv.injective
  exact (Equiv.apply_symm_apply lanes4BytesEquiv (digestEquiv v)).trans
    ((digestEquiv_eq_ofOutput v).trans (bytes_ofOutputLanes v).symm)

/-- The typed hash at each setup input is one query of the typed oracle. -/
theorem typedHash_setup_eq (aes : Aes) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + DkgSpec C) Seed) (h : setupCall (typedHash C aes) q = some oa) :
    oa = seedEquiv <$> (query (spec := unifSpec + DkgSpec C) (.inr (.inr q)) :
      OracleComp (unifSpec + DkgSpec C) _) := by
  cases q <;> simp only [setupCall, typedHash, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp only [setupHash, coe_seedEquiv]

/-- A stream of the typed hash is `aes` under the hash of its key on the typed oracle. -/
theorem typedHash_stream_eq (aes : Aes) (name : KeyName C) (key : Seed) (ρ idx position : ℕ) :
    (typedHash C aes).stream name key ρ idx position =
      (fun v => aes.eval (keyOfDigest (halfOf 0 (seedEquiv v))) (ρ, idx, position)) <$>
        (query (spec := unifSpec + DkgSpec C) (.inr (.inr (.streamKey key))) :
          OracleComp (unifSpec + DkgSpec C) _) := by
  simp [typedHash, setupHash, Functor.map_map, coe_seedEquiv]

/-- The byte hash at each setup input is one query of the byte oracle at its setup bytes. -/
theorem romHash_setup_eq (aes : Aes) (q : SetupQuery C)
    (oa : OracleComp (unifSpec + HashSpec) Seed) (h : setupCall (romHash C aes) q = some oa) :
    oa = seedEquiv <$> (query (spec := unifSpec + HashSpec) (.inr (setupBytes q)) :
      OracleComp (unifSpec + HashSpec) _) := by
  cases q <;> simp only [setupCall, romHash, Hash.ofBytes, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

/-- A stream of the byte hash is `aes` under the hash of its tagged key on the byte oracle. -/
theorem romHash_stream_eq (aes : Aes) (name : KeyName C) (key : Seed) (ρ idx position : ℕ) :
    (romHash C aes).stream name key ρ idx position =
      (fun v => aes.eval (keyOfDigest (halfOf 0 (seedEquiv v))) (ρ, idx, position))
        <$> (query (spec := unifSpec + HashSpec) (.inr (setupBytes (C := C) (.streamKey key))) :
          OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes]
  rfl

/-- No setup input is in the table of `Th`, since no MPC input is a setup input. -/
theorem thCache_setupBytes (Th : HashInput → HashOutput) (q : SetupQuery C) :
    thCache Th (setupBytes q) = none := by
  have hsetup : IsSetupInput (setupBytes q) := by
    obtain ⟨rest, h⟩ := setupBytes_tag q
    refine ⟨Tsig.tag (setupTagName q), ?_, h ▸ List.prefix_append _ _⟩
    cases q <;> simp [setupTags, setupTagName]
  simp only [thCache, QueryCache.ofFn_apply, ite_eq_right_iff, reduceCtorEq, imp_false]
  exact fun h => not_isSetupInput_of_mpcInput (setupBytes q) h hsetup

/-- Byte 24 of each setup input is `_`. -/
theorem setupBytes_byte (q : SetupQuery C) : (setupBytes q)[24]? = some 95 := by
  obtain ⟨rest, hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have hmem : Tsig.tag (setupTagName q) ∈ setupTags := by
    cases q <;> simp [setupTags, setupTagName]
  rw [hq, List.getElem?_append_left (by omega)]
  exact setupTags_byte _ hmem

/-- Bytes whose byte 24 is not `_` are no setup input. -/
theorem ne_setupBytes {input : HashInput} {byte : UInt8} (h : input[24]? = some byte)
    (hbyte : byte ≠ 95) (q : SetupQuery C) : input ≠ setupBytes q := by
  rintro rfl
  rw [setupBytes_byte] at h
  exact hbyte (Option.some_inj.mp h).symm

/-- An input that starts with a tag other than a setup tag is no setup input. -/
theorem tag_append_ne_setupBytes {name : String} (hname : name.toUTF8.size ≤ 32)
    (hnot : Tsig.tag name ∉ setupTags) (rest : List UInt8) (q : SetupQuery C) :
    Tsig.tag name ++ rest ≠ setupBytes q := by
  intro h
  obtain ⟨rest', hq⟩ := setupBytes_tag q
  have hsize : (Tsig.tag (setupTagName q)).length = 32 :=
    Tsig.length_tag _ (by cases q <;> simp only [setupTagName] <;> decide)
  have hmem : Tsig.tag (setupTagName q) ∈ setupTags := by
    cases q <;> simp [setupTags, setupTagName]
  rw [hq] at h
  exact hnot ((List.append_inj h (by rw [hsize, Tsig.length_tag _ hname])).1 ▸ hmem)

/-- A PRF input is no setup input. -/
theorem prfInput_ne_setupBytes (seed : Seed) (x : Tsig.Point) (q : SetupQuery C) :
    listEquivByteArray.symm (Tsig.prfInput seed x) ≠ setupBytes q := by
  change Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList ≠ _
  rw [List.append_assoc]
  exact tag_append_ne_setupBytes (by decide) (by decide +kernel) _ q

/-- A mask input is no setup input. -/
theorem maskInput_ne_setupBytes (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) (q : SetupQuery C) :
    listEquivByteArray.symm (Tsig.maskInput key x message J) ≠ setupBytes q := by
  change Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++
    message.bytes.toList ++ Tsig.quorumBytes J ≠ _
  simp only [List.append_assoc]
  exact tag_append_ne_setupBytes (by decide) (by decide +kernel) _ q

/-- Byte 24 of a PRF input is `_`. -/
theorem prfInput_byte (seed : Seed) (x : Tsig.Point) :
    (listEquivByteArray.symm (Tsig.prfInput seed x))[24]? = some 95 := by
  change (Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList)[24]? = _
  rw [List.append_assoc, List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega)]
  decide +kernel

/-- Byte 24 of a mask input is `_`. -/
theorem maskInput_byte (key : Seed) (x : Tsig.Point) (message : Message) (J : C.Quorum) :
    (listEquivByteArray.symm (Tsig.maskInput key x message J))[24]? = some 95 := by
  change (Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ x.encode.bytes.toList ++
    message.bytes.toList ++ Tsig.quorumBytes J)[24]? = _
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega)]
  decide +kernel

/-- A PRF input is no mask input, since their tags differ at byte 8. -/
theorem prfInput_ne_maskInput (seed : Seed) (x : Tsig.Point) (key : Seed) (y : Tsig.Point)
    (message : Message) (J : C.Quorum) :
    listEquivByteArray.symm (Tsig.prfInput seed x) ≠
      listEquivByteArray.symm (Tsig.maskInput key y message J) := by
  change Tsig.tag "thlxmss-prf" ++ seed.bytes.toList ++ x.encode.bytes.toList ≠
    Tsig.tag "thlxmss-mask" ++ key.bytes.toList ++ y.encode.bytes.toList ++
      message.bytes.toList ++ Tsig.quorumBytes J
  intro h
  have h8 := congrArg (fun l : List UInt8 => l[8]?) h
  simp only [List.append_assoc] at h8
  rw [List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega),
    List.getElem?_append_left (by rw [Tsig.length_tag _ (by decide)]; omega)] at h8
  exact absurd h8 (by decide +kernel)

/-- Byte 24 of an input of the MPC is `0`. -/
theorem mpcInput_byte {input : HashInput} (h : MpcInput input) : input[24]? = some 0 := by
  rcases h with ⟨P, layer, e, i, mu, value, rfl⟩ | ⟨P, e, ρ, rfl⟩
  · exact lanesBytes_byte _ _ _ _ _
  · exact lanesBytes_byte _ _ _ _ _

theorem not_mpcInput_of_byte {input : HashInput} (h : input[24]? = some 95) : ¬ MpcInput input :=
  fun hm => absurd (h.symm.trans (mpcInput_byte hm)) (by decide)

/-- The bytes of lanes whose fourth lane does not end in `_` are no input with byte 24 `_`. -/
theorem lanesBytes_ne_of_byte {a b c d : UInt64} {rest : List UInt64} (hd : d.toUInt8 ≠ 95)
    {input : HashInput} (h : input[24]? = some 95) :
    lanesBytes ⟨a :: b :: c :: d :: rest⟩ ≠ input := by
  rintro rfl
  rw [lanesBytes_byte] at h
  exact hd (Option.some_inj.mp h)

/-- No PRF input is in the table of `Th`. -/
theorem thCache_prfInput (Th : HashInput → HashOutput) (seed : Seed) (x : Tsig.Point) :
    thCache Th (listEquivByteArray.symm (Tsig.prfInput seed x)) = none := by
  simp [thCache, QueryCache.ofFn_apply, not_mpcInput_of_byte (prfInput_byte seed x)]

/-- No PRF input is in the typed table of `Th`. -/
theorem typedCache_prfInput (Th : HashInput → HashOutput) (seed : Seed) (x : Tsig.Point) :
    typedCache (C := C) Th (.inl (listEquivByteArray.symm (Tsig.prfInput seed x))) = none := by
  simp [typedCache, QueryCache.ofFn_apply, not_mpcInput_of_byte (prfInput_byte seed x)]

/-- The first two lanes of an answer of 256 bits are not constant. -/
theorem exists_read_ne (u : HashOutput) : ∃ v : HashOutput,
    Lanes2.read ⟨(digestEquiv v).toArray⟩ 0 ≠ Lanes2.read ⟨(digestEquiv u).toArray⟩ 0 := by
  have h01 : Lanes2.read ⟨(Vector.replicate Hash.Keccak.DIGEST_LEN_256 (0 : UInt8)).toArray⟩ 0 ≠
      Lanes2.read ⟨(Vector.replicate Hash.Keccak.DIGEST_LEN_256 (1 : UInt8)).toArray⟩ 0 := by
    decide +kernel
  by_cases hu : Lanes2.read ⟨(digestEquiv u).toArray⟩ 0 =
      Lanes2.read ⟨(Vector.replicate Hash.Keccak.DIGEST_LEN_256 (0 : UInt8)).toArray⟩ 0
  · refine ⟨digestEquiv.symm (Vector.replicate Hash.Keccak.DIGEST_LEN_256 1), ?_⟩
    rw [Equiv.apply_symm_apply, hu]
    exact h01.symm
  · refine ⟨digestEquiv.symm (Vector.replicate Hash.Keccak.DIGEST_LEN_256 0), ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Ne.symm hu

/-- A lanes call of the byte hash is one query of the byte oracle. -/
theorem romHash_lanes_eq (aes : Aes) (x : Array UInt64) :
    (romHash C aes).lanes x = ofOutputLanes <$>
      (query (spec := unifSpec + HashSpec) (.inr (lanesBytes x)) :
        OracleComp (unifSpec + HashSpec) _) := by
  rfl

theorem romHash_prf_eq (aes : Aes) (seed : Seed) (x : Tsig.Point) :
    (romHash C aes).prf seed x = (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr (listEquivByteArray.symm
        (Tsig.prfInput seed x))) : OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes, Tsig.romHash, Tsig.Hash.ofBytes]
  rfl

theorem romHash_mask_eq (aes : Aes) (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) :
    (romHash C aes).mask key x message J = (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + HashSpec) (.inr (listEquivByteArray.symm
        (Tsig.maskInput key x message J))) : OracleComp (unifSpec + HashSpec) _) := by
  simp only [romHash, Hash.ofBytes, Tsig.romHash, Tsig.Hash.ofBytes]
  rfl

/-- A lanes call of the typed hash is one query of the byte oracle. -/
theorem typedHash_lanes_eq (aes : Aes) (x : Array UInt64) :
    (typedHash C aes).lanes x = ofOutputLanes <$>
      (query (spec := unifSpec + DkgSpec C) (.inr (.inl (lanesBytes x))) :
        OracleComp (unifSpec + DkgSpec C) _) := by
  change liftTyped ((romHash C aes).lanes x) = _
  rw [romHash_lanes_eq]
  simp only [liftTyped, simulateQ_map]
  rfl

theorem typedHash_prf_eq (aes : Aes) (seed : Seed) (x : Tsig.Point) :
    (typedHash C aes).prf seed x = (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
      (query (spec := unifSpec + DkgSpec C) (.inr (.inl (listEquivByteArray.symm
        (Tsig.prfInput seed x)))) : OracleComp (unifSpec + DkgSpec C) _) := by
  change liftTyped ((romHash C aes).prf seed x) = _
  rw [romHash_prf_eq]
  simp only [liftTyped]
  rfl

theorem typedHash_mask_eq (aes : Aes) (key : Seed) (x : Tsig.Point) (message : Message)
    (J : C.Quorum) :
    (typedHash C aes).mask key x message J =
      (fun v => Lanes2.read ⟨(digestEquiv v).toArray⟩ 0) <$>
        (query (spec := unifSpec + DkgSpec C) (.inr (.inl (listEquivByteArray.symm
          (Tsig.maskInput key x message J)))) : OracleComp (unifSpec + DkgSpec C) _) := by
  change liftTyped ((romHash C aes).mask key x message J) = _
  rw [romHash_mask_eq]
  simp only [liftTyped]
  rfl

/-- The primitives of the typed model from the table `Th`. -/
def Primitives.typed (Th : HashInput → HashOutput) (aes : Aes) : Primitives (DkgSpec C) C where
  fixed := typedCache Th
  real := typedHash C aes
  aes := aes
  setupCell := .inr
  setupEquiv _ := seedEquiv
  setup_eq := typedHash_setup_eq aes
  stream_eq := typedHash_stream_eq aes
  setupCell_injective := Sum.inr_injective
  fixed_setupCell _ := by simp [typedCache, QueryCache.ofFn_apply]
  setupEquiv_heq _ _ _ _ h := heq_of_eq (seedEquiv.injective h)
  lanesCell x := .inl (lanesBytes x)
  lanesDecode _ := ofOutputLanes
  lanes_eq := typedHash_lanes_eq aes
  prfCell seed x := .inl (listEquivByteArray.symm (Tsig.prfInput seed x))
  prfDecode _ _ v := Lanes2.read ⟨(digestEquiv v).toArray⟩ 0
  prf_eq := typedHash_prf_eq aes
  maskCell key x message J := .inl (listEquivByteArray.symm (Tsig.maskInput key x message J))
  maskDecode _ _ _ _ v := Lanes2.read ⟨(digestEquiv v).toArray⟩ 0
  mask_eq := typedHash_mask_eq aes
  lanesCell_ne_setupCell _ _ _ _ _ _ _ := Sum.inl_ne_inr
  prfCell_ne_setupCell _ _ _ := Sum.inl_ne_inr
  maskCell_ne_setupCell _ _ _ _ _ := Sum.inl_ne_inr
  lanesCell_ne_prfCell _ _ _ _ _ seed x hd h :=
    lanesBytes_ne_of_byte hd (prfInput_byte seed x) (Sum.inl_injective h)
  lanesCell_ne_maskCell _ _ _ _ _ key x message J hd h :=
    lanesBytes_ne_of_byte hd (maskInput_byte key x message J) (Sum.inl_injective h)
  prfCell_ne_maskCell seed x key y message J h :=
    prfInput_ne_maskInput seed x key y message J (Sum.inl_injective h)
  fixed_prfCell := typedCache_prfInput Th
  prfDecode_ne _ _ := exists_read_ne

/-- The primitives of the byte model from the table `Th`, for at most 256 operators. -/
def Primitives.bytes (hn : C.n ≤ 256) (Th : HashInput → HashOutput) (aes : Aes) :
    Primitives HashSpec C where
  fixed := thCache Th
  real := romHash C aes
  aes := aes
  setupCell := setupBytes
  setupEquiv _ := seedEquiv
  setup_eq := romHash_setup_eq aes
  stream_eq := romHash_stream_eq aes
  setupCell_injective := setupBytes_injective hn
  fixed_setupCell := thCache_setupBytes Th
  setupEquiv_heq _ _ _ _ h := heq_of_eq (seedEquiv.injective h)
  lanesCell := lanesBytes
  lanesDecode _ := ofOutputLanes
  lanes_eq := romHash_lanes_eq aes
  prfCell seed x := listEquivByteArray.symm (Tsig.prfInput seed x)
  prfDecode _ _ v := Lanes2.read ⟨(digestEquiv v).toArray⟩ 0
  prf_eq := romHash_prf_eq aes
  maskCell key x message J := listEquivByteArray.symm (Tsig.maskInput key x message J)
  maskDecode _ _ _ _ v := Lanes2.read ⟨(digestEquiv v).toArray⟩ 0
  mask_eq := romHash_mask_eq aes
  lanesCell_ne_setupCell _ _ _ _ _ q hd := ne_setupBytes (lanesBytes_byte _ _ _ _ _) hd q
  prfCell_ne_setupCell := prfInput_ne_setupBytes
  maskCell_ne_setupCell := maskInput_ne_setupBytes
  lanesCell_ne_prfCell _ _ _ _ _ seed x hd := lanesBytes_ne_of_byte hd (prfInput_byte seed x)
  lanesCell_ne_maskCell _ _ _ _ _ key x message J hd :=
    lanesBytes_ne_of_byte hd (maskInput_byte key x message J)
  prfCell_ne_maskCell := prfInput_ne_maskInput
  fixed_prfCell := thCache_prfInput Th
  prfDecode_ne _ _ := exists_read_ne

end Claims

/-! ## The streams of `prgHash` inline -/

theorem map_prgHash (real : Hash C (OracleComp (unifSpec + hs))) :
    (prgHash real).map (simulateQ (inlineStreams real)) = real := by
  rcases real with ⟨⟨lanes, prf, mask⟩, commit, derive, sharedKeys, copy, history, digest, coinKey,
    expand, voteSeed, voteTop, voteBottom, stream⟩
  simp only [Hash.map, prgHash, prgQuery, mapHash, simulateQ_inlineStreams_liftStreams,
    simulateQ_HasQuery_query, inlineStreams]

/-- The dealer after a change of the local oracles that keeps the coins is the dealer over the
image of the hash. -/
theorem simulateQ_dealerDkg_mapImpl {ι' : Type} {hs' : OracleSpec ι'}
    (φ : QueryImpl (unifSpec + hs') (OracleComp (unifSpec + hs)))
    (hcoins : ∀ {β : Type} (oa : ProbComp β),
      simulateQ φ (liftComp oa (unifSpec + hs')) = liftComp oa (unifSpec + hs))
    (hash : Tsig.Hash C (OracleComp (unifSpec + hs'))) (b : Fin (2 ^ LAYER_HEIGHT)) :
    simulateQ φ (Dkg.dealerDkg hash b) = Dkg.dealerDkg (mapHash (simulateQ φ) hash) b := by
  simp only [Dkg.dealerDkg, simulateQ_bind, simulateQ_pure,
    ThresholdLeanXmss.Reduction.MapMonad.dealerKeyGen_map_monad (simulateQ φ) (simulateQ_pure φ)
      (simulateQ_bind φ) hash (fun x => hcoins x),
    topLeaves_map_monad (simulateQ φ) (simulateQ_pure φ) (simulateQ_bind φ),
    ThresholdLeanXmss.Reduction.MapMonad.bottomTree_map_monad (simulateQ φ) (simulateQ_pure φ)
      (simulateQ_bind φ)]

/-! ## The world as the world with the streams of `real` -/

section Bridge

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (prims : Primitives hs C)

theorem Primitives.localAnswer_eq_streamLocal :
    prims.localAnswer = World.streamLocal prims.fixed prims.real := by
  funext t
  rcases t with n | x | s
  · change unifFwdImpl hs n = simulateQ (Dkg.localAnswer prims.fixed) (liftM ((unifSpec + hs).query
      (.inl n)))
    simp [Dkg.localAnswer]
  · change Dkg.hashAnswer prims.fixed x = simulateQ (Dkg.localAnswer prims.fixed)
      (liftM ((unifSpec + hs).query (.inr x)))
    simp [Dkg.localAnswer]
  · change prims.prgAnswer s = simulateQ (Dkg.localAnswer prims.fixed)
      (prims.real.stream s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)
    rw [prims.stream_eq]
    simp [Primitives.prgAnswer, Dkg.localAnswer, map_eq_bind_pure_comp]
    rfl

theorem Primitives.worldAnswer_eq :
    prims.worldAnswer = (World.streamLocal prims.fixed prims.real + prims.programAnswer) +
      World.streamLocal prims.fixed prims.real := by
  rw [Primitives.worldAnswer, Primitives.localAnswer_eq_streamLocal]

theorem Primitives.fst_map_runWorld {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α) :
    (fun r => r.1) <$> prims.runWorld oa = (simulateQ prims.worldAnswer oa).run' ∅ :=
  fst_map_run_withAddCost _ _ oa ∅

theorem Primitives.accepts_eq (oa : OracleComp (WorldSpec (RoSpec hs C)) Bool)
    (game : OracleComp (unifSpec + hs) Bool)
    (h : (fun r => r.1) <$> prims.runWorld oa = runIn (lazyFrom prims.fixed) game) :
    prims.accepts oa = Dkg.accepts prims.fixed game := by
  simp only [Primitives.accepts, Dkg.accepts, ← h, Functor.map_map]

variable (circuits : Circuits) (settings : Settings) (D : C.Coalition) (runLimit : ℕ)

/-- A computation on the free copy, without its count, is the computation with its streams
answered by `real`, in the lazy model from the table. -/
theorem Primitives.fst_map_runWorld_free {α : Type} (oa : OracleComp (LocalSpec hs C) α) :
    (fun r => r.1) <$> prims.runWorld (free oa) =
      runIn (lazyFrom prims.fixed) (simulateQ (inlineStreams prims.real) oa) := by
  rw [Primitives.fst_map_runWorld, Primitives.worldAnswer_eq, simulateQ_free,
    simulateQ_streamLocal, run'_simulateQ_localAnswer]

variable [Field E] [Algebra Bit E] (K : Constants C E)

/-- The signing game with the real DKG wins in the lazy model from the table as its game wins in
the world. -/
theorem Primitives.accepts_dkgGame (A : Adversary hs C E) :
    Dkg.accepts prims.fixed (dkgGame prims.real circuits settings D runLimit K A) =
      prims.accepts (dkgTsigGame prims.hash circuits settings D runLimit K A.liftStreams) := by
  have h : simulateQ (inlineStreams prims.real)
      (dkgGame prims.hash circuits settings D runLimit K A.liftStreams) =
        dkgGame prims.real circuits settings D runLimit K A := by
    rw [simulateQ_dkgGame_mapImpl _ (simulateQ_inlineStreams_liftComp prims.real), map_prgHash,
      mapImpl_liftStreams]
  refine (prims.accepts_eq _ _ ?_).symm
  rw [Primitives.fst_map_runWorld, Primitives.worldAnswer_eq]
  exact run'_streamLocal_gameRun prims.fixed prims.real prims.programAnswer _ circuits settings D
    runLimit _ _ _ _ _ h

/-- The game of the trees flags in the lazy model from the table as its game flags in the
world. -/
theorem Primitives.accepts_dkgTreeGame (A : Adversary hs C E) :
    Dkg.accepts prims.fixed (dkgTreeGame prims.real circuits settings D runLimit K A) =
      prims.accepts (World.dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) := by
  have h : simulateQ (inlineStreams prims.real)
      (dkgTreeGame prims.hash circuits settings D runLimit K A.liftStreams) =
        dkgTreeGame prims.real circuits settings D runLimit K A := by
    rw [simulateQ_dkgTreeGame_mapImpl _ (simulateQ_inlineStreams_liftComp prims.real),
      map_prgHash, mapImpl_liftStreams]
  refine (prims.accepts_eq _ _ ?_).symm
  rw [Primitives.fst_map_runWorld, Primitives.worldAnswer_eq]
  exact run'_streamLocal_gameRun prims.fixed prims.real prims.programAnswer _ circuits settings D
    runLimit _ _ _ _ _ h

/-- The outputs of the honest run in the world are the honest outputs of the claim. -/
theorem Primitives.fst_map_runWorld_honestDkg (b : Fin (2 ^ LAYER_HEIGHT)) :
    (fun r => r.1) <$> prims.runWorld (World.honestDkg prims.hash circuits settings runLimit K b) =
      honestOutputs (E := E) K circuits settings runLimit prims.real prims.fixed b := by
  rw [Primitives.fst_map_runWorld, Primitives.worldAnswer_eq, World.honestDkg,
    simulateQ_honestRun, through_worldRoles, ← simulateQ_honestRun, simulateQ_streamLocal]
  rw [show honestRun publicRoles prims.hash circuits settings runLimit
      (treeProgram prims.hash K circuits settings) b =
    honestDkgWith (E := E) prims.hash circuits settings runLimit
      (treeProgram prims.hash K circuits settings) b from rfl,
    simulateQ_honestDkgWith_mapImpl (inlineStreams prims.real) prims.hash circuits settings
      runLimit _ _ (mapParty_treeProgram (inlineStreams prims.real) prims.hash K
        (simulateQ_inlineStreams_liftComp prims.real) circuits settings)
      (simulateQ_inlineStreams_liftComp prims.real),
    map_prgHash, run'_simulateQ_localAnswer]
  rfl

omit [Field E] [Algebra Bit E] in
/-- The outputs of the dealer in the world are the dealer outputs of the claim. -/
theorem Primitives.fst_map_runWorld_dealerDkg (b : Fin (2 ^ LAYER_HEIGHT)) :
    (fun r => r.1) <$> prims.runWorld (World.dealerDkg prims.hash b) =
      dealerOutputs prims.real prims.fixed b := by
  rw [World.dealerDkg, Primitives.fst_map_runWorld_free,
    simulateQ_dealerDkg_mapImpl _ (simulateQ_inlineStreams_liftComp prims.real)]
  change runIn _ (Dkg.dealerDkg ((prims.hash).map (simulateQ (inlineStreams prims.real))).toHash
    b) = _
  rw [map_prgHash]
  rfl

end Bridge

/-! ## The budgets -/

section Budgets

/-- A query bound through a renaming of the queries.
`himpl` says that each renamed query is one query of the target. -/
theorem isQueryBound_simulateQ_iff {κ κ' B α : Type} {spec : OracleSpec κ}
    {spec' : OracleSpec κ'} (impl : QueryImpl spec (OracleComp spec')) (e : κ → κ')
    (canQuery : κ' → B → Prop) (cost : κ' → B → B)
    (himpl : ∀ (t : κ) {β : Type} (k : spec.Range t → OracleComp spec' β) (b : B),
      IsQueryBound (impl t >>= k) b canQuery cost ↔
        canQuery (e t) b ∧ ∀ u, IsQueryBound (k u) (cost (e t) b) canQuery cost)
    (oa : OracleComp spec α) (b : B) :
    IsQueryBound (simulateQ impl oa) b canQuery cost ↔
      IsQueryBound oa b (fun t => canQuery (e t)) (fun t => cost (e t)) := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => simp
  | query_bind t k ih =>
      rw [simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, liftM, monadLift_self]
      rw [himpl, isQueryBound_query_bind_iff]
      simp only [ih]
      exact Iff.rfl

theorem isQueryBoundP_liftStreams_iff {α : Type} (oa : OracleComp (unifSpec + hs) α) (n : ℕ) :
    IsQueryBoundP (liftStreams (C := C) oa) (IsNetHash (RoSpec hs C)) n ↔
      IsQueryBoundP oa (IsNetHash hs) n := by
  refine (isQueryBound_simulateQ_iff _ (fun t => match t with
    | .inl k => (.inl k : (LocalSpec hs C).Domain) | .inr x => .inr (.inl x)) _ _ ?_ oa n).trans ?_
  · intro t β k b
    rcases t with _ | _ <;> exact isQueryBound_query_bind_iff _ _ _ _ _
  · refine Iff.of_eq (congrArg₂ (fun f g => IsQueryBound oa n f g) ?_ ?_) <;>
      funext t <;> rcases t with _ | _ <;> rfl

theorem isQueryBound_forge_liftStreams_iff (A : Adversary hs C E) (out : Tsig.PublicOutput)
    (canQuery : ((LocalSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain → ℕ →
      Prop)
    (cost : ((LocalSpec hs C) + (Tsig.OperatorSpec C + StateSpec A.net.State)).Domain → ℕ → ℕ)
    (n : ℕ) :
    IsQueryBound (A.liftStreams.forge out) n canQuery cost ↔
      IsQueryBound (A.forge out) n
        (fun t => canQuery (match t with
          | .inl (.inl k) => .inl (.inl k) | .inl (.inr x) => .inl (.inr (.inl x))
          | .inr t => .inr t))
        (fun t => cost (match t with
          | .inl (.inl k) => .inl (.inl k) | .inl (.inr x) => .inl (.inr (.inl x))
          | .inr t => .inr t)) := by
  refine isQueryBound_simulateQ_iff _ _ _ _ ?_ (A.forge out) n
  intro t β k b
  rcases t with (_ | _) | _ <;> exact isQueryBound_query_bind_iff _ _ _ _ _

variable (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The joint budget of an adversary in the world with `PRG` is its joint budget in the claims. -/
theorem jointBounded_liftStreams_iff (A : Adversary hs C E) (q : ℕ) :
    JointBounded circuits settings runLimit A.liftStreams q ↔
      JointBounded circuits settings runLimit A q := by
  have hf : ∀ out forge, IsQueryBoundP (A.liftStreams.forge out)
      (IsForgeCharged (RoSpec hs C) C A.liftStreams.net.State) forge ↔
        IsQueryBoundP (A.forge out) (IsForgeCharged hs C A.net.State) forge := fun out forge => by
    refine (isQueryBound_forge_liftStreams_iff A out _ _ forge).trans
      (Iff.of_eq (congrArg₂ (fun f g => IsQueryBound (A.forge out) forge f g) ?_ ?_)) <;>
      funext t <;> rcases t with (_ | _) | ((_ | _ | _ | _) | _) <;> rfl
  simp only [JointBounded, Adversary.liftStreams, isQueryBoundP_liftStreams_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun out => hf out _

/-- The hash budget of an adversary in the world with `PRG` is its hash budget in the claims. -/
theorem hashBounded_liftStreams_iff (A : Adversary hs C E) (q : ℕ) :
    HashBounded circuits settings runLimit A.liftStreams q ↔
      HashBounded circuits settings runLimit A q := by
  have hf : ∀ out forge, IsQueryBoundP (A.liftStreams.forge out)
      (IsForgeHash (RoSpec hs C) C A.liftStreams.net.State) forge ↔
        IsQueryBoundP (A.forge out) (IsForgeHash hs C A.net.State) forge := fun out forge => by
    refine (isQueryBound_forge_liftStreams_iff A out _ _ forge).trans
      (Iff.of_eq (congrArg₂ (fun f g => IsQueryBound (A.forge out) forge f g) ?_ ?_)) <;>
      funext t <;> rcases t with (_ | _) | (_ | _) <;> rfl
  simp only [HashBounded, Adversary.liftStreams, isQueryBoundP_liftStreams_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun out => hf out _

/-- The hash budget of the world with `PRG` is the hash budget of the claims. -/
theorem dkgTsigHashBounded_liftStreams_iff (A : Adversary hs C E) (q : ℕ) :
    DkgTsigHashBounded circuits settings runLimit A.liftStreams q ↔
      HashBounded circuits settings runLimit A q := by
  rw [dkgTsigHashBounded_iff_hashBounded, hashBounded_liftStreams_iff]

end Budgets

end ThresholdLeanXmss.Dkg
