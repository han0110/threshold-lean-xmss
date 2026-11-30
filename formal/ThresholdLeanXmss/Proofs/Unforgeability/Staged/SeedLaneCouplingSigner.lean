module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneCouplingSim
public import EthLib.Cryptography.Proofs.Xmss.MapMonad
public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.SeedLaneMatchRun

/-!
# Proofs: the signer of the simulator reads no seed

Two facts about the eager signer, for any hash.

- A map of monads that keeps `pure` and `bind` sends the signer over `H` to the signer over the
  image of `H`. So a simulated signer is the signer over the simulated hash.
- With a hash whose derivations ignore the seeds, the signer of another key with the same
  derivations gives the same run. Only the seeds in the answers of `opening` and `tree` change.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LeanXmssStaged

open EthLib EthLib.Cryptography EthLib.Cryptography.Xmss

open OracleComp OracleSpec
open EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.Hash.Keccak (Lanes4)

-- Unfolding the tree height would build the whole tree when a term is checked.
attribute [local irreducible] LAYER_HEIGHT

/-! ## Maps of monads -/

section Map

variable {m m' : Type → Type} [Monad m] [Monad m'] [LawfulMonad m] [LawfulMonad m']
  (φ : ∀ {β : Type}, m β → m' β)
  (map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b)
  (map_bind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun b => φ (f b))
  (H : Array UInt64 → m Lanes4)

include map_pure map_bind

omit [LawfulMonad m] [LawfulMonad m'] map_bind in
theorem prf_map_monad (key : IdealKey) :
    (fun publicParam a suffix => φ (key.prf H publicParam a suffix)) =
      key.prf (fun x => φ (H x)) := by
  funext publicParam a suffix
  cases a <;> simp [IdealKey.prf, map_pure]

theorem search_map_monad (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    φ (search H st leafIndex message) = search (fun x => φ (H x)) st leafIndex message := by
  simp only [search, map_bind, randomizerBase_map_monad φ map_pure map_bind,
    findCodeword_map_monad φ map_pure map_bind, prf_map_monad φ map_pure]

omit [LawfulMonad m] [LawfulMonad m'] in
theorem chainEnds_map_monad (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    φ (chainEnds H publicParam (key.prf H) layer e) =
      chainEnds (fun x => φ (H x)) publicParam (key.prf fun x => φ (H x)) layer e := by
  simp only [chainEnds, map_bind, chainStarts_map_monad φ map_pure map_bind,
    HashSig.ofFnInOrder_map_monad φ map_pure map_bind, chain_map_monad φ map_pure map_bind,
    prf_map_monad φ map_pure]

theorem signFrom_map_monad (st : StateA) (leafIndex : LeafIndex) (found : Option Found) :
    φ (signFrom H st leafIndex found) = signFrom (fun x => φ (H x)) st leafIndex found := by
  rcases found with _ | ⟨randomizer, x⟩
  · exact map_pure _
  · simp only [signFrom, map_bind, chainStarts_map_monad φ map_pure map_bind,
      HashSig.ofFnInOrder_map_monad φ map_pure map_bind, chain_map_monad φ map_pure map_bind,
      fetchTreeWith_map_monad φ map_pure map_bind, prf_map_monad φ map_pure]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun t => ?_
    split <;> exact map_pure _

theorem bindWith_map_monad (st : StateE) (leafIndex : LeafIndex) (message : Message) :
    φ (st.bindWith (search H) leafIndex message) =
      st.bindWith (search fun x => φ (H x)) leafIndex message := by
  unfold StateE.bindWith
  split
  · exact map_pure _
  · simp only [map_bind, map_pure, search_map_monad φ map_pure map_bind]

/-- **The eager signer over `H`, mapped, is the eager signer over the image of `H`.** -/
theorem answerEager_map_monad (st : StateE) (request : RequestA) :
    φ (answerEager H st request) = answerEager (fun x => φ (H x)) st request := by
  cases request with
  | tree b =>
      simp only [answerEager, answerEagerWith, answerA, map_bind, map_pure,
        fetchTreeWith_map_monad φ map_pure map_bind, prf_map_monad φ map_pure, bind_assoc]
      refine bind_congr fun t => ?_
      split
      · simp only [map_pure, pure_bind]
      · simp only [map_bind, map_pure, pure_bind, bind_assoc,
          HashSig.ofFnInOrder_map_monad φ map_pure map_bind,
          chainEnds_map_monad φ map_pure map_bind]
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact map_pure _
      · simp only [map_bind, map_pure, bindWith_map_monad φ map_pure map_bind]
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split <;> exact map_pure _
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact map_pure _
      · simp only [map_bind, map_pure, bindWith_map_monad φ map_pure map_bind,
          signFrom_map_monad φ map_pure map_bind]

end Map

/-- The simulated eager signer is the eager signer over the simulated hash. -/
theorem simulateQ_answerEager {σ : Type} {n : Type → Type} [Monad n] [LawfulMonad n]
    (impl : QueryImpl XmssSecurity.HashSpec (StateT σ n)) (st : StateE) (request : RequestA) :
    simulateQ impl (answerEager Unforgeability.H st request) =
      answerEager (fun x => simulateQ impl (Unforgeability.H x)) st request :=
  answerEager_map_monad (fun oa => simulateQ impl oa) (fun b => simulateQ_pure impl b)
    (fun x f => simulateQ_bind impl x f) Unforgeability.H st request

/-! ## Another key with the same derivations -/

/-- The answer with the seeds of `key` in a successful `opening` or `tree`. -/
def withSeeds (key : IdealKey) : RequestA → Option AnswerA → Option AnswerA
  | .opening _ _, some (.opening e _) => some (.opening e (key.seed .bottom e))
  | .tree b, some (.tree d) => some (.tree { d with topSeed := key.seed .top (UInt32.ofNat b.val) })
  | _, reply => reply

/-- The state with another key. -/
def StateE.withKey (st : StateE) (key : IdealKey) : StateE :=
  { st with toStateA := { st.toStateA with key } }

section Key

variable {n : Type → Type} [Monad n] [LawfulMonad n] (Hn : Array UInt64 → n Lanes4)

omit [LawfulMonad n] in
theorem search_withKey (st : StateA) (key : IdealKey) (hprf : key.prf Hn = st.key.prf Hn)
    (hparam : key.publicParam = st.key.publicParam) (leafIndex : LeafIndex) (message : Message) :
    search Hn { st with key } leafIndex message = search Hn st leafIndex message := by
  simp only [search, hprf, hparam]

/-- **The eager signer of another key with the same derivations gives the same run.**

Only the seeds in the answers of `opening` and `tree` change. -/
theorem answerEager_withKey (st : StateE) (key : IdealKey) (hprf : key.prf Hn = st.key.prf Hn)
    (hparam : key.publicParam = st.key.publicParam) (request : RequestA) :
    answerEager Hn (st.withKey key) request =
      (fun r => (withSeeds key request r.1, r.2.withKey key)) <$> answerEager Hn st request := by
  cases request with
  | tree b =>
      simp only [answerEager, answerEagerWith, answerA, StateE.withKey, hprf, hparam, map_bind,
        bind_assoc]
      refine bind_congr fun t => ?_
      split <;> simp [withSeeds]
  | opening leafIndex message =>
      by_cases hr : (st.bound leafIndex).any (· != message) = true
      · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, hr, withSeeds]
      · by_cases hb : st.bound leafIndex = some message
        · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, withSeeds,
            StateE.bindWith, hb]
        · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, hr, withSeeds,
            StateE.bindWith, hb, search_withKey Hn _ key hprf hparam, StateA.bind]
  | find leafIndex message =>
      by_cases hb : st.bound leafIndex = some message <;>
        simp [answerEager, answerEagerWith, StateE.withKey, withSeeds, hb]
  | sign leafIndex message =>
      by_cases hr : (st.bound leafIndex).any (· != message) = true
      · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, hr, withSeeds]
      · by_cases hb : st.bound leafIndex = some message
        · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, withSeeds,
            StateE.bindWith, hb, signFrom, hprf]
        · simp [answerEager, answerEagerWith, StateE.withKey, StateA.refuses, hr, withSeeds,
            StateE.bindWith, hb, search_withKey Hn _ key hprf hparam, StateA.bind, signFrom, hprf]

end Key

/-! ## The signer of the simulator -/

/-- A base input fixes its key and its seed. -/
theorem BaseKey.input_inj {k k' : BaseKey} {seed seed' : Digest}
    (h : k.input seed = k'.input seed') : k = k' ∧ seed = seed' := by
  obtain ⟨p, l, e, suffix⟩ := k
  obtain ⟨p', l', e', suffix'⟩ := k'
  obtain ⟨hp, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
  cases haddress
  cases seed
  cases seed'
  simp only [Hash.Keccak.Lanes2.toArray] at hpayload
  obtain ⟨hprefix, hsuffix⟩ := Array.append_inj hpayload rfl
  simp only [List.toArray, Array.mk.injEq, List.cons.injEq, and_true] at hprefix
  obtain ⟨rfl, rfl⟩ := hprefix
  subst hp hsuffix
  exact ⟨rfl, rfl⟩

/-- The hash of the signer in the simulator reads a base input from the private table, with no
seed. -/
theorem signerImpl_input (k : BaseKey) (seed : Digest) :
    signerImpl (k.input seed) = derivedHash k := by
  have h : ∃ (k' : BaseKey) (seed' : Digest), k.input seed = k'.input seed' := ⟨k, seed, rfl⟩
  unfold signerImpl
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨seed', hseed'⟩ := Classical.choose_spec h
  rw [← (BaseKey.input_inj hseed').1]

/-- The hash of the signer in the simulator, as a hash of lanes. -/
abbrev signerHash (x : Array UInt64) : SimM SimHash Lanes4 :=
  simulateQ signerImpl (Unforgeability.H x)

/-- Two keys with the same public parameter and chain starts have the same derivations over the
hash of the simulator. -/
theorem prf_signerHash (key key' : IdealKey) (hstart : key'.start = key.start)
    (hparam : key'.publicParam = key.publicParam) :
    key'.prf signerHash = key.prf signerHash := by
  funext publicParam a suffix
  cases a with
  | rnd layer e =>
      have hx : ∀ seed : Digest, signerHash (thInput publicParam (.rnd layer e)
          (seed.toArray ++ suffix)) =
            HashSig.ofOutputLanes <$> derivedHash (publicParam, layer, e, suffix) := by
        intro seed
        have := signerImpl_input (publicParam, layer, e, suffix) seed
        simp only [BaseKey.input, baseInput] at this
        simp [signerHash, Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes,
          HashSig.oracleHash, this]
      simp only [IdealKey.prf, hx]
  | _ => simp [IdealKey.prf, hstart, hparam]

/-- **The signer of the simulator reads no seed.**

With another key of the same public parameter and chain starts, it makes the same run. Only the
seeds in the answers of `opening` and `tree` change. -/
theorem simulateQ_signerImpl_withKey (st : StateE) (key : IdealKey)
    (hstart : key.start = st.key.start)
    (hparam : key.publicParam = st.key.publicParam) (request : RequestA) :
    simulateQ signerImpl (answerEager Unforgeability.H (st.withKey key) request) =
      (fun r => (withSeeds key request r.1, r.2.withKey key)) <$>
        simulateQ signerImpl (answerEager Unforgeability.H st request) := by
  rw [simulateQ_answerEager, simulateQ_answerEager]
  exact answerEager_withKey signerHash st key (prf_signerHash st.key key hstart hparam) hparam
    request

/-! ## The honest calls name only the seeds of the key -/

section Genuine

open EthLib.Cryptography.HashSig (HashInput)
open EthLib.Cryptography.Hash.Keccak (lanesBytes)

/-- At a base address, the payload starts with the seed of the key. -/
def GenuinePayload (key : IdealKey) (address : Address) (payload : Array UInt64) : Prop :=
  ∀ layer e, address = .rnd layer e → ∃ suffix, payload = (key.seed layer e).toArray ++ suffix

variable (p : IdealKey → HashInput → Prop) [∀ key, DecidablePred (p key)]
  (hp : ∀ key publicParam address payload, GenuinePayload key address payload →
    ¬ p key (lanesBytes (thInput publicParam address payload)))
include hp

theorem genuineCalls_H_thInput (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) (hside : GenuinePayload key address payload) :
    IsQueryBoundP (Unforgeability.H (thInput publicParam address payload) :
      OracleComp XmssSecurity.HashSpec Lanes4) (p key) 0 := by
  simp [Unforgeability.H, Unforgeability.queryH, HashSig.queryLanes, HashSig.oracleHash,
    hp key publicParam address payload hside]

theorem genuineCalls_th (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (payload : Array UInt64) (hside : GenuinePayload key address payload) :
    IsQueryBoundP (th Unforgeability.H publicParam address payload :
      OracleComp XmssSecurity.HashSpec Digest) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_H_thInput p hp _ _ _ _ hside) fun _ =>
    isQueryBoundP_pure _ _ _

theorem genuineCalls_prf (key : IdealKey) (publicParam : PublicParam) (address : Address)
    (suffix : Array UInt64) :
    IsQueryBoundP (key.prf Unforgeability.H publicParam address suffix :
      OracleComp XmssSecurity.HashSpec Lanes4) (p key) 0 := by
  cases address <;> simp only [IdealKey.prf, isQueryBoundP_pure]
  exact genuineCalls_H_thInput p hp _ _ _ _ fun _ _ h => by cases h; exact ⟨suffix, rfl⟩

theorem genuineCalls_chainStarts (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainStarts publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
    genuineCalls_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem genuineCalls_chain (key : IdealKey) (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (i : Fin V)
    (start steps : ℕ) (h : start + steps < CHAIN_LENGTH) (value : Digest) :
    IsQueryBoundP (chain Unforgeability.H publicParam layer e i start steps h value :
      OracleComp XmssSecurity.HashSpec Digest) (p key) 0 :=
  chain_isQueryBoundP_zero _
    (fun _ _ => genuineCalls_th p hp _ _ _ _ (by intro _ _ h; cases h)) _ _ _ _

theorem genuineCalls_otsPublicLeaf (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (otsPublicLeaf Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec Digest) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_chainStarts p hp key publicParam layer e) fun _ =>
    isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
      genuineCalls_chain p hp _ _ _ _ _ _ _ _ _) fun _ =>
        genuineCalls_th p hp _ _ _ _ (by intro _ _ h; cases h)

theorem genuineCalls_build (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (level j : ℕ) :
    IsQueryBoundP (build Unforgeability.H publicParam (key.prf Unforgeability.H) layer level j :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  merkleBuild_isQueryBoundP_zero _ _ (fun _ => genuineCalls_otsPublicLeaf p hp key _ _ _)
    (fun _ _ _ => genuineCalls_th p hp _ _ _ _ (by intro _ _ h; cases h)) ⟨level, j⟩

theorem genuineCalls_keyGenFrom (key : IdealKey) (s : Seed) :
    IsQueryBoundP (Internal.keyGenFrom Unforgeability.H (key.prf Unforgeability.H) s :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _ (genuineCalls_prf p hp _ _ _ _)
    fun _ => isQueryBoundP_pure _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (genuineCalls_build p hp key _ _ _ _) fun _ =>
        isQueryBoundP_pure _ _ _

theorem genuineCalls_chainEnds (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) :
    IsQueryBoundP (chainEnds Unforgeability.H publicParam (key.prf Unforgeability.H) layer e :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_chainStarts p hp key publicParam layer e) fun _ =>
    ofFnInOrder_isQueryBoundP_zero _ _ fun _ => genuineCalls_chain p hp _ _ _ _ _ _ _ _ _

theorem genuineCalls_findCodeword (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32)
    (msg : Array UInt64) (base : Randomizer) (c fuel : ℕ) :
    IsQueryBoundP (Internal.findCodeword Unforgeability.H publicParam layer e msg base c fuel :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 := by
  unfold Internal.findCodeword
  refine findFirst_isQueryBoundP_zero _ _ (fun rho => ?_) _ _
  have happend : thInput publicParam (.msg layer e) msg ++ rho.toArray =
      thInput publicParam (.msg layer e) (msg ++ rho.toArray) := by
    simp [thInput, Array.append_assoc]
  simp only [hashTrials, isQueryBoundP_map_iff, happend]
  exact isQueryBoundP_bind_zero _ _
    (genuineCalls_H_thInput p hp key _ _ _ (by intro _ _ h; cases h)) fun _ =>
    isQueryBoundP_pure _ _ _

theorem genuineCalls_randomizerBase (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (randomizerBase publicParam (key.prf Unforgeability.H) layer e msg :
      OracleComp XmssSecurity.HashSpec _) (p key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_prf p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem genuineCalls_otsSignTrials (key : IdealKey) (publicParam : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) :
    IsQueryBoundP (Internal.otsSignTrials Unforgeability.H publicParam (key.prf Unforgeability.H)
      layer e msg (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _)
      (p key) 0 := by
  unfold Internal.otsSignTrials
  refine isQueryBoundP_bind_zero _ _ (genuineCalls_randomizerBase p hp key _ _ _ _) fun _ =>
    isQueryBoundP_bind_zero _ _ (genuineCalls_findCodeword p hp _ _ _ _ _ _ _ _) fun r => ?_
  rcases r with _ | ⟨rho, x⟩
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind_zero _ _ (genuineCalls_chainStarts p hp key _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        genuineCalls_chain p hp _ _ _ _ _ _ _ _ _) fun _ => isQueryBoundP_pure _ _ _

theorem genuineCalls_fetchTreeWith (key : IdealKey) (sk : SecretKey) (b : ℕ) :
    IsQueryBoundP (Internal.fetchTreeWith Unforgeability.H (key.prf Unforgeability.H) sk b
      (hashTrials Unforgeability.H) : OracleComp XmssSecurity.HashSpec _) (p key) 0 := by
  unfold Internal.fetchTreeWith
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
    unfold Internal.cacheTreeWith Internal.signRootWith
    refine isQueryBoundP_bind_zero _ _ (genuineCalls_build p hp key _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (genuineCalls_otsSignTrials p hp key _ _ _ _) fun r => ?_) fun _ =>
          isQueryBoundP_pure _ _ _
    rcases r with _ | ⟨rho, y⟩ <;> exact isQueryBoundP_pure _ _ _

theorem genuineCalls_search (st : StateA) (leafIndex : LeafIndex) (message : Message) :
    IsQueryBoundP (search Unforgeability.H st leafIndex message :
      OracleComp XmssSecurity.HashSpec _) (p st.key) 0 :=
  isQueryBoundP_bind_zero _ _ (genuineCalls_randomizerBase p hp _ _ _ _ _) fun _ =>
    genuineCalls_findCodeword p hp _ _ _ _ _ _ _ _

theorem genuineCalls_signFrom (st : StateA) (leafIndex : LeafIndex) (found : Option Found) :
    IsQueryBoundP (signFrom Unforgeability.H st leafIndex found :
      OracleComp XmssSecurity.HashSpec _) (p st.key) 0 := by
  rcases found with _ | ⟨randomizer, x⟩
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_zero _ _ (genuineCalls_chainStarts p hp _ _ _ _) fun _ =>
      isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
        genuineCalls_chain p hp _ _ _ _ _ _ _ _ _) fun _ =>
          isQueryBoundP_bind_zero _ _ (genuineCalls_fetchTreeWith p hp _ _ _) fun t => ?_
    rcases t with ⟨t, secretKey⟩
    dsimp only
    split <;> exact isQueryBoundP_pure _ _ _

/-- **The eager signer calls a base input only with the seed of its key, and no commitment input,
when `p` holds only there.** -/
theorem genuineCalls_answerEager (st : StateE) (request : RequestA) :
    IsQueryBoundP (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _) (p st.key) 0 := by
  cases request with
  | tree b =>
      refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
      refine isQueryBoundP_bind_zero _ _ (genuineCalls_fetchTreeWith p hp _ _ _) fun t => ?_
      rcases t with ⟨t, secretKey⟩
      dsimp only
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _ (ofFnInOrder_isQueryBoundP_zero _ _ fun _ =>
          genuineCalls_chainEnds p hp _ _ _ _) fun _ => isQueryBoundP_pure _ _ _
  | opening leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
        simp only [StateE.bindWith]
        split
        · exact isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_bind_zero _ _ (genuineCalls_search p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
  | find leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split <;> exact isQueryBoundP_pure _ _ _
  | sign leafIndex message =>
      simp only [answerEager, answerEagerWith]
      split
      · exact isQueryBoundP_pure _ _ _
      · simp only [StateE.bindWith]
        split
        · simp only [pure_bind]
          exact isQueryBoundP_bind_zero _ _ (genuineCalls_signFrom p hp _ _ _) fun _ =>
            isQueryBoundP_pure _ _ _
        · simp only [bind_assoc, pure_bind]
          exact isQueryBoundP_bind_zero _ _ (genuineCalls_search p hp _ _ _) fun _ =>
            isQueryBoundP_bind_zero _ _ (genuineCalls_signFrom p hp _ _ _) fun _ =>
              isQueryBoundP_pure _ _ _

end Genuine

open EthLib.Cryptography.HashSig (HashInput) in
/-- A commitment input, or a base input with another seed than the seed of the key. -/
def StrayInput (key : IdealKey) (x : HashInput) : Prop :=
  (∃ (publicParam : PublicParam) (e : UInt32) (seed : Digest),
      x = commitmentInput publicParam e seed) ∨
    ∃ (k : BaseKey) (seed : Digest), x = k.input seed ∧ seed ≠ key.seed k.2.1 k.2.2.1

open Classical in
/-- **The eager signer calls no commitment input, and a base input only with the seed of its
key.** -/
theorem noStray_answerEager (st : StateE) (request : RequestA) :
    IsQueryBoundP (answerEager Unforgeability.H st request :
      OracleComp XmssSecurity.HashSpec _) (StrayInput st.key) 0 := by
  refine genuineCalls_answerEager StrayInput ?_ st request
  rintro key publicParam address payload hside (⟨p, e, seed, h⟩ | ⟨k, seed, h, hne⟩)
  · exact commitmentInput_ne_thInput p publicParam e seed address payload h.symm
  · obtain ⟨p', l, e, suffix⟩ := k
    obtain ⟨-, haddress, hpayload⟩ := thInput_inj (Hash.Keccak.lanesBytes_injective h)
    obtain ⟨suffix', hsuffix⟩ := hside l e haddress
    subst haddress
    have hsize : (key.seed l e).toArray.size = seed.toArray.size := by
      simp [Hash.Keccak.Lanes2.toArray]
    obtain ⟨hseed, -⟩ := Array.append_inj (hsuffix.symm.trans hpayload) hsize
    refine hne ?_
    cases hs : key.seed l e
    cases seed
    rw [hs] at hseed
    simpa [Hash.Keccak.Lanes2.toArray] using hseed.symm

end LeanXmssStaged
