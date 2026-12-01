module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Programs
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation
public import ThresholdLeanXmssDkg.Proofs.World.Prg
public import ThresholdLeanXmssDkg.Proofs.ReductionCost

/-!
# The cost clauses of the security preservation of the DKG

The forger of the world on bytes and of the world with the typed setup oracle keeps the joint
budget `q + dkgOverhead` of hash calls and round-2 requests, and the hash budget
`q + dkgOverhead`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open EthLib.Cryptography.Hash.Keccak (digestEquiv)
open PFunctor.FreeM (costWith cost)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The classes of the charged calls -/

/-- The hash calls of an emulated operator that its world forwards, from the forwarded hash
inputs `F`. -/
def honestClass (F : ι → Prop) : (unifSpec + StreamWorld hs C).Domain → Prop
  | .inr (.inl x) => F x
  | _ => False

instance (F : ι → Prop) [DecidablePred F] : DecidablePred (honestClass (hs := hs) (C := C) F) := by
  rintro (_ | _ | _) <;> simp only [honestClass] <;> infer_instance

/-- A hash call of the adversary in the world of the forger. -/
def advClass : (unifSpec + StreamWorld hs C).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

instance : DecidablePred (advClass (hs := hs) (C := C)) := by
  rintro (_ | _ | _) <;> simp only [advClass] <;> infer_instance

/-- The local calls of a world from the forwarded hash inputs `F`. -/
def localClass (F : ι → Prop) : (unifSpec + hs).Domain → Prop
  | .inr x => F x
  | _ => False

instance (F : ι → Prop) [DecidablePred F] : DecidablePred (localClass (hs := hs) F) := by
  rintro (_ | _) <;> simp only [localClass] <;> infer_instance

theorem honestCharge_eq (F : ι → Prop) [DecidablePred F] :
    honestCharge hs C (fun x => if F x then 1 else 0) = indicator (honestClass F) := by
  funext t
  rcases t with _ | _ | _ <;> simp [honestCharge, honestClass, indicator]

theorem advCharge_eq : advCharge hs C = indicator (advClass (hs := hs) (C := C)) := by
  funext t
  rcases t with _ | _ | _ <;> simp [advCharge, advClass, indicator]

/-- The joint charge of a request, one for a round-2 request. -/
def jointRequest : Tsig.Request C → ℕ
  | .round2 .. => 1
  | _ => 0

theorem requestCharge_jointRequest : RequestCharge (jointRequest (C := C)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem requestCharge_zero : RequestCharge (fun _ : Tsig.Request C => 0) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem forgerCharge_jointRequest :
    (fun t => (forgerCharge (jointRequest (C := C)) t : ℕ∞)) =
      fun t => ((if IsAdversaryCharged HashSpec C t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  rcases t with (_ | _) | (_ | _ | _ | _) <;>
    simp [forgerCharge, setupCharge, jointRequest, IsAdversaryCharged]

theorem forgerCharge_zero :
    (fun t => (forgerCharge (fun _ : Tsig.Request C => 0) t : ℕ∞)) =
      fun t => ((if Tsig.IsAdversaryHash HashSpec C t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  rcases t with (_ | _) | _ <;> simp [forgerCharge, setupCharge, Tsig.IsAdversaryHash]

theorem forgeCharge_jointRequest {σ : Type} :
    (fun t => (forgeCharge (hs := hs) (σ := σ) (jointRequest (C := C)) t : ℕ∞)) =
      fun t => ((if IsForgeCharged hs C σ t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  rcases t with (_ | _) | ((_ | _ | _ | _) | _) <;>
    simp [forgeCharge, jointRequest, IsForgeCharged]

theorem forgeCharge_zero {σ : Type} :
    (fun t => (forgeCharge (hs := hs) (σ := σ) (fun _ : Tsig.Request C => 0) t : ℕ∞)) =
      fun t => ((if IsForgeHash hs C σ t then 1 else 0 : ℕ) : ℕ∞) := by
  funext t
  rcases t with (_ | _) | (_ | _) <;> simp [forgeCharge, IsForgeHash]

/-! ## The calls through the stream oracle -/

/-- A local call as a call in the world with the stream oracle. -/
def streamDomain : (unifSpec + hs).Domain → (unifSpec + StreamWorld hs C).Domain
  | .inl k => .inl k
  | .inr x => .inr (.inl x)

theorem isQueryBoundP_liftStreams_class {P : (unifSpec + StreamWorld hs C).Domain → Prop}
    [DecidablePred P] {α : Type} (oa : OracleComp (unifSpec + hs) α) (n : ℕ)
    (Q : (unifSpec + hs).Domain → Prop) [DecidablePred Q]
    (hPQ : ∀ t, P (streamDomain (hs := hs) (C := C) t) ↔ Q t)
    (h : IsQueryBoundP oa Q n) : IsQueryBoundP (liftStreams (C := C) oa) P n := by
  refine (isQueryBound_simulateQ_iff _ (streamDomain (hs := hs) (C := C)) _ _ ?_ oa n).2 ?_
  · intro t β k b
    rcases t with _ | _ <;> exact isQueryBound_query_bind_iff _ _ _ _ _
  · exact (isQueryBoundP_congr_pred (p := fun t => P (streamDomain (hs := hs) (C := C) t)) hPQ).2 h

theorem honestClass_streamDomain (F : ι → Prop) (t : (unifSpec + hs).Domain) :
    honestClass (C := C) F (streamDomain t) ↔ localClass F t := by
  rcases t with _ | _ <;> exact Iff.rfl

/-- The hash calls of the emulated operators keep the classes of the hash calls of the world. -/
theorem hashCost_hiddenHash (F : ι → Prop) [DecidablePred F]
    (real : Hash C (OracleComp (unifSpec + hs))) (D : C.Coalition)
    (hreal : HashCost (localClass F) real) : HashCost (honestClass F) (hiddenHash real D) := by
  have L := fun {α : Type} (oa : OracleComp (unifSpec + hs) α) (n : ℕ)
    (h : IsQueryBoundP oa (localClass F) n) =>
      isQueryBoundP_liftStreams_class (C := C) (P := honestClass F) oa n (localClass F)
        (honestClass_streamDomain F) h
  refine ⟨fun x => L _ _ (hreal.lanes x), fun seed x => L _ _ (hreal.prf seed x),
    fun _ _ _ _ => L _ _ (hreal.commit _ _ _ _), fun _ _ _ => L _ _ (hreal.derive _ _ _),
    fun _ _ => L _ _ (hreal.sharedKeys _ _), fun _ => L _ _ (hreal.copy _),
    fun _ => L _ _ (hreal.history _), fun _ _ => L _ _ (hreal.digest _ _),
    fun _ _ _ => L _ _ (hreal.coinKey _ _ _), fun _ _ => L _ _ (hreal.expand _ _),
    fun _ => L _ _ (hreal.voteSeed _), fun _ _ => L _ _ (hreal.voteTop _ _),
    fun _ _ => L _ _ (hreal.voteBottom _ _), fun name key ρ idx position => ?_,
    fun n h => h.elim⟩
  simp only [hiddenHash]
  split
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
  · exact L _ _ (hreal.stream _ _ _ _ _)

/-! ## The costs of the steps of the worlds -/

theorem forwardCall_cost (t : SetupSpec.Domain) :
    SCost (forwardCall (C := C) t) (fun _ => 0) (setupCharge t) :=
  StCost.lift ((cost_query_le (spec := SetupSpec) t).trans le_rfl)

/-- A hash input of the world with the typed setup oracle that the forger forwards, a byte
input. -/
def typedForwarded : (DkgSpec C).Domain → Prop
  | .inl _ => True
  | .inr _ => False

instance : DecidablePred (typedForwarded (C := C)) := by
  rintro (_ | _) <;> simp only [typedForwarded] <;> infer_instance

theorem typedWorld_cost (aes : Aes) :
    WorldCost (typedWorld (C := C) aes) (fun x => if typedForwarded (C := C) x then 1 else 0) := by
  have htyped : ∀ (b : Bool) (q : SetupQuery C), SCost (typedCall (C := C) b (.inr (.inr q)))
      (fun _ => 0) 0 := fun b q => by
    cases b
    all_goals
      simp only [typedCall, Bool.false_eq_true, ↓reduceIte]
      refine StCost.bind (K := fun _ => 0) (fun s => ?_) fun y => ?_
      · change cost _ (StateT.run (StateT.mk _) s) ≤ 0
        simp only [StateT.run_mk]
        exact (cost_bind_le_add (cost_liftM_prob _) fun p => by
          rcases p with ⟨y, typed⟩
          exact cost_pure_le _ _ 0).trans (by simp)
    · exact StCost.pure y (fun _ => 0)
    · exact StCost.bind (K := fun _ => 0) (StCost.modify _ 0) fun _ => StCost.pure y (fun _ => 0)
  refine ⟨fun b n s => (forwardCall_cost (.inl n) s).trans (by simp [setupCharge]),
    fun x s => ?_, fun x s => ?_⟩
  · rcases x with input | q
    · exact (forwardCall_cost (.inr input) s).trans (by simp [setupCharge])
    · exact (htyped true q s).trans zero_le
  · rcases x with input | q
    · exact (forwardCall_cost (.inr input) s).trans (by simp [setupCharge, typedForwarded])
    · exact (htyped false q s).trans (by simp)

/-! ## The hash calls of the two worlds -/

theorem setupHash_cost (q : SetupQuery C) :
    IsQueryBoundP (setupHash q) (localClass (hs := DkgSpec C) (typedForwarded (C := C))) 0 := by
  unfold setupHash
  refine (isQueryBoundP_map_iff _ _ _).2 ?_
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim

/-- The world with the typed setup oracle forwards each call of `lanes` and of the PRF, and no
setup hash. -/
theorem hashCost_typedHash (aes : Aes) :
    HashCost (localClass (hs := DkgSpec C) (typedForwarded (C := C))) (typedHash C aes) := by
  refine ⟨fun x => ?_, fun seed x => ?_, fun _ _ _ _ => setupHash_cost _,
    fun _ _ _ => setupHash_cost _, fun _ _ => setupHash_cost _, fun _ => setupHash_cost _,
    fun _ => setupHash_cost _, fun _ _ => setupHash_cost _, fun _ _ _ => setupHash_cost _,
    fun _ _ => setupHash_cost _, fun _ => setupHash_cost _, fun _ _ => setupHash_cost _,
    fun _ _ => setupHash_cost _, fun name key ρ idx position => ?_, fun n h => h.elim⟩
  · rw [typedHash_lanes_eq]
    refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rw [typedHash_prf_eq]
    refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · simp only [typedHash]
    exact (isQueryBoundP_map_iff _ _ _).2 (setupHash_cost _)

/-! ## The cost clauses -/

section Claims

variable {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (circuits : Circuits)
  (settings : Settings) (runLimit : ℕ)

theorem cost_liftStreams_advCharge {α : Type} (oa : OracleComp (unifSpec + hs) α) (n : ℕ)
    (h : IsQueryBoundP oa (IsNetHash hs) n) :
    cost (fun t => (advCharge hs C t : ℕ∞)) (liftStreams (C := C) oa) ≤ n := by
  rw [advCharge_eq]
  exact (isQueryBoundP_iff_cost_le _ _ _).1 (isQueryBoundP_liftStreams_class oa n (IsNetHash hs)
    (fun t => by rcases t with _ | _ <;> exact Iff.rfl) h)

/-- The cost of the forger of world `w` under a request charge `rc`, from the bounds of the
adversary on its start, its rounds and its forger. -/
theorem reductionIn_cost_of (w : ForgerWorld hs C) (F : ι → Prop) [DecidablePred F]
    (hw : WorldCost w fun x => if F x then 1 else 0)
    (hh : ∀ D : C.Coalition, HashCost (honestClass F) (w.emulatedHash D))
    (hsize : 0 < settings.batchSize) (D : C.Coalition) (rc : Tsig.Request C → ℕ)
    (hrc : RequestCharge rc) (A : Adversary hs C E) (start step forge q : ℕ)
    (hq : start + gameRounds circuits settings runLimit * step + forge ≤ q)
    (hstart : IsQueryBoundP A.net.start (IsNetHash hs) start)
    (hround : ∀ state sent, IsQueryBoundP (A.net.round state sent) (IsNetHash hs) step)
    (hforge : ∀ out, cost (fun t => (forgeCharge (hs := hs) rc t : ℕ∞)) (A.forge out) ≤ forge)
    (out : Tsig.PublicOutput) :
    cost (fun t => (forgerCharge rc t : ℕ∞))
      ((reductionIn w D K circuits settings runLimit A).main out) ≤ q + dkgOverhead runLimit C := by
  have hprog : ProgramCost K circuits settings D (w.emulatedHash D)
      (honestCharge hs C fun x => if F x then 1 else 0) := by
    rw [honestCharge_eq]
    exact programCost (hh D) K circuits settings D hsize
  exact reductionIn_cost K circuits settings runLimit D hw hprog rc hrc A start step forge q hq
    (cost_liftStreams_advCharge _ _ hstart) (fun state sent => cost_liftStreams_advCharge _ _
      (hround state sent)) hforge out

/-- The joint cost clause for world `w`. -/
theorem jointCostPreserved_of (w : ForgerWorld hs C) (F : ι → Prop) [DecidablePred F]
    (hw : WorldCost w fun x => if F x then 1 else 0)
    (hh : ∀ D : C.Coalition, HashCost (honestClass F) (w.emulatedHash D)) :
    JointCostPreserved circuits settings runLimit K w := by
  intro _ hsize D A q hA out
  obtain ⟨start, step, forge, hq, hstart, hround, hforge⟩ := hA
  rw [isQueryBoundP_iff_cost_le, ← forgerCharge_jointRequest, Nat.cast_add]
  exact reductionIn_cost_of K circuits settings runLimit w F hw hh hsize D jointRequest
    requestCharge_jointRequest A start step forge q hq hstart hround (fun out => by
      rw [forgeCharge_jointRequest]
      exact (isQueryBoundP_iff_cost_le _ _ _).1 (hforge out)) out

/-- The hash cost clause for world `w`. -/
theorem hashCost_of (w : ForgerWorld hs C) (F : ι → Prop) [DecidablePred F]
    (hw : WorldCost w fun x => if F x then 1 else 0)
    (hh : ∀ D : C.Coalition, HashCost (honestClass F) (w.emulatedHash D)) :
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : C.Coalition) (A : Adversary hs C E),
        ∀ q, HashBounded circuits settings runLimit A q →
          ∀ out, IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
            (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead runLimit C) := by
  intro _ hsize D A q hA out
  obtain ⟨start, step, forge, hq, hstart, hround, hforge⟩ := hA
  rw [isQueryBoundP_iff_cost_le, ← forgerCharge_zero, Nat.cast_add]
  exact reductionIn_cost_of K circuits settings runLimit w F hw hh hsize D (fun _ => 0)
    requestCharge_zero A start step forge q hq hstart hround (fun out => by
      rw [forgeCharge_zero]
      exact (isQueryBoundP_iff_cost_le _ _ _).1 (hforge out)) out

/-- The joint cost clause of the typed step. -/
theorem typedWorld_jointCostPreserved (aes : Aes) :
    JointCostPreserved circuits settings runLimit K (typedWorld aes) :=
  jointCostPreserved_of K circuits settings runLimit (typedWorld aes) typedForwarded
    (typedWorld_cost aes) fun D => hashCost_hiddenHash _ _ D (hashCost_typedHash aes)

/-- The hash cost clause of the typed step. -/
theorem typedWorld_hashCost (aes : Aes) :
    C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : C.Coalition) (A : Adversary (DkgSpec C) C E),
        ∀ q, HashBounded circuits settings runLimit A q →
          ∀ out, IsQueryBoundP ((reductionIn (typedWorld aes) D K circuits settings runLimit A).main
            out) (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead runLimit C) :=
  hashCost_of K circuits settings runLimit (typedWorld aes) typedForwarded (typedWorld_cost aes)
    fun D => hashCost_hiddenHash _ _ D (hashCost_typedHash aes)

/-- `SecurityPreservation` in a world from its cost clauses and its win clause.
The request clause holds in each world. -/
theorem securityPreservation_of [Fintype E] [DecidableEq E] [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] (aes : Aes) (Th : HashInput → HashOutput)
    (w : ForgerWorld hs C) (cache : hs.QueryCache) (step : Prop)
    (hjoint : JointCostPreserved circuits settings runLimit K w)
    (hhash : C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : C.Coalition) (A : Adversary hs C E),
        ∀ q, HashBounded circuits settings runLimit A q →
          ∀ out, IsQueryBoundP ((reductionIn w D K circuits settings runLimit A).main out)
            (Tsig.IsAdversaryHash HashSpec C) (q + dkgOverhead runLimit C))
    (hwin : C.n ≤ 32 → 0 < settings.batchSize →
      ∀ (D : C.Coalition) (A : Adversary hs C E),
        step → ∀ q, HashBounded circuits settings runLimit A q →
          accepts cache (dkgGame w.hash circuits settings D runLimit K A) ≤
            (Tsig.advantage (Tsig.scheme C (Tsig.romHash C)) (model Th)
                (reductionIn w D K circuits settings runLimit A)).toReal +
              dkgError (E := E) circuits settings runLimit C q +
              streamAdvantage aes w.hash cache D
                fun h => dkgGame h circuits settings D runLimit K A.liftStreams) :
    SecurityPreservation aes Th K circuits settings runLimit w cache step :=
  ⟨hjoint, fun hn hb D A => ⟨hhash hn hb D A,
    fun r hr out => reductionIn_request_le w D K circuits settings runLimit A r hr out,
    hwin hn hb D A⟩⟩

end Claims

end ThresholdLeanXmssSecurity.DkgSecurityProof
