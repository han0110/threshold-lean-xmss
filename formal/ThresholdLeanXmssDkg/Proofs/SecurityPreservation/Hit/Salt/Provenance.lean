module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Shift
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Cache
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Salt.Merge
public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Shared.Search

/-!
# The salt of a hidden term by the origin of each digest call

`provShift D δ` rewrites the calls of a program: a free digest call with the full salt of a hidden
place goes to the salt plus `δ`. `SaltProv`, `SaltProvStep`, `SaltProvCount` and `SaltFullLogged`
are the four statements, and `hitSalt_of_prov` gives `HitSalt` from them.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open OracleComp.ProgramLogic
open ThresholdLeanXmssSecurity.DkgCorrectnessProof
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee}

/-! ## The shift of the salts and the rewrite of the digest calls -/

/-- The shift that adds `δ` to the 256 cells at the stream index 2 of each place of a hidden
term. -/
def saltShift (D : C.Coalition) (δ : Fin 256 → Bit) : HiddenCell C → Bit := fun c =>
  match c.1.1 with
  | .term T => if h : ¬ KnownTo D.1 T ∧ c.2.2.1 = 2 ∧ c.2.2.2 < 256 then δ ⟨c.2.2.2, h.2.2⟩ else 0
  | _ => 0

/-- The salt `salt` plus `δ`, as a list of 256 bits. -/
def addSalt (δ : Fin 256 → Bit) (salt : List Bit) : List Bit :=
  List.ofFn fun k : Fin 256 => salt.getD k.val 0 + δ k

/-- The queue of the salt reads. An entry has the place of a read, namely the name, the key and the
label, and the bits that the program read there from the position 0. -/
abbrev ProvQueue (C : Committee) := List (((KeyName C × Seed) × ℕ) × List Bit)

/-- The queue after a free read of a stream with the answer `b`. A read at the stream index 2 under
the name of a term starts a new entry at the position 0. At a later position it adds its bit to the
last entry, when the place is the place of that entry and the position is the next one. -/
def pushRead (x : PrgInput C) (b : Bit) (queue : ProvQueue C) : ProvQueue C :=
  match x.1.1 with
  | .term _ =>
      if x.2.2.1 = 2 then
        if x.2.2.2 = 0 then queue ++ [((x.1, x.2.1), [b])]
        else match queue.getLast? with
          | some entry =>
              if entry.1 = (x.1, x.2.1) ∧ entry.2.length = x.2.2.2 then
                queue.dropLast ++ [(entry.1, entry.2 ++ [b])]
              else queue
          | none => queue
      else queue
  | _ => queue

/-- The entry is the full salt of a place of a hidden term, and it is the salt `salt`. -/
def Private (D : C.Coalition) (entry : ((KeyName C × Seed) × ℕ) × List Bit) (salt : List Bit) :
    Prop :=
  Hidden D entry.1.1.1 ∧ entry.2.length = 256 ∧ entry.2 = salt

variable (prims : Primitives hs C)

/-- The answer of the setup cell `a` read as an answer of the setup cell `b`, through the seeds of
the two cells. -/
def reseed (a b : SetupQuery C) (u : hs.Range (prims.setupCell a)) : hs.Range (prims.setupCell b) :=
  (prims.setupEquiv b).symm (prims.setupEquiv a u)

/-- The rewrite of the calls of a program. A free read of a stream goes on as it is and updates the
queue. A free digest call takes the first entry of the queue, and with a private entry it goes to
the salt plus `δ`. Each other call goes on as it is. -/
def provShift (D : C.Coalition) (δ : Fin 256 → Bit) :
    QueryImpl (WorldSpec (RoSpec hs C))
      (StateT (ProvQueue C) (OracleComp (WorldSpec (RoSpec hs C)))) :=
  fun t => match t with
  | .inr (.inr (.inl q)) => StateT.mk fun queue =>
      if h : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q then
        match queue with
        | entry :: rest =>
            (fun r => (cast (congrArg hs.Range h.choose_spec)
              (reseed prims (.digest (if Private D entry h.choose.1 then addSalt δ h.choose.1
                else h.choose.1) h.choose.2) (.digest h.choose.1 h.choose.2) r), rest)) <$>
              (query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr (.inl (prims.setupCell
                (.digest (if Private D entry h.choose.1 then addSalt δ h.choose.1 else h.choose.1)
                  h.choose.2))))) : OracleComp (WorldSpec (RoSpec hs C)) _)
        | [] => (fun r => (r, [])) <$>
            (query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr (.inl q))) :
              OracleComp (WorldSpec (RoSpec hs C)) _)
      else (fun r => (r, queue)) <$>
        (query (spec := WorldSpec (RoSpec hs C)) (.inr (.inr (.inl q))) :
          OracleComp (WorldSpec (RoSpec hs C)) _)
  | .inr (.inr (.inr x)) => StateT.mk fun queue =>
      (fun b => (b, pushRead x b queue)) <$> (query (spec := WorldSpec (RoSpec hs C))
        (.inr (.inr (.inr x))) : OracleComp (WorldSpec (RoSpec hs C)) Bit)
  | t => StateT.mk fun queue => (fun r => (r, queue)) <$> query (spec := WorldSpec (RoSpec hs C)) t

/-! ## The world with the queue and the separate table -/

/-- The state of `provWorld`, namely the state of `loggedWorld`, the queue of the salt reads and
the separate table of the digests. -/
abbrev ProvState (hs : OracleSpec ι) (C : Committee) := LogState hs C × ProvQueue C × SaltTable

/-- The start of `provWorld`. -/
def provStart : ProvState hs C := (((∅, ∅), []), [], ∅)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]

/-- `loggedWorld` with the queue of the salt reads. A free digest call with a private entry takes
its answer from the separate table at its salt and its history hash, and the hash cache does not
change. No answer and no state depends on a shift. -/
def provWorld (D : C.Coalition) :
    QueryImpl (WorldSpec (RoSpec hs C)) (StateT (ProvState hs C) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.inl q)) => StateT.mk fun st =>
      if h : ∃ p : List Bit × Seed, prims.setupCell (.digest p.1 p.2) = q then
        match st.2.1 with
        | entry :: rest =>
            if Private D entry h.choose.1 then
              (fun r => (cast (congrArg hs.Range h.choose_spec)
                ((prims.setupEquiv (.digest h.choose.1 h.choose.2)).symm r.1),
                  (st.1, rest, r.2))) <$>
                ((((List Bit × Seed) →ₒ Seed).randomOracle h.choose).run st.2.2)
            else (fun r => (r.1, (r.2, rest, st.2.2))) <$>
              (loggedWorld prims D (.inr (.inr (.inl q)))).run st.1
        | [] => (fun r => (r.1, (r.2, [], st.2.2))) <$>
            (loggedWorld prims D (.inr (.inr (.inl q)))).run st.1
      else (fun r => (r.1, (r.2, st.2))) <$> (loggedWorld prims D (.inr (.inr (.inl q)))).run st.1
  | .inr (.inr (.inr x)) => StateT.mk fun st =>
      (fun r => (r.1, (r.2, pushRead x r.1 st.2.1, st.2.2))) <$>
        (loggedWorld prims D (.inr (.inr (.inr x)))).run st.1
  | t => StateT.mk fun st => (fun r => (r.1, (r.2, st.2))) <$> (loggedWorld prims D t).run st.1

/-- The shifts `δ` for which the hash cache holds a digest cell under a salt of a full hidden place
of the table shifted by `δ`. Each pair of a digest cell and a full hidden place names at most one
shift. -/
def named (D : C.Coalition) (st : ProvState hs C) : Finset (Fin 256 → Bit) :=
  Finset.univ.filter fun δ => ∃ (salt : List Bit) (history : Seed),
    st.1.1.1 (prims.setupCell (.digest salt history)) ≠ none ∧
      salt ∈ fullHiddenSalts D (shiftCache (saltShift D δ) st.1.1.2)

/-- A counted call asks a digest cell under a salt of a full hidden place of the table shifted by
`δ`. -/
def ShiftHit (D : C.Coalition) (δ : Fin 256 → Bit) (st : LogState hs C) : Prop :=
  ∃ q ∈ st.2, ∃ (salt : List Bit) (history : Seed),
    salt ∈ fullHiddenSalts D (shiftCache (saltShift D δ) st.1.2) ∧
      q = prims.setupCell (.digest salt history)

/-! ## The statements -/

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (K : Constants C E) (circuits : Circuits) (settings : Settings) (runLimit : ℕ)

/-- The program fact. The game program where each free read of a salt bit of a hidden term sees
its answer plus `δ` is the game program where each digest call of a holder of a hidden term goes
to its salt plus `δ`. The two sides are equal as programs, for each answer of each call. -/
def SaltProv : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E) (δ : Fin 256 → Bit),
    shiftQ D (saltShift D δ) (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A) =
      (simulateQ (provShift prims D δ)
        (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A)).run' []

/-- The step on the world, for each program and each shift. In `loggedWorld` with the rewritten
calls a counted call under a shifted full hidden salt has at most the probability that `provWorld`
names the shift. The bound is a mean over the run from the empty start. -/
def SaltProvStep : Prop :=
  ∀ (D : C.Coalition) (δ : Fin 256 → Bit) {α : Type} (oa : OracleComp (WorldSpec (RoSpec hs C)) α),
    Pr{let z ← (simulateQ (loggedWorld prims D)
        ((simulateQ (provShift prims D δ) oa).run' [])).run ((∅, ∅), [])}[ShiftHit prims D δ z.2] ≤
      Pr{let y ← (simulateQ (provWorld prims D) oa).run provStart}[δ ∈ named prims D y.2]

/-- The count on `provWorld`. At the end of the game with the hash budget `q` the named shifts are
at most the product of the digest cells of the hash cache, at most `q` counted calls and
`gameBatches * n * termCount C` free calls, and of the full hidden places, at most
`gameBatches * n * termCount C`. -/
def SaltProvCount : Prop :=
  ∀ (D : C.Coalition) (A : Adversary hs C E) (q : ℕ),
    DkgTsigHashBounded circuits settings runLimit A q →
    ∀ y ∈ support ((simulateQ (provWorld prims D)
      (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D
        A.liftStreams)).run provStart),
      (named prims D y.2).card ≤ (q + gameBatches settings runLimit * C.n * termCount C) *
        (gameBatches settings runLimit * C.n * termCount C)

/-- At the end of the game in `loggedWorld` each salt of a hidden term is the salt of a place with
all 256 cells. -/
def SaltFullLogged : Prop :=
  ∀ (D : C.Coalition) (A : Adversary (RoSpec hs C) C E),
    ∀ z ∈ support ((simulateQ (loggedWorld prims D)
      (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A)).run ((∅, ∅), [])),
      hiddenSalts D z.2.1.2 ⊆ fullHiddenSalts D z.2.1.2

/-! ## The glue -/

omit [Fintype E] [DecidableEq E] in
/-- The four statements give `HitSalt`. -/
theorem hitSalt_of_prov (full : SaltFullLogged prims K circuits settings runLimit)
    (prov : SaltProv prims K circuits settings runLimit) (step : SaltProvStep prims)
    (count : SaltProvCount prims K circuits settings runLimit) :
    HitSalt prims K circuits settings runLimit := by
  intro D A q bounded
  have e := congrArg (fun x => StateT.run x (((∅, ∅), []) : LogState hs C))
    (sharedDealt_erase prims D K circuits settings runLimit ⟨true, fun _ => 0⟩ A.liftStreams)
  simp only [StateT.run_map] at e
  have h₀ :
      Pr{let r ← (sharedDealt prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D
        A.liftStreams).run ((∅, ∅), [])}[HitSaltOf prims D r] =
      Pr{let z ← (simulateQ (loggedWorld prims D) (dealtRun prims K circuits settings runLimit
        ⟨true, fun _ => 0⟩ D A.liftStreams)).run ((∅, ∅), [])}[
      ∃ q ∈ z.2.2, ∃ (salt : List Bit) (history : Seed), salt ∈ hiddenSalts D z.2.1.2 ∧
        q = prims.setupCell (.digest salt history)] := by
    rw [← e, prEvent_map]
    rfl
  have key : ∀ δ : Fin 256 → Bit,
      Pr{let z ← (simulateQ (loggedWorld prims D) (dealtRun prims K circuits settings runLimit
        ⟨true, fun _ => 0⟩ D A.liftStreams)).run ((∅, ∅), [])}[
      ∃ q ∈ z.2.2, ∃ (salt : List Bit) (history : Seed), salt ∈ hiddenSalts D z.2.1.2 ∧
        q = prims.setupCell (.digest salt history)] ≤
      Pr{let y ← (simulateQ (provWorld prims D) (dealtRun prims K circuits settings runLimit
        ⟨true, fun _ => 0⟩ D A.liftStreams)).run provStart}[δ ∈ named prims D y.2] := by
    intro δ
    have hsh := shiftQ_run prims D (saltShift D δ)
      (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D A.liftStreams) ((∅, ∅), [])
    have hstart : shiftState (saltShift D δ) (((∅, ∅), []) : LogState hs C) = ((∅, ∅), []) :=
      shiftState_eq_self _ _ fun _ _ => rfl
    rw [hstart] at hsh
    refine le_trans (prEvent_mono_of_support _ _
      (fun z => ShiftHit prims D δ (shiftState (saltShift D δ) z.2)) fun z hz h => ?_) ?_
    · obtain ⟨q', hq', salt, history, hsalt, rfl⟩ := h
      refine ⟨_, hq', salt, history, ?_, rfl⟩
      have hback : shiftCache (saltShift D δ) (shiftCache (saltShift D δ) z.2.1.2) = z.2.1.2 :=
        congrArg (fun s : LogState hs C => s.1.2) (shiftState_shiftState (saltShift D δ) z.2)
      change salt ∈ fullHiddenSalts D (shiftCache (saltShift D δ)
        (shiftCache (saltShift D δ) z.2.1.2))
      rw [hback]
      exact full D A.liftStreams z hz hsalt
    · have h₁ :
          Pr{let z ← (simulateQ (loggedWorld prims D) (dealtRun prims K circuits settings runLimit
            ⟨true, fun _ => 0⟩ D A.liftStreams)).run ((∅, ∅), [])}[
              ShiftHit prims D δ (shiftState (saltShift D δ) z.2)] =
          Pr{let z ← (simulateQ (loggedWorld prims D) (shiftQ D (saltShift D δ)
            (dealtRun prims K circuits settings runLimit ⟨true, fun _ => 0⟩ D
              A.liftStreams))).run ((∅, ∅), [])}[ShiftHit prims D δ z.2] := by
        rw [hsh.prEvent_eq, prEvent_map]
      rw [h₁, prov D A.liftStreams δ]
      exact step D δ _
  have hmean := prEvent_le_of_shiftMean _ _ (fun y : _ × ProvState hs C => named prims D y.2) _ key
    (count D A q bounded)
  unfold dealtProb hitSaltError
  rw [h₀]
  have hcard : (Fintype.card (Fin 256 → Bit) : ℝ≥0∞) = 2 ^ 256 := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard] at hmean
  have hfin : ((((q + gameBatches settings runLimit * C.n * termCount C) *
      (gameBatches settings runLimit * C.n * termCount C) : ℕ) : ℝ≥0∞) / 2 ^ 256) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hreal := ENNReal.toReal_mono hfin hmean
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow] at hreal
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [htwo] at hreal
  exact hreal

end ThresholdLeanXmssSecurity.DkgSecurityProof
