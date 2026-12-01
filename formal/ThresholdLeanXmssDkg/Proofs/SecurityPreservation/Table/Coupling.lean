module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Table.WorldForger

/-!
# The coupling of the tables of the forger with the world

`Couple x y` says that the computation `x` of the forger on its tables and the computation `y` in the
world give the same run, with the tables and the cache seen through `img`. The module builds a
coupling along the code, and `CoupleS` is the same on a state above both monads.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} [DecidableEq ι]
  [∀ t, SampleableType (hs.Range t)]

/-! ## The relation -/

variable (prims : Primitives hs C) (D : C.Coalition) (fixed : HashSpec.QueryCache)
  (H : Tsig.Hash C (OracleComp SetupSpec)) (dealt : Dealt C (OracleComp SetupSpec))
  (img : TableState C → HashSpec.QueryCache → CallLog hs × (hs.QueryCache × HiddenCache C))

/-- The run of a computation of the forger in the signing game: its coins and hash calls in the
lazy model from `fixed`, and its requests to `tsigOracles H dealt`. -/
def semR {α : Type} (x : TableM C α) (ts : TableState C) (st : TsigState C)
    (s : HashSpec.QueryCache) :
    ProbComp (((α × TableState C) × TsigState C) × HashSpec.QueryCache) :=
  (simulateQ (localAnswer fixed) ((simulateQ (tsigImpl H dealt) (x.run ts)).run st)).run s

/-- The run of a computation of the world forger in `streamWorld`. -/
def semW {α : Type} (y : WorldM hs C α) (log : CallLog hs) (st : TsigState C)
    (c : hs.QueryCache × HiddenCache C) :
    ProbComp (((α × CallLog hs) × TsigState C) × (hs.QueryCache × HiddenCache C)) :=
  (simulateQ (streamWorld prims D) ((y.run log).run st)).run c

/-- The end of a run of the forger seen in the world. -/
def image {α : Type} (z : ((α × TableState C) × TsigState C) × HashSpec.QueryCache) :
    ((α × CallLog hs) × TsigState C) × (hs.QueryCache × HiddenCache C) :=
  (((z.1.1.1, (img z.1.1.2 z.2).1), z.1.2), (img z.1.1.2 z.2).2)

/-- The two computations give the same run. -/
def Couple {α : Type} (x : TableM C α) (y : WorldM hs C α) : Prop :=
  ∀ ts st s, semW prims D y (img ts s).1 st (img ts s).2 =
    image img <$> semR fixed H dealt x ts st s

variable {prims D fixed H dealt img}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
theorem semR_bind {α β : Type} (x : TableM C α) (f : α → TableM C β) (ts : TableState C)
    (st : TsigState C) (s : HashSpec.QueryCache) :
    semR fixed H dealt (x >>= f) ts st s =
      semR fixed H dealt x ts st s >>= fun z => semR fixed H dealt (f z.1.1.1) z.1.1.2 z.1.2 z.2 := by
  simp [semR, StateT.run_bind, simulateQ_bind]

theorem semW_bind {α β : Type} (y : WorldM hs C α) (g : α → WorldM hs C β) (log : CallLog hs)
    (st : TsigState C) (c : hs.QueryCache × HiddenCache C) :
    semW prims D (y >>= g) log st c =
      semW prims D y log st c >>= fun z => semW prims D (g z.1.1.1) z.1.1.2 z.1.2 z.2 := by
  simp [semW, StateT.run_bind, simulateQ_bind]

theorem Couple.pure {α : Type} (a : α) :
    Couple prims D fixed H dealt img (Pure.pure a) (Pure.pure a) := by
  intro ts st s
  simp [semW, semR, image]

theorem Couple.bind {α β : Type} {x : TableM C α} {y : WorldM hs C α} {f : α → TableM C β}
    {g : α → WorldM hs C β} (hxy : Couple prims D fixed H dealt img x y)
    (hfg : ∀ a, Couple prims D fixed H dealt img (f a) (g a)) :
    Couple prims D fixed H dealt img (x >>= f) (y >>= g) := by
  intro ts st s
  rw [semW_bind, hxy, semR_bind, bind_map_left, map_bind]
  exact bind_congr fun z => hfg z.1.1.1 z.1.1.2 z.1.2 z.2

theorem Couple.map {α β : Type} {x : TableM C α} {y : WorldM hs C α}
    (h : Couple prims D fixed H dealt img x y) (f : α → β) :
    Couple prims D fixed H dealt img (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => Couple.pure (f a)

theorem Couple.simulateQ {κ : Type} {spec : OracleSpec κ} {implR : QueryImpl spec (TableM C)}
    {implW : QueryImpl spec (WorldM hs C)}
    (h : ∀ t, Couple prims D fixed H dealt img (implR t) (implW t)) {α : Type}
    (oa : OracleComp spec α) :
    Couple prims D fixed H dealt img (simulateQ implR oa) (simulateQ implW oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using Couple.pure a
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

theorem Couple.mapM {γ α : Type} {f : γ → TableM C α} {g : γ → WorldM hs C α}
    (h : ∀ a, Couple prims D fixed H dealt img (f a) (g a)) :
    ∀ l : List γ, Couple prims D fixed H dealt img (l.mapM f) (l.mapM g)
  | [] => by simpa using Couple.pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact (h a).bind fun b => (Couple.mapM h l).bind fun bs => Couple.pure _

/-! ## A state above both monads -/

/-- `Couple` from each start of the state `σ`. -/
def CoupleS {σ α : Type} (x : StateT σ (TableM C) α) (y : StateT σ (WorldM hs C) α) : Prop :=
  ∀ r, Couple prims D fixed H dealt img (x.run r) (y.run r)

theorem CoupleS.pure {σ α : Type} (a : α) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (Pure.pure a : StateT σ (TableM C) α) (Pure.pure a) :=
  fun r => by simpa using Couple.pure (a, r)

theorem CoupleS.bind {σ α β : Type} {x : StateT σ (TableM C) α} {y : StateT σ (WorldM hs C) α}
    {f : α → StateT σ (TableM C) β} {g : α → StateT σ (WorldM hs C) β}
    (hxy : CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt)
      (img := img) x y)
    (hfg : ∀ a, CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt)
      (img := img) (f a) (g a)) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (x >>= f) (y >>= g) := fun r => by
  rw [StateT.run_bind, StateT.run_bind]
  exact (hxy r).bind fun p => hfg p.1 p.2

theorem CoupleS.lift {σ α : Type} {x : TableM C α} {y : WorldM hs C α}
    (h : Couple prims D fixed H dealt img x y) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (StateT.lift x : StateT σ (TableM C) α) (StateT.lift y) := fun r => by
  rw [StateT.run_lift, StateT.run_lift]
  exact h.bind fun a => Couple.pure (a, r)

theorem CoupleS.get {σ : Type} :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (get : StateT σ (TableM C) σ) get := fun r => by
  simpa using Couple.pure (r, r)

theorem CoupleS.modify {σ : Type} (f : σ → σ) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (modify f : StateT σ (TableM C) PUnit) (modify f) := fun r => by
  simpa using Couple.pure (PUnit.unit, f r)

theorem CoupleS.map {σ α β : Type} {x : StateT σ (TableM C) α} {y : StateT σ (WorldM hs C) α}
    (h : CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt)
      (img := img) x y) (f : α → β) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (f <$> x) (f <$> y) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => CoupleS.pure (f a)

theorem CoupleS.simulateQ {σ κ : Type} {spec : OracleSpec κ}
    {implR : QueryImpl spec (StateT σ (TableM C))} {implW : QueryImpl spec (StateT σ (WorldM hs C))}
    (h : ∀ t, CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt)
      (img := img) (implR t) (implW t)) {α : Type} (oa : OracleComp spec α) :
    CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt) (img := img)
      (simulateQ implR oa) (simulateQ implW oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using CoupleS.pure a
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    exact (h t).bind ih

theorem CoupleS.run' {σ α : Type} {x : StateT σ (TableM C) α} {y : StateT σ (WorldM hs C) α}
    (h : CoupleS (prims := prims) (D := D) (fixed := fixed) (H := H) (dealt := dealt)
      (img := img) x y) (r : σ) :
    Couple prims D fixed H dealt img (x.run' r) (y.run' r) := by
  rw [StateT.run'_eq, StateT.run'_eq]
  exact (h r).map _

end ThresholdLeanXmssSecurity.DkgSecurityProof
