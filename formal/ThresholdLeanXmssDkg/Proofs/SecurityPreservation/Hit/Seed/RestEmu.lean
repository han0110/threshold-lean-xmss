module

public import ThresholdLeanXmssDkg.Proofs.SecurityPreservation.Hit.Seed.Rest

/-!
# The rest of the game does not read the emulated keys

With no emulated run, `secRun` always takes the real run of the tree, because `s.runs tree < 0` never
holds. The emulated keys `emu` enter `secRest` only through the emulated runs. So `secRest` on two
values of `emu` is the same program (`secRest_emu_eq`).
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal ThresholdLeanXmss ThresholdLeanXmss.Dkg ThresholdLeanXmssSecurity
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open ThresholdLeanXmssSecurity.DkgCorrectnessProof

noncomputable section

namespace ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} [Field E] [Algebra Bit E]

attribute [local instance] inhabitedField

variable (prims : Primitives hs C) (K : Constants C E) (circuits : Circuits) (settings : Settings)
  (runLimit : ℕ) (D : C.Coalition) (m : Mode) (hm : ∀ tree, m.emulated tree = 0)
  (publicParam : PublicParam) (seeds : C.Term → Seed) (dealt : C.Party → Tsig.Keys C)
include hm

theorem secRun_emu (net : NetAdversary (RoSpec hs C) C E) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    secRun prims K circuits settings m D net publicParam seeds dealt emu tree =
      secRun prims K circuits settings m D net publicParam seeds dealt (fun _ => none) tree := by
  unfold secRun
  refine bind_congr fun s => ?_
  rw [ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _),
    ite_eq_right (by rw [hm]; exact Nat.not_lt_zero _)]

theorem secRuns_emu (net : NetAdversary (RoSpec hs C) C E) (emu : C.Party → Option (Tsig.Keys C))
    (tree : Tree) :
    ∀ count, secRuns prims K circuits settings runLimit m D net publicParam seeds dealt emu tree
        count =
      secRuns prims K circuits settings runLimit m D net publicParam seeds dealt (fun _ => none)
        tree count
  | 0 => rfl
  | count + 1 => by
    unfold secRuns
    refine bind_congr fun s => ?_
    rw [secRun_emu prims K circuits settings D m hm publicParam seeds dealt net emu tree,
      secRuns_emu net emu tree count]

theorem secOracles_emu (net : NetAdversary (RoSpec hs C) C E)
    (emu : C.Party → Option (Tsig.Keys C)) :
    secOracles prims K circuits settings runLimit m D net publicParam seeds dealt emu =
      secOracles prims K circuits settings runLimit m D net publicParam seeds dealt
        (fun _ => none) := by
  funext dealer q
  rcases q with i | b | ⟨i, J, e, message⟩ | ⟨i, J, e, message, parts⟩
  · rfl
  · unfold secOracles secTreeRequest
    simp only [secRuns_emu prims K circuits settings runLimit D m hm publicParam seeds dealt net emu
      (.bottom b) 1]
    rfl
  · rfl
  · rfl

/-- With no emulated run, `secRest` does not read the emulated keys. -/
theorem secRest_emu (A : Adversary (RoSpec hs C) C E) (emu : C.Party → Option (Tsig.Keys C)) :
    secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu =
      secRest prims K circuits settings runLimit m D A publicParam seeds dealt (fun _ => none) := by
  unfold secRest secSigning
  refine bind_congr fun s => bind_congr fun v => ?_
  obtain ⟨state, ok⟩ := v
  refine bind_congr fun _ => ?_
  rw [secRuns_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A.net
      (committed ok emu) .top runLimit,
    secRuns_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A.net
      (committed ok fun _ => none) .top runLimit,
    secOracles_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A.net
      (committed ok emu),
    secOracles_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A.net
      (committed ok fun _ => none)]

/-- With no emulated run, `secRest` on two values of the emulated keys is the same program. -/
theorem secRest_emu_eq (A : Adversary (RoSpec hs C) C E) (emu emu' : C.Party → Option (Tsig.Keys C)) :
    secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu =
      secRest prims K circuits settings runLimit m D A publicParam seeds dealt emu' :=
  (secRest_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A emu).trans
    (secRest_emu prims K circuits settings runLimit D m hm publicParam seeds dealt A emu').symm

end ThresholdLeanXmssSecurity.DkgSecurityProof.SeedNormal
