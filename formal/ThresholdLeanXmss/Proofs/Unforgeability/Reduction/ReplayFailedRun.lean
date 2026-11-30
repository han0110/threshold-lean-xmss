module

public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayFailed
public import ThresholdLeanXmss.Proofs.Unforgeability.Reduction.ReplayKey

/-!
# The replay of each saved `find` at the end of each reachable run

`findsObligations` joins the replay invariant, the key family and `FindsAll` in one invariant with the
obligations of `keeps_handler`. So `findsAll_reachable` gives `FindsAll` and `FindReplayAll` on the
world at the end of each reachable run.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Reduction.ReplayFailed

open OracleComp OracleSpec DeterministicSigning
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open LeanXmssStaged (StateA PublicKeyA schemeA)
open ThresholdLeanXmss.Tprf ThresholdLeanXmss.Reduction.StagedRun ThresholdLeanXmss.Reduction.ReplayFacts
open ThresholdLeanXmss.Reduction.ReplayKey

variable {C : Committee}

/-- **The replay invariant, the key family and `FindsAll` meet the obligations.** -/
theorem findsObligations (pk : PublicKeyA) (initial : StateA) :
    Obligations (C := C) pk fun w => KeyReplay pk initial w ∧ FindsAll w where
  frame w w' hw hframe := ⟨(keyObligations pk initial).frame w w' hw.1 hframe, hw.2.frame hframe⟩
  query t w hw z hz := ⟨(keyObligations pk initial).query t w hw.1 z hz, FindsAll.query t w ⟨hw.1.1.2, hw.2⟩ z hz⟩
  opening e w hw z hz :=
    ⟨(keyObligations pk initial).opening e w hw.1 z hz, findsAll_opening e w ⟨hw.1.1.2, hw.2⟩ z hz⟩
  find e w hw z hz := ⟨(keyObligations pk initial).find e w ⟨hw.1.1, hw.2⟩ z hz,
    findsAll_find e w ⟨hw.1.1.1.2, hw.1.2, hw.2⟩ z hz⟩
  sign e w hw z hz := ⟨(keyObligations pk initial).sign e w ⟨hw.1.1, hw.2⟩ z hz,
    findsAll_sign e w ⟨hw.1.1.1.2, hw.1.2⟩ z hz⟩
  tree b w hw z hz := ⟨⟨((keyObligations pk initial).tree b w hw.1 z hz).1,
    findsAll_tree pk b w ⟨hw.1.1.2, hw.2⟩ z hz⟩, ((keyObligations pk initial).tree b w hw.1 z hz).2⟩
  bind w e m hw hm := ⟨(keyObligations pk initial).bind w e m hw.1 hm, hw.2.bind e m hm⟩
  alternative w e combined seed hw hopen hne hcache :=
    ⟨(keyObligations pk initial).alternative w e combined seed hw.1 hopen hne hcache, hw.2.alternative _⟩

/-- **The replay of each saved `find`, also of a failed search, at the end of each reachable run**, with
the replay invariant and the key family of a key generation of the public key. -/
theorem findsAll_reachable (A : Tsig.Adversary HashSpec C) (trace : StagedTrace C) (h : Reachable A trace) :
    ∃ w, (∃ initial cache₀, ((trace.publicKey, initial), cache₀) ∈
          support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) ∧ KeyReplay trace.publicKey initial w) ∧
      FindsAll w ∧ FindReplayAll w ∧ trace.state = w.r ∧ trace.stagedLog = w.log ∧
      ∃ cache, (trace.verified, cache) ∈ support ((simulateQ HashSpec.romImpl
          (schemeA.verify trace.publicKey trace.output.message trace.output.signature)).run w.cache) ∧
        ∃ result, result ∈ support ((simulateQ HashSpec.romImpl (liftM (Internal.signWithTrials
            Unforgeability.H (w.signer.key.prf Unforgeability.H) w.signer.secretKey
            trace.forgery.signature.leafIndex trace.forgery.message (hashTrials Unforgeability.H)) :
              OracleComp (unifSpec + HashSpec) _)).run cache) ∧
          trace.canonical = result.1.1.toOption := by
  obtain ⟨w, ⟨initial, c₀, hk, hw, hf⟩, hrest⟩ := reachable_induction A
    (fun pk w => ∃ initial cache₀, ((pk, initial), cache₀) ∈
      support ((simulateQ HashSpec.romImpl schemeA.keyGen).run ∅) ∧ KeyReplay pk initial w ∧ FindsAll w)
    (fun keys cache sim hkeys => ⟨keys.2, cache, hkeys, keyReplay_start keys cache sim hkeys,
      findsAll_start keys cache sim⟩)
    (fun pk t w ⟨initial, c₀, hk, hw⟩ z hz =>
      ⟨initial, c₀, hk, keeps_handler (findsObligations pk initial) t w hw z hz⟩)
    trace h
  exact ⟨w, ⟨initial, c₀, hk, hw⟩, hf, hf.findReplayAll, hrest⟩

end ThresholdLeanXmss.Reduction.ReplayFailed
