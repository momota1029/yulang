import Yulang.GeneralDeclarativeI65I74G06LiteralReencoding501
import Yulang.GeneralDeclarativeI65I74G06PairedOwnerFixture501

set_option maxHeartbeats 7000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
open RetainedFull445 (FullProblem)

private def alternateReceipt501 : G06ReadFrame498 (example500 .none) :=
  fun data => if data = [9,2,3] then some (site500 .none) else none

private def recodedPacket501 : G06FiniteWitness498 :=
  {packet500 with original := [9,2,3]}

private def onlyOriginal501 : G06FrameAuthority498 (example500 .none) :=
  fun a => a = site500 .none

private theorem recoderHasSameAuthority501 (token : List Nat) :
    G06FrameInputExact498
      (fun got => if got = token then some (site500 .none) else none) onlyOriginal501 := by
  intro a
  constructor
  · intro yes
    change a = site500 .none at yes
    cases yes
    exact ⟨token,by simp⟩
  · rintro ⟨data,found⟩
    change a = site500 .none
    by_cases eq : data = token
    · exact (Option.some.inj (by simpa [eq] using found)).symm
    · simp [eq] at found

theorem original_and_recoded_frame_readers_have_the_same_explicit_authority501 :
    G06FrameInputExact498 (receipt500 .none) onlyOriginal501 ∧
    G06FrameInputExact498 alternateReceipt501 onlyOriginal501 :=
  ⟨recoderHasSameAuthority501 [8,1,1],recoderHasSameAuthority501 [9,2,3]⟩

theorem rewriting_the_original_token_preserves_every_literal_availability_check_if_it_decodes_again501
    (released : List Nat) (ready : Bool) :
    runPaired501 released ready =
    checkG06ConcreteEnvelope499 (example500 .none) (pairedTable501 released) alternateReceipt501
      (fun _ _ => false) (.inr (g06AvailabilityReport500 ready (site500 .none).key)) (.inr recodedPacket501) :=
  g06_availability_packet_can_be_recoded_if_the_same_site_and_local_data_are_read501 _ _
    (receipt500 .none) alternateReceipt501 (fun _ _ => false) (fun _ _ => false)
    _ ready packet500 recodedPacket501 rfl rfl

theorem same_authority_without_token_rewriting_does_not_preserve_literal_readiness501 :
    checkG06ConcreteEnvelope499 (example500 .none) (pairedTable501 [77,88]) (receipt500 .none)
      (fun _ _ => false) (.inr (.ready (site500 .none).key)) (.inr packet500) = true ∧
    checkG06ConcreteEnvelope499 (example500 .none) (pairedTable501 [77,88]) alternateReceipt501
      (fun _ _ => false) (.inr (.ready (site500 .none).key)) (.inr packet500) = false ∧
    checkG06ConcreteEnvelope499 (example500 .none) (pairedTable501 [77,88]) alternateReceipt501
      (fun _ _ => false) (.inr (.delayed (site500 .none).key)) (.inr packet500) = false :=
  by decide +kernel

#print axioms g06_availability_packet_can_be_recoded_if_the_same_site_and_local_data_are_read501
#print axioms original_and_recoded_frame_readers_have_the_same_explicit_authority501
#print axioms rewriting_the_original_token_preserves_every_literal_availability_check_if_it_decodes_again501
#print axioms same_authority_without_token_rewriting_does_not_preserve_literal_readiness501

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
