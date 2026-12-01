import Yulang.GeneralDeclarativeI65I74G21ResolvedClosedEffect549
import Yulang.GeneralDeclarativeI65I74G21FrameGroundPayload547

namespace Yulang.G21OriginalKind535.FixedEffect545

structure ResolvedArrowBinding where
  inputType : GroundPayloadCode
  outputType : GroundPayloadCode
  incoming : ResolvedEffectTree
  outgoing : ResolvedEffectTree

def ResolvedArrowBinding.meaning (b : ResolvedArrowBinding) : CommonNominalFullCarrier.Ty :=
  CommonNominalFullCarrier.arrow b.inputType.meaning b.incoming.row b.outputType.meaning b.outgoing.row

def ResolvedBindingFrame (lookup : Nat → Option ResolvedArrowBinding)
    (seed : AuthoredAssignment541) : Prop :=
  ∀ n b, lookup n = some b → (seed n).1 = b.meaning

structure MatchesResolvedBinding (payloads : Nat → Option GroundPayloadCode) (b : ResolvedArrowBinding)
    (k : CapturedArrow) : Prop where
  readInput : readFrameGroundPayload payloads k.domain = some b.inputType
  readOutput : readFrameGroundPayload payloads k.codomain = some b.outputType
  inputClosed : AllOccurrencesResolved b.incoming
  outputClosed : AllOccurrencesResolved b.outgoing

theorem two_resolved_fixed_rows_and_matching_payloads_certify_the_original_capture
    {seed : AuthoredAssignment541} (payloads : Nat → Option GroundPayloadCode)
    (payloadOK : groundedValueFrame payloads seed)
    (b : ResolvedArrowBinding) (k : CapturedArrow) (value : (seed k.valueName).1 = b.meaning)
    (input : readFrameGroundPayload payloads k.domain = some b.inputType)
    (output : readFrameGroundPayload payloads k.codomain = some b.outputType)
    {ins outs : List Common.Occurrence} (readIns : b.incoming.collect = some ins)
    (readOuts : b.outgoing.collect = some outs) :
    k.assigns seed (occurrencePairRows (ins,outs)) := by
  unfold CapturedArrow.assigns
  rw [certified_codes_for_written_variables_survive_original_row_replacement payloads payloadOK
    (fun _ => rfl) k.domain b.inputType input,
    certified_codes_for_written_variables_survive_original_row_replacement payloads payloadOK
    (fun _ => rfl) k.codomain b.outputType output, value]
  change CommonNominalFullCarrier.arrow _ b.incoming.row _ b.outgoing.row =
    CommonNominalFullCarrier.arrow _ (fun o => o ∈ ins) _ (fun o => o ∈ outs)
  rw [the_collected_effect_row_is_the_independent_written_occurrence_predicate readIns,
    the_collected_effect_row_is_the_independent_written_occurrence_predicate readOuts]

def offerResolvedArrowBinding (lookup : Nat → Option ResolvedArrowBinding)
    (payloads : Nat → Option GroundPayloadCode) {seed : AuthoredAssignment541}
    (bindingOK : ResolvedBindingFrame lookup seed) (payloadOK : groundedValueFrame payloads seed)
    (k : CapturedArrow) : Option (LocalCaptureEvidence seed k) :=
  match eq : lookup k.valueName with
  | none => none
  | some b =>
    if input : readFrameGroundPayload payloads k.domain = some b.inputType then
      if output : readFrameGroundPayload payloads k.codomain = some b.outputType then
        match ri : b.incoming.collect with
        | none => none
        | some ins =>
          match ro : b.outgoing.collect with
          | none => none
          | some outs =>
              some ⟨(ins,outs),two_resolved_fixed_rows_and_matching_payloads_certify_the_original_capture
                payloads payloadOK b k (bindingOK _ _ eq) input output ri ro⟩
      else none
    else none

end Yulang.G21OriginalKind535.FixedEffect545
