import Yulang.GeneralDeclarativeI65I74G21PositiveFixedPayloadMismatch549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)

def checkClosedEndpointMismatch (payloads : Nat → Option GroundPayloadCode)
    (b : ResolvedArrowBinding) (k : CapturedArrow) : Bool :=
  match readFrameGroundPayload payloads k.domain,readFrameGroundPayload payloads k.codomain with
  | some i,some o => decide (b.inputType ≠ i ∨ b.outputType ≠ o)
  | _,_ => false

theorem a_true_endpoint_mismatch_check_requires_two_readable_codes_and_an_actual_disagreement
    (payloads : Nat → Option GroundPayloadCode) (b : ResolvedArrowBinding) (k : CapturedArrow) :
    checkClosedEndpointMismatch payloads b k = true ↔
    ∃ i o, readFrameGroundPayload payloads k.domain = some i ∧
      readFrameGroundPayload payloads k.codomain = some o ∧
      (b.inputType ≠ i ∨ b.outputType ≠ o) := by
  cases dl : readFrameGroundPayload payloads k.domain <;>
    cases dr : readFrameGroundPayload payloads k.codomain <;>
    simp [checkClosedEndpointMismatch,dl,dr]

theorem a_positive_code_mismatch_is_a_real_obstruction_for_the_exact_original_visible_pair
    (s : State) (seed : Model) (lookup : Nat → Option GroundPayloadCode)
    (attests : groundedValueFrame lookup seed.assignment)
    (b : ResolvedArrowBinding) (k : CapturedArrow) (val : (seed.assignment k.valueName).1 = b.meaning)
    (left : k.before ∈ s.current.visible) (right : k.after ∈ s.current.visible)
    (input : valueHasNoWrittenRowVariables543 k.domain = true)
    (output : valueHasNoWrittenRowVariables543 k.codomain = true)
    (reported : checkClosedEndpointMismatch lookup b k = true) :
    ¬ ∃ m, ScopedFit s seed m := by
  obtain ⟨i,o,ri,ro,bad⟩ :=
    (a_true_endpoint_mismatch_check_requires_two_readable_codes_and_an_actual_disagreement lookup b k).mp reported
  apply a_certified_unequal_original_endpoint_rules_out_every_original_fitting_model s seed k b val left right
  rcases bad with diff|diff
  · refine .inl ⟨?_,input⟩
    intro eq
    exact diff (grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
      (eq.trans (certified_codes_for_written_variables_survive_original_row_replacement
        lookup attests (fun _ => rfl) k.domain i ri)))
  · refine .inr ⟨?_,output⟩
    intro eq
    exact diff (grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
      (eq.trans (certified_codes_for_written_variables_survive_original_row_replacement
        lookup attests (fun _ => rfl) k.codomain o ro)))

end Yulang.G21OriginalKind535.FixedEffect545
