import Yulang.GeneralDeclarativeI65I74G21UniquenessOfPackedCaptureEffects548

namespace Yulang.G21OriginalKind535.FixedEffect545

def replaceCaptureOccurrencePresentation {seed : AuthoredAssignment541} {k : CapturedArrow}
    (prior : LocalCaptureEvidence seed k) (new : EffectOccurrencePair)
    (input : ∀ x, x ∈ new.1 ↔ x ∈ prior.rows.1)
    (output : ∀ x, x ∈ new.2 ↔ x ∈ prior.rows.2) :
    LocalCaptureEvidence seed k :=
  ⟨new,by
    have h0 : occurrencePairRows new 0 = occurrencePairRows prior.rows 0 :=
      funext (fun x => propext (input x))
    have h1 : occurrencePairRows new 1 = occurrencePairRows prior.rows 1 :=
      funext (fun x => propext (output x))
    exact (a_fixed_capture_depends_only_on_its_two_actual_effect_slots k seed _ _ h0 h1).mpr
      prior.exactCapture⟩

theorem replacing_a_finite_support_by_any_membership_equivalent_lists_keeps_the_original_fixed_effects
    {seed : AuthoredAssignment541} {k : CapturedArrow}
    (prior : LocalCaptureEvidence seed k) (new : EffectOccurrencePair)
    (input : ∀ x, x ∈ new.1 ↔ x ∈ prior.rows.1)
    (output : ∀ x, x ∈ new.2 ↔ x ∈ prior.rows.2) :
    occurrencePairRows (replaceCaptureOccurrencePresentation prior new input output).rows 0 =
        occurrencePairRows prior.rows 0 ∧
      occurrencePairRows (replaceCaptureOccurrencePresentation prior new input output).rows 1 =
        occurrencePairRows prior.rows 1 :=
  the_two_effect_rows_of_a_fixed_original_capture_are_uniquely_determined k seed _ _
    (replaceCaptureOccurrencePresentation prior new input output).exactCapture prior.exactCapture

end Yulang.G21OriginalKind535.FixedEffect545
