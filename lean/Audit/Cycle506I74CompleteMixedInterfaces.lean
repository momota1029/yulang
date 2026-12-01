import Yulang.GeneralDeclarativeI65I74CompletedMixedPositiveInterfaces506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 42000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompleteInterfaceFixture506
open G06Scope498
open G06Scope498.Fixture500

/-- The historical given capture fails after the native atom deletion, while
a different positive capture for the very same retained roster cell exists.
The complete given-frame and existential entries must not be conflated. -/
theorem complete_mixed_source_frame_keeps_the_original_capture_distinct_from_existence506 :
    checkOriginalMixedAtGivenFrame506 (site500 .none) = true ∧
    checkOriginalMixedAtGivenFrame506 (site500 .bind) = false ∧
    (streamOriginalMixedRoster506 (example500 .bind) 0 0 declaration500).isSome = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms complete_mixed_stream_is_exact_for_the_old_positive_source_verdict506
#print axioms complete_mixed_positive_excludes_only_the_already_guarded_same_cell_clash506
#print axioms check_original_mixed_frame_is_exact_for_the_given_source_capture506
#print axioms complete_mixed_source_frame_keeps_the_original_capture_distinct_from_existence506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.CompleteInterfaceFixture506
