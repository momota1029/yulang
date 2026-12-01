import Yulang.GeneralDeclarativeI65I74G21UniquenessOfPackedCaptureEffects548
import Yulang.GeneralDeclarativeI65I74G21BalancedLocalCaptureEvidence548

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546

theorem exact_prepared_answers_do_not_depend_on_which_finite_local_certificates_were_supplied
    {s : State} {seed : Model} (p q : PreparedLocalCaptureFrame s seed)
    (d e : Nat) (goal : SourceQuery)
    (pSeed : Fits (retainedValueSeedFrame543 s p.kept) seed)
    (qSeed : Fits (retainedValueSeedFrame543 s q.kept) seed)
    (pReady : p.groundCheck d ≠ .unknown) (qReady : q.groundCheck e ≠ .unknown) :
    answerPreparedLocalCapture p d goal = answerPreparedLocalCapture q e goal := by
  apply there_is_only_one_exact_decision_for_an_actual_original_query s seed goal
  · exact a_prepared_locally_certified_frame_answers_only_for_the_actual_old_source p d goal pSeed pReady
  · exact a_prepared_locally_certified_frame_answers_only_for_the_actual_old_source q e goal qSeed qReady

theorem exact_balanced_local_answers_do_not_depend_on_the_certified_preprocessed_view
    {s : State} {seed : Model} (p q : PreparedBalancedLocalCapture s seed)
    (d e : Nat) (goal : SourceQuery)
    (pSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (qSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s q.views) q.frame.kept) seed)
    (pReady : p.frame.groundCheck d ≠ .unknown) (qReady : q.frame.groundCheck e ≠ .unknown) :
    answerBalancedLocalCapture p d goal = answerBalancedLocalCapture q e goal := by
  apply there_is_only_one_exact_decision_for_an_actual_original_query s seed goal
  · exact the_balanced_local_certificates_answer_the_original_source_without_a_separate_table p d goal pSeed pReady
  · exact the_balanced_local_certificates_answer_the_original_source_without_a_separate_table q e goal qSeed qReady

end Yulang.G21OriginalKind535.FixedEffect545
