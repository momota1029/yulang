import Yulang.GeneralDeclarativeI65I74G21VisibleFramePreflight544
import Yulang.GeneralDeclarativeI65I74G21ActualMixedVisibleFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 17000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Fits)

def originalWrongVisibleKinds544 : State :=
  let b := realMixedOriginalFrame544 (.var 15) (.base .int)
  {b with current := {b.current with visible :=
    [mixedSeedLeft544 (.var 15),⟨51,31,9,[.row (.var 5),.value (.base .int)]⟩]}}

theorem false_on_rows_does_not_mean_a_counterfit_when_actual_visible_values_conflict544 :
    preflightMixedVisible544 (realMixedOriginalFrame544 (.base .int) (.base .unit)) =
       .inconsistentRigidValue ∧
    ¬ ∃ m, Fits (realMixedOriginalFrame544 (.base .int) (.base .unit)) m := by
  constructor
  · rfl
  · exact visible_preflight_only_reports_inconsistency_when_the_original_fit_is_impossible544 (Or.inr rfl)

theorem compatible_nonidentical_written_values_request_seed_instead_of_fabricating_a_fit544 :
    preflightMixedVisible544 (realMixedOriginalFrame544 (.var 15) (.base .int)) =
      .requiresSeed (unionPairInclusions542 mixedRequiredVisiblePairs544,[actualRetainedSourceAtom543],
        actualVisibleLeafObligations544 (.var 15) (.base .int)) := rfl

theorem structural_visible_argument_kind_conflict_is_not_an_unsupported_value544 :
    preflightMixedVisible544 originalWrongVisibleKinds544 = .incompatibleWrittenViews ∧
      ¬ ∃ m, Fits originalWrongVisibleKinds544 m :=
  ⟨rfl,visible_preflight_only_reports_inconsistency_when_the_original_fit_is_impossible544 (Or.inl rfl)⟩

theorem a_written_value_variable_against_a_row_dependent_shape_remains_outside_the_checker544 :
    preflightMixedVisible544 (realMixedOriginalFrame544
      (.var 15) (.arrow (.base .int) (.var 42) (.base .int) .empty)) = .outsideCompiler := rfl

end Yulang.G21OriginalKind535.Actual.Cyclic537
