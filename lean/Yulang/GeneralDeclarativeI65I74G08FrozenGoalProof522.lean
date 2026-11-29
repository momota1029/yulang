import Yulang.GeneralDeclarativeI65I74G08FinitePlain521
import Yulang.GeneralDeclarativeI65I74G08FiniteNominal521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521

set_option maxHeartbeats 39000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

/-- I-106: compose, without redefining, the eight fixed C521 clauses.
The local contracts do not require a new global producer. They use the
independently supplied actual ledger, authored view and body of the
frozen statement; none of these assumptions is silently discharged. -/
theorem fixed_G08_closes_with_the_original_SourceSupply521_premise522 : G08Goal := by
  intro _ p s
  refine ⟨checkFinitePlain521 p s,checkFiniteNominal521 p,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r w checked
    exact (the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521 p s r).mp ⟨w,checked⟩
  · intro r actual
    exact (the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521 p s r).mpr actual
  · intro r w checked
    exact (the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521 p r).mp ⟨w,checked⟩
  · intro r actual
    exact (the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521 p r).mpr actual
  · intro r j m fit
    exact the_fixed_plain_meaning_holds_at_every_original_coordinate_in_every_old_fit521 j m fit
  · intro r j m fit
    exact the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521 j m fit
  · intro r j b attached forest
    exact (every_fixed_plain_attachment_keeps_its_whole_named_inputs_and_the_original_where_and_B6_stream521
      j b attached forest).1
  · intro r j b attached forest
    exact (every_fixed_nominal_attachment_keeps_its_original_B6_stream_without_overwriting_its_prepared_ends521
      j b attached forest).1

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
