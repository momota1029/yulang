import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (bodies surface spanRows494 spanOrigins494 spanRoots494)
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open Checker408 (Problem)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (liftProblem FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

theorem exact_site_reads_second_clause_and_second_argument_not_the_first498 :
    (readG06OriginalLocation498 sourceProblem498 sourceFrame498 originalSixth498).map
      G06OriginalSite498.key =
      some ⟨0,0,0,8,1,144,1,[61,89,1],8,(2,5,8),[(1,4,7),(2,5,8)],[]⟩ ∧
    (readG06OriginalLocation498 sourceProblem498 sourceFrame498 {originalSixth498 with whereArgument := 0}).isSome = false ∧
    (readG06OriginalLocation498 sourceProblem498 sourceFrame498 {originalSixth498 with clauseIndex := 0}).isSome = false := by
  decide +kernel

theorem all_real_where_arguments_keep_their_own_three_mode_reads498 :
    All₂ (WhereArg sourceProblem498.old.state.core.current.ordinary
      (authoredRegistry sourceProblem498.old.state.core.current).constructors
      (interpretation sourceProblem498.old.state.core.current.environment.source.snapshot)
      exactSite498.frame.names.input) exactSite498.child.demand.arguments exactSite498.clause.arguments := by
  exact a_checked_g06_literal_clause_keeps_the_original_child_arguments498 exactSite498 (by decide +kernel)

theorem missing_ordinary_bounds_cannot_be_invented_by_current_placements498 :
    checkG06LiteralWhereArguments498 spanRows494 sourceFrame498.names.input secondClause498.arguments = false ∧
    checkG06LiteralWhereArguments498 bothBounds498 sourceFrame498.names.input secondClause498.arguments = true := by
  decide +kernel

#print axioms every_actual_open_site_is_returned_from_its_own_location498
#print axioms exact_location_does_not_modify_the_given_authored_frame498
#print axioms g06_actual_child_keeps_the_literal_original_clause_ordinal498
#print axioms a_g06_literal_variable_child_argument_is_the_real_lexical_capture498
#print axioms g06_literal_variable_at_valid_bounds_is_a_where_read498
#print axioms check_g06_literal_where_arguments_exact498
#print axioms read_g06_literal_where_arguments_in_original_order498
#print axioms a_checked_g06_literal_clause_keeps_the_original_child_arguments498
#print axioms exact_site_reads_second_clause_and_second_argument_not_the_first498
#print axioms all_real_where_arguments_keep_their_own_three_mode_reads498
#print axioms missing_ordinary_bounds_cannot_be_invented_by_current_placements498
#print axioms a_literal_where_read_needs_its_own_capture_bounds498
#print axioms original_variable_clause_checker_iff_source_correlated_reads498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
