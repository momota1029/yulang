import Yulang.GeneralDeclarativeI65I74SurfaceWrittenLiteralBoundary589
import Yulang.GeneralDeclarativeI65I74SurfaceSingleCallBoundary589

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S3 S3.Runner588 S3.Acceptance589 Positive

#print axioms original_head_is_unique
#print axioms original_requirements_are_unique
#print axioms one_source_row_determines_all_declaration_fields
#print axioms same_written_scope_determines_all_ordered_registry_rows
#print axioms same_original_context_keeps_registry_and_root_role
#print axioms independent_read_problem_transport
#print axioms original_file_acceptance_iff_authored_reference
#print axioms any_two_authored_references_have_the_same_finite_pair
#print axioms role_at_same_index_has_same_name
#print axioms physical_role_test_is_written_role_name_test
#print axioms complete_visible_ordinals_equal_the_ordered_written_roster
#print axioms root_role_has_a_written_declaration
#print axioms physical_child_coordinates_iff_original_written_where
#print axioms written_wire_and_exact_physical_readback_agree
#print axioms original_file_gate_iff_written_file_reference
#print axioms written_seed_fulfils_the_entire_independent_reference
#print axioms written_keep_fulfils_the_entire_independent_reference
#print axioms actual_seed_with_hand_read_reference_is_accepted
#print axioms actual_keep_with_hand_read_reference_is_accepted
#print axioms editing_an_unselected_literal_leaves_the_same_complete_reference
#print axioms editing_the_selected_child_literal_updates_the_exact_report_only
#print axioms actual_public_gate_distinguishes_selected_from_unselected_literal_edits
#print axioms original_scope_has_only_one_actual_invocation
#print axioms one_file_cannot_admit_positive_pairs_at_distinct_occurrences

#eval [
  checkOriginalFile588 seedFile 10 (.source writtenSeedReport) (.source writtenSeedWire),
  checkOriginalFile588 captureFile 10 (.source writtenKeepReport) (.source writtenKeepWire),
  checkOriginalFile588 unselectedLiteralEdit 10 (.source writtenSeedReport) (.source writtenSeedWire),
  checkOriginalFile588 selectedLiteralEdit 10 (.source selectedLiteralReport) (.source writtenSeedWire),
  checkOriginalFile588 selectedLiteralEdit 10 (.source writtenSeedReport) (.source writtenSeedWire),
  checkOriginalFile588 unselectedLiteralEdit 10 (.source selectedLiteralReport) (.source writtenSeedWire),
  checkOriginalFile588 seedFile 10 (.source selectedLiteralReport) (.source writtenSeedWire)]

#eval ((unselectedLiteralEdit.text,selectedLiteralEdit.text).1.toUTF8.data.toList.zipIdx.filterMap
    fun (b,k) => if seedFile.text.toUTF8.data.toList[k]? = some b then none else some k,
  (selectedLiteralEdit.text.toUTF8.data.toList.zipIdx.filterMap
    fun (b,k) => if seedFile.text.toUTF8.data.toList[k]? = some b then none else some k))
