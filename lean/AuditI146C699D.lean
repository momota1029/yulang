import Yulang.I146GroundScopeBasicsC699
import Yulang.I146GroundScopeWalkC699
import Yulang.I146GroundInterpretC699
import Yulang.I146GroundEffectRulesC699
import Yulang.I146GroundDataRulesC699
import Yulang.I146GroundAllSuccessfulModelsC699
import Yulang.I146GroundCheckedAllModelsC699
import Yulang.I146GroundScopeControlsC699
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local (correlatedDisplay)
open Yulang.I144.C690.Fragment (Program)
#print axioms Yulang.I146.C699.Local.GroundScope.safe_mono
#print axioms Yulang.I146.C699.Local.GroundScope.code_mono
#print axioms Yulang.I146.C699.Local.GroundScope.env_mono
#print axioms Yulang.I146.C699.Local.GroundScope.both_safe
#print axioms Yulang.I146.C699.Local.GroundScope.take_left
#print axioms Yulang.I146.C699.Local.GroundScope.take_right
#print axioms Yulang.I146.C699.Local.GroundScope.exact_nil
#print axioms Yulang.I146.C699.Local.GroundScope.safe_var
#print axioms Yulang.I146.C699.Local.GroundScope.code_pure
#print axioms Yulang.I146.C699.Local.GroundScope.env_cons
#print axioms Yulang.I146.C699.Local.GroundScope.rows_bound
#print axioms Yulang.I146.C699.Local.GroundScope.joined_bound
#print axioms Yulang.I146.C699.Local.GroundScope.merged_bound
#print axioms Yulang.I146.C699.Local.GroundScope.arrow_bound
#print axioms Yulang.I146.C699.Local.GroundScope.closed_renamed
#print axioms Yulang.I146.C699.Local.GroundScope.external_bound
#print axioms Yulang.I146.C699.Local.GroundScope.lifted_bound
#print axioms Yulang.I146.C699.Local.GroundScope.field_bounded
#print axioms Yulang.I146.C699.Local.GroundScope.request_bound
#print axioms Yulang.I146.C699.Local.GroundScope.handler_bounds
#print axioms Yulang.I146.C699.Local.GroundScope.piece_subset
#print axioms Yulang.I146.C699.Local.GroundScope.render_pieces_subset
#print axioms Yulang.I146.C699.Local.GroundScope.flat_roles_for_plain
#print axioms Yulang.I146.C699.Local.GroundScope.residual_name_support
#print axioms Yulang.I146.C699.Local.GroundScope.subtract_bound
#print axioms Yulang.I146.C699.Local.GroundScope.ground_visited_bounds
#print axioms Yulang.I146.C699.Local.GroundScope.signature_at
#print axioms Yulang.I146.C699.Local.GroundScope.ground_row_join
#print axioms Yulang.I146.C699.Local.GroundScope.merged_value
#print axioms Yulang.I146.C699.Local.GroundScope.raw_rows_eval
#print axioms Yulang.I146.C699.Local.GroundScope.ground_changed_unused
#print axioms Yulang.I146.C699.Local.GroundScope.earlier_codes_do_not_change
#print axioms Yulang.I146.C699.Local.GroundScope.earlier_context_unchanged
#print axioms Yulang.I146.C699.Local.GroundScope.closed_signature_type_eval
#print axioms Yulang.I146.C699.Local.GroundScope.closed_request_min
#print axioms Yulang.I146.C699.Local.GroundScope.emitted_request_exact
#print axioms Yulang.I146.C699.Local.GroundScope.opened_arm_matches
#print axioms Yulang.I146.C699.Local.GroundScope.ground_handler_join
#print axioms Yulang.I146.C699.Local.GroundScope.min_mutual
#print axioms Yulang.I146.C699.Local.GroundScope.record_code_min
#print axioms Yulang.I146.C699.Local.GroundScope.variant_code_min
#print axioms Yulang.I146.C699.Local.GroundScope.field_code_min
#print axioms Yulang.I146.C699.Local.GroundScope.applied_known_exact
#print axioms Yulang.I146.C699.Local.GroundScope.successful_ground_walk_all_models
#print axioms Yulang.I146.C699.Local.GroundScope.authored_context_exact
#print axioms Yulang.I146.C699.Local.GroundScope.initial_ground_name_bound
#print axioms Yulang.I146.C699.Local.GroundScope.authored_ground_draft_exact
#print axioms Yulang.I146.C699.Local.GroundScope.checked_ground_arm_exact
#print axioms Yulang.I146.C699.Local.GroundScope.checked_ground_arm_principal
#print axioms Yulang.I146.C699.Local.GroundScope.nested_handler_generated
#print axioms Yulang.I146.C699.Local.GroundScope.nested_handler_checks_every_outcome
#print axioms Yulang.I146.C699.Local.GroundScope.wrong_permission_in_actual_source_unselected
#print axioms Yulang.I146.C699.Local.GroundScope.dependent_local_has_a_type
#print axioms Yulang.I146.C699.Local.GroundScope.dependent_local_is_not_a_negative_result
#guard (correlatedDisplay (Program.ground (n := 0) nestedHeads)).isSome
#guard (correlatedDisplay (Program.ground (n := 0) deniedOuter)).isNone
