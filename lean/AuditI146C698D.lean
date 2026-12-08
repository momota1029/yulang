import Yulang.I145UnknownCallC698
import Yulang.I145FrameRenameC698
import Yulang.I145FrameUseC698
import Yulang.I146SharedTailC698
import Yulang.I146CheckedHeadTailC698
import Yulang.I146CallbackSliceC698
import Yulang.I146CallHandlerModelsC698
import Yulang.I146SaturatedSchemeC698
import Yulang.I146ActualCallbackFullC698
open Yulang.I146.C698.Shared
#print axioms Yulang.I145.C698.Relation.need_at_fresh_slot
#print axioms Yulang.I145.C698.Relation.app_witness_exact
#print axioms Yulang.I145.C698.Relation.materialized_call_exact
#print axioms Yulang.I145.C698.Relation.need_eval_rename
#print axioms Yulang.I145.C698.Relation.needs_eval_rename
#print axioms Yulang.I145.C698.Relation.frame_fits_rename
#print axioms Yulang.I145.C698.Relation.generalized_changed_rename
#print axioms Yulang.I145.C698.Relation.frame_body_rename
#print axioms Yulang.I145.C698.Relation.move_injective_below
#print axioms Yulang.I145.C698.Relation.framed_readback_renames
#print axioms Yulang.I145.C698.Relation.reused_frame
#print axioms Yulang.I145.C698.Relation.variable_frame_at
#print axioms Yulang.I145.C698.Relation.fresh_variable_application
#print axioms Yulang.I145.C698.Relation.clone_captures_fixed
#print axioms Yulang.I145.C698.Relation.clones_by_disjoint_uses
#print axioms Yulang.I146.C698.Shared.visible_member
#print axioms Yulang.I146.C698.Shared.captureHead_union
#print axioms Yulang.I146.C698.Shared.heads_eval
#print axioms Yulang.I146.C698.Shared.extend_eval
#print axioms Yulang.I146.C698.Shared.shared_tail_exact
#print axioms Yulang.I146.C698.Shared.shared_tail_with_arms
#print axioms Yulang.I146.C698.Shared.residual_distributes
#print axioms Yulang.I146.C698.Shared.once_saturated
#print axioms Yulang.I146.C698.Shared.protected_not_visible
#print axioms Yulang.I146.C698.Shared.known_key_still_distinct
#print axioms Yulang.I146.C698.Shared.all_lengths_visible
#print axioms Yulang.I146.C698.Shared.raw_head_subset
#print axioms Yulang.I146.C698.Shared.checked_contract
#print axioms Yulang.I146.C698.Shared.checked_absent_without_permission
#print axioms Yulang.I146.C698.Shared.portArrow_eval
#print axioms Yulang.I146.C698.Shared.port_bounds
#print axioms Yulang.I146.C698.Shared.port_models_at_values
#print axioms Yulang.I146.C698.Shared.unit_slice_eval
#print axioms Yulang.I146.C698.Shared.checked_unit_ports
#print axioms Yulang.I146.C698.Shared.callback_slice_checked
#print axioms Yulang.I146.C698.Shared.actual_callback_slice_all_rows
#print axioms Yulang.I146.C698.Shared.callback_is_in_candidate
#print axioms Yulang.I146.C698.Shared.exact_call_shape
#print axioms Yulang.I146.C698.Shared.call_handler_minimum_family
#print axioms Yulang.I146.C698.Shared.return_relay_handler
#print axioms Yulang.I146.C698.Shared.lambda_relay_models
#print axioms Yulang.I146.C698.Shared.saturated_code_eval
#print axioms Yulang.I146.C698.Shared.checked_saturated_quantifiers
#print axioms Yulang.I146.C698.Shared.actual_callback_typed
#print axioms Yulang.I146.C698.Shared.full_callback_verified
#print axioms Yulang.I146.C698.Shared.full_callback_actual_models
#print axioms Yulang.I146.C698.Shared.permission_ast_no_type
#guard (checked [71] (rowSliceCode [71])).isSome
#guard (checked [72] (rowSliceCode [71])).isNone
#guard (checked [71] (resultCode [71])).isSome
#guard (checked [] (resultCode [71])).isNone
