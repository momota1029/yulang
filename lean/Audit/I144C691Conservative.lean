import Yulang.I144CapturedQuoteC691
import Yulang.I144CapturedReceiptsC691
import Yulang.I144CapturedActualC691
import Yulang.I144LegacyReuseC691
import Yulang.I144GroundPrincipalC691
import Yulang.I144EchoReceiptC691
import Yulang.I144ComposedCodeC691
import Yulang.I144ComposedEntryC691
import Yulang.I144ComposedControlsC691
import Yulang.I144ComposedGateC691
import Yulang.I144ComposedValidationC691
import Yulang.I144ScopeSupportC691
import Yulang.I144ClosedLambdaC691
import Yulang.I144OpenBodyC691
import Yulang.I144BoundLambdaC691
import Yulang.I144BinderControlsC691
import Yulang.I144CandidateSafetyC691
import Yulang.I144RemainingBoundaryC691
import Yulang.I144OpenControlC691
import Yulang.I144GeneralizedCaptureC691
import Yulang.I144GroundContrastC691

import Yulang.I144EffectContrastC691
import Yulang.I144ProjectedPendingC691
import Yulang.I144LetRowControlC691
import Yulang.I144SharedParameterC691
import Yulang.I144GeneralizedCallC691
/-! Exact public-source replay of the second C691 proof stage. -/

#print axioms Yulang.I144.C691.CapturedReceipts.left_check
#print axioms Yulang.I144.C691.CapturedReceipts.right_check
#print axioms Yulang.I144.C691.CapturedReceipts.actual_raw
#print axioms Yulang.I144.C691.CapturedReceipts.actual_left
#print axioms Yulang.I144.C691.CapturedActual.both_direct_certificate
#print axioms Yulang.I144.C691.CapturedActual.actual_both_image
#print axioms Yulang.I144.C691.CapturedActual.left_pool_nonsplitting
#print axioms Yulang.I144.C691.CapturedActual.selected_left_nonempty
#print axioms Yulang.I144.C691.CapturedActual.left_one
#print axioms Yulang.I144.C691.CapturedActual.actual_both_principal
#print axioms Yulang.I144.C691.InheritedGround.begin_member
#print axioms Yulang.I144.C691.InheritedGround.fallback_member
#print axioms Yulang.I144.C691.InheritedGround.receipt_image
#print axioms Yulang.I144.C691.InheritedGround.actual_exact_from_receipt
#print axioms Yulang.I144.C691.InheritedGround.principal_from_minimum
#print axioms Yulang.I144.C691.GroundPrincipal.shaped
#print axioms Yulang.I144.C691.GroundPrincipal.actual_principal
#print axioms Yulang.I144.C691.GroundPrincipal.one_weakened
#print axioms Yulang.I144.C691.GroundPrincipal.one_actual_exact
#print axioms Yulang.I144.C691.GroundPrincipal.one_actual_principal
#print axioms Yulang.I144.C691.GroundPrincipal.weakened_one_actual
#print axioms Yulang.I144.C691.GroundPrincipal.strip_source_nonempty
#print axioms Yulang.I144.C691.GroundPrincipal.strip_each_principal
#print axioms Yulang.I144.C691.GroundPrincipal.strip2_each_principal
#print axioms Yulang.I144.C691.EchoReceipt.direct_not_yet
#print axioms Yulang.I144.C691.EchoReceipt.prepared_not_yet
#print axioms Yulang.I144.C691.EchoReceipt.actual_pending
#print axioms Yulang.I144.C691.EchoReceipt.actual_clause
#print axioms Yulang.I144.C691.EchoReceipt.clause_passes
#print axioms Yulang.I144.C691.EchoReceipt.echo_receipt
#print axioms Yulang.I144.C691.EchoReceipt.actual_echo_exact
#print axioms Yulang.I144.C691.EchoReceipt.actual_echo_principal
#print axioms Yulang.I144.C691.Composed.exact_scheme
#print axioms Yulang.I144.C691.Composed.actual_plan
#print axioms Yulang.I144.C691.Composed.actual_principal
#print axioms Yulang.I144.C691.Composed.actual_exact
#print axioms Yulang.I144.C691.Composed.keeps_symbolic
#print axioms Yulang.I144.C691.Composed.off_fragment
#print axioms Yulang.I144.C691.ComposedControls.field_candidate
#print axioms Yulang.I144.C691.ComposedControls.branch_candidate
#print axioms Yulang.I144.C691.ComposedControls.field_actual_principal
#print axioms Yulang.I144.C691.ComposedControls.branch_actual_principal
#print axioms Yulang.I144.C691.ComposedControls.field_missing
#print axioms Yulang.I144.C691.ComposedControls.field_at_bool
#print axioms Yulang.I144.C691.ComposedControls.field_at_int_empty
#print axioms Yulang.I144.C691.ComposedControls.branch_at_bool
#print axioms Yulang.I144.C691.ComposedControls.branch_wrong_guard
#print axioms Yulang.I144.C691.ComposedGate.primitive_exact
#print axioms Yulang.I144.C691.ComposedGate.projected_test
#print axioms Yulang.I144.C691.ComposedGate.confirmed_exact
#print axioms Yulang.I144.C691.ComposedGate.unknown_preserves
#print axioms Yulang.I144.C691.ComposedValidation.field_at_bool_checked
#print axioms Yulang.I144.C691.ComposedValidation.field_at_int_empty
#print axioms Yulang.I144.C691.ComposedValidation.missing_field_empty
#print axioms Yulang.I144.C691.ComposedValidation.nonliteral_guard_checked
#print axioms Yulang.I144.C691.ComposedValidation.wrong_guard_empty
#print axioms Yulang.I144.C691.ComposedValidation.projected_guard_actual
#print axioms Yulang.I144.C691.ComposedValidation.projected_guard_retained
#print axioms Yulang.I144.C691.ComposedValidation.projected_guard_has_no_test
#print axioms Yulang.I144.C691.ScopeSupport.bounded_mono
#print axioms Yulang.I144.C691.ScopeSupport.Agree.empty
#print axioms Yulang.I144.C691.ScopeSupport.Agree.push
#print axioms Yulang.I144.C691.ScopeSupport.Agree.copy
#print axioms Yulang.I144.C691.ScopeSupport.transport
#print axioms Yulang.I144.C691.ScopeSupport.closed_env
#print axioms Yulang.I144.C691.ClosedLambda.exact_scheme
#print axioms Yulang.I144.C691.ClosedLambda.actual
#print axioms Yulang.I144.C691.ClosedLambda.actual_principal
#print axioms Yulang.I144.C691.OpenBody.bindings_push
#print axioms Yulang.I144.C691.BoundLambda.environment_exact
#print axioms Yulang.I144.C691.BoundLambda.exact_scheme
#print axioms Yulang.I144.C691.BoundLambda.actual_plan
#print axioms Yulang.I144.C691.BoundLambda.actual_principal
#print axioms Yulang.I144.C691.BinderControls.actual_binder_plan
#print axioms Yulang.I144.C691.BinderControls.actual_binder_principal
#print axioms Yulang.I144.C691.BinderControls.bound_boolean_allowed
#print axioms Yulang.I144.C691.BinderControls.bound_int_allowed_at_int
#print axioms Yulang.I144.C691.BinderControls.same_captured_boolean_not_allowed_at_int
#print axioms Yulang.I144.C691.BinderControls.effectful_capture_denied_when_passed_directly
#print axioms Yulang.I144.C691.BinderControls.source_binder_has_results
#print axioms Yulang.I144.C691.BinderControls.closed_effectful_actual
#print axioms Yulang.I144.C691.BinderControls.closed_effectful_principal
#print axioms Yulang.I144.C691.CandidateSafety.candidate_rejection
#print axioms Yulang.I144.C691.CandidateSafety.off_fragment
#print axioms Yulang.I144.C691.CandidateSafety.kept_residual_exact
#print axioms Yulang.I144.C691.CandidateSafety.composing_keeps_computed
#print axioms Yulang.I144.C691.CandidateSafety.closed_keeps_computed
#print axioms Yulang.I144.C691.CandidateSafety.bound_keeps_computed
#print axioms Yulang.I144.C691.RemainingBoundary.identity_at
#print axioms Yulang.I144.C691.RemainingBoundary.poly_application
#print axioms Yulang.I144.C691.RemainingBoundary.source_positive
#print axioms Yulang.I144.C691.RemainingBoundary.pending
#print axioms Yulang.I144.C691.RemainingBoundary.actual_candidate_gap
#print axioms Yulang.I144.C691.OpenControl.actual_open_record
#print axioms Yulang.I144.C691.OpenControl.open_record_principal
#print axioms Yulang.I144.C691.OpenControl.bound_record_fits
#print axioms Yulang.I144.C691.OpenControl.actual_open_record_has_type
#print axioms Yulang.I144.C691.OpenControl.top_let_actual
#print axioms Yulang.I144.C691.OpenControl.top_let_principal
#print axioms Yulang.I144.C691.OpenControl.top_positive
#print axioms Yulang.I144.C691.OpenControl.top_negative
#print axioms Yulang.I144.C691.GeneralizedCapture.lambda_exact
#print axioms Yulang.I144.C691.GeneralizedCapture.poly_exact
#print axioms Yulang.I144.C691.GeneralizedCapture.fresh_uses
#print axioms Yulang.I144.C691.GeneralizedCapture.one_identity_instance_not_both
#print axioms Yulang.I144.C691.GeneralizedCapture.identity_no_least
#print axioms Yulang.I144.C691.GroundContrast.field_inhabited
#print axioms Yulang.I144.C691.GroundContrast.branch_pair_inhabited
#print axioms Yulang.I144.C691.GroundContrast.mixed_branch_inhabited
#print axioms Yulang.I144.C691.GroundContrast.field_principal
#print axioms Yulang.I144.C691.GroundContrast.branch_pair_principal
#print axioms Yulang.I144.C691.GroundContrast.mixed_branch_principal
#print axioms Yulang.I144.C691.GroundContrast.absent_field_no_type
#print axioms Yulang.I144.C691.GroundContrast.internal_union_kept
#print axioms Yulang.I144.C691.Composed.branch
#print axioms Yulang.I144.C691.Composed.record
#print axioms Yulang.I144.C691.Composed.field
#print axioms Yulang.I144.C691.ComposedGate.test
#print axioms Yulang.I144.C691.ComposedGate.validate
#print axioms Yulang.I144.C691.OpenBody.letPacket
#print axioms Yulang.I144.C691.OpenBody.callPacket
#print axioms Yulang.I144.C691.OpenBody.field
#print axioms Yulang.I144.C691.OpenBody.compile
#print axioms Yulang.I144.C691.BoundLambda.Plan.scheme
#print axioms Yulang.I144.C691.BoundLambda.candidate

#print axioms Yulang.I144.C691.GeneralizedCapture.pair_closure_readback
#print axioms Yulang.I144.C691.GeneralizedCapture.fresh_local_same_capture
#print axioms Yulang.I144.C691.GeneralizedCapture.captured_row_stays_in_latent_body
#print axioms Yulang.I144.C691.EffectContrast.low_noguard
#print axioms Yulang.I144.C691.EffectContrast.low_not_guard
#print axioms Yulang.I144.C691.EffectContrast.noGuard_check
#print axioms Yulang.I144.C691.EffectContrast.guard_check
#print axioms Yulang.I144.C691.EffectContrast.actual_effect_contrast
#print axioms Yulang.I144.C691.EffectContrast.raw_send_actual_principal
#print axioms Yulang.I144.C691.EffectContrast.old_union_example_original
#print axioms Yulang.I144.C691.ProjectedPending.projected_guard_positive
#print axioms Yulang.I144.C691.ProjectedPending.projected_guard_positive_at_mask
#print axioms Yulang.I144.C691.ProjectedPending.pending_does_not_refute_source
#print axioms Yulang.I144.C691.LetRowControl.actual_let_plan
#print axioms Yulang.I144.C691.LetRowControl.parameter_can_run_after_let
#print axioms Yulang.I144.C691.LetRowControl.external_row_is_not_discarded
#print axioms Yulang.I144.C691.LetRowControl.imported_call_row_is_not_discarded
#print axioms Yulang.I144.C691.LetRowControl.actual_scheme_accepts_the_parameter
#print axioms Yulang.I144.C691.LetRowControl.actual_scheme_principal
#print axioms Yulang.I144.C691.SharedParameter.same_valuation_required
#print axioms Yulang.I144.C691.SharedParameter.first_individually
#print axioms Yulang.I144.C691.SharedParameter.second_individually
#print axioms Yulang.I144.C691.SharedParameter.joint_at_bool_empty
#print axioms Yulang.I144.C691.SharedParameter.joint_at_int_empty
#print axioms Yulang.I144.C691.SharedParameter.joint_at_union_checked
#print axioms Yulang.I144.C691.GeneralizedCall.lexical_call_exact
namespace Yulang.I144.C691.PublishedControls
open C690.Controls
open C690.Fragment (Program)
def count (p : Program 1 1) : Nat := (run p).results.length
def pground (i : Yulang.I142.C677.Input 1) : Program 1 1 := C690.Controls.ground i
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
#guard count (pground echo) == 1
#guard (run (pground echoBad)).isRejected
#guard count (pground strip) == 1
#guard count (pground strip2) == 1
#guard count (pground both) == 2
#guard count (pground one) == 1
#guard count (pground field) == 1
#guard count (pground branchPair) == 1
#guard (run (pground GroundControls.absentField)).isRejected
#guard !(run (pground unionFixture)).isRejected
#guard (BoundLambda.candidate (BinderControls.program true)).results.length == 1
#guard (BoundLambda.candidate RemainingBoundary.program).results.isEmpty
end Yulang.I144.C691.PublishedControls
