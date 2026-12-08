import Yulang.I146MonomorphicArgumentCounterexampleC699
import Yulang.I146AffineSubstitutionC699
import Yulang.I146MonomorphicClosureRunnerC699
import Yulang.I146MonomorphicRepairControlsC699
import Yulang.I146MonomorphicPendingTypedC699
open Yulang.I146.C699.Local.Monomorphic
open Yulang.I144.C690.Fragment (Program)
#print axioms Yulang.I146.C699.Local.Monomorphic.passes_old_candidate
#print axioms Yulang.I146.C699.Local.Monomorphic.unsound_beta_actual_draft
#print axioms Yulang.I146.C699.Local.Monomorphic.call_uses_bound
#print axioms Yulang.I146.C699.Local.Monomorphic.identity_cannot_supply_both
#print axioms Yulang.I146.C699.Local.Monomorphic.bad_left_cannot_match_pair
#print axioms Yulang.I146.C699.Local.Monomorphic.invalid_generated_outcome_has_no_type
#print axioms Yulang.I146.C699.Local.Monomorphic.actual_checked_candidate_was_unsound
#print axioms Yulang.I146.C699.Local.Monomorphic.once_iff
#print axioms Yulang.I146.C699.Local.Monomorphic.no_affine_capture_lam
#print axioms Yulang.I146.C699.Local.Monomorphic.no_affine_capture_let_rhs
#print axioms Yulang.I146.C699.Local.Monomorphic.once_app_right
#print axioms Yulang.I146.C699.Local.Monomorphic.once_double_direct_false
#print axioms Yulang.I146.C699.Local.Monomorphic.retained_usage_not_affine
#print axioms Yulang.I146.C699.Local.Monomorphic.old_bad_never_exposed
#print axioms Yulang.I146.C699.Local.Monomorphic.id_application_floor
#print axioms Yulang.I146.C699.Local.Monomorphic.two_calls_floor
#print axioms Yulang.I146.C699.Local.Monomorphic.id_value_in_context
#print axioms Yulang.I146.C699.Local.Monomorphic.let_calls_minimum
#print axioms Yulang.I146.C699.Local.Monomorphic.same_results_with_let
#print axioms Yulang.I146.C699.Local.Monomorphic.let_source_exact
#print axioms Yulang.I146.C699.Local.Monomorphic.checked_distinguishes_value_let_from_lambda_parameter
#print axioms Yulang.I146.C699.Local.Monomorphic.both_code_preserved
#print axioms Yulang.I146.C699.Local.Monomorphic.returned_correlated_lambda_preserved
#print axioms Yulang.I146.C699.Local.Monomorphic.family_unchanged
#print axioms Yulang.I146.C699.Local.Monomorphic.monomorphic_uses_one_widened_pair
#print axioms Yulang.I146.C699.Local.Monomorphic.repaired_source_is_not_rejected
#guard (restrictedDisplay (Program.ground (n := 1) bad)).isNone
#guard (restrictedDisplay (Program.ground (n := 1) throughValueLet)).isSome
#guard (restrictedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
#guard (restrictedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.escapingReturning)).isSome
