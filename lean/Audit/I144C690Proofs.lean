import Yulang.I144LiveEvidenceC690

namespace Yulang.I144.C690.ProofAudit
open Yulang.I144.C690.LiveEvidence
open Yulang.I144.C690.Controls
open Yulang.I144.C690

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
#guard unitCode.isSome
#guard pairCode.isSome
#guard nestedCode.isSome
#guard runAt (.lit .bool) [.bool] == "checked"
#guard runAt (.lit .bool) [.int] == "empty here"
#guard runAt pureUnionArgument [.bool,.int] == "checked"
#guard runAt pureUnionArgument [.bool] == "empty here"
#guard runAt (.pair (.lit .bool) (.lit .bool)) [.bool] == "pending"

#print axioms Rejection.fixed_rejection_safe
#print axioms Rejection.unhandled_models
#print axioms Rejection.returned_up_sound
#print axioms ActualGap.family_unit_actual
#print axioms ActualGap.fixed_exact_counterexample
#print axioms ActualGap.fixed_principal_counterexample
#print axioms FamilySemantics.legacy_exact
#print axioms FamilySemantics.pair
#print axioms FamilySemantics.variant
#print axioms FamilySemantics.pure_branch
#print axioms FamilyComposition.returned_principal
#print axioms FamilyComposition.returns_on_composition
#print axioms LocalExactness.exact_closed_ground
#print axioms LocalExactness.actual_family_exact
#print axioms CaptureTransport.typing_refines
#print axioms CaptureTransport.closed_weakening
#print axioms LetComposition.fixed_capture_value_let
#print axioms LetComposition.computed_let_minimum
#print axioms LetComposition.one_capture_two_uses
#print axioms ApplicationComposition.exact
#print axioms ApplicationComposition.no_silent_call
#print axioms SymbolicApplication.original_models
#print axioms SymbolicApplication.has_model_iff
#print axioms ValuationObstruction.program_in_F
#print axioms ValuationObstruction.positive_typed
#print axioms ValuationObstruction.negative_has_no_result
#print axioms ValuationObstruction.no_entry_exact
#print axioms ValuationObstruction.no_entry_principal
#print axioms IndexedResumption.exact_models
#print axioms IndexedResumption.accepts_iff_nonempty
#print axioms IndexedResumption.discharge
#print axioms FiniteApplication.constant_eval
#print axioms FiniteApplication.center_exact
#print axioms FiniteApplication.actual_arrow
#print axioms FiniteApplication.run
#print axioms LiveEvidence.actual_captured_let
#print axioms LiveEvidence.captured_tuple_with_explicit_plan
end Yulang.I144.C690.ProofAudit
