import Yulang.I144BoundaryEvidenceC690

namespace Yulang.I144.C690.CompositionAudit
open Yulang.I144.C690.ResidualControls
open Yulang.I144.C690

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
#guard (ResidualExecution.run sharedTable same (atShared [.bool,.int])).label == "checked"
#guard (ResidualExecution.run sharedTable same (atShared [.bool])).label == "empty here"
#guard (ResidualExecution.run splitTable different (atSplit [.bool] [.int])).label == "checked"
#guard (ResidualExecution.run splitTable different (atSplit [.int] [.bool])).label == "empty here"
#guard (ResidualExecution.run sharedTable nestedCall (atShared [.bool,.int])).label == "empty here"
#guard (ResidualExecution.run sharedTable (.app (leaf 0) (.pair (.lit .bool) (.lit .int)))
  (atShared [.bool,.int])).label == "valuation pending"
#guard (ResidualExecution.run splitTable wrongHead (atSplit [.bool] [.int])).label == "source pending"

#print axioms ResidualComposition.compile
#print axioms ResidualComposition.call
#print axioms ResidualComposition.source_models
#print axioms ResidualGate.immediate_exact
#print axioms ResidualGate.primitive_eval
#print axioms ResidualGate.test
#print axioms ResidualExecution.returned_exact
#print axioms ResidualExecution.empty_refutes_only_current
#print axioms ResidualControls.checked_shared_jointly
#print axioms ResidualControls.shared_cannot_choose_by_use
#print axioms ResidualControls.split_exact_control
#print axioms ResidualControls.immediate_effect_cannot_become_a_pure_argument
#print axioms ResidualControls.pair_with_different_heads_retains_both
#print axioms ResidualCoverage.covers
#print axioms ResidualCoverage.principal_all_models
#print axioms ResidualDecisionCoverage.fully_grounded
#print axioms FreshRowProjection.local_elimination_exact
#print axioms FreshRowProjection.falsely_identified_rows_lose_a_model
#print axioms RecordComposition.record_minimum
#print axioms RecordComposition.first_required
#print axioms RecordComposition.field_minimum
#print axioms RecordComposition.missing_field_untypable
#print axioms BindingConstructors.lambda_scheme
#print axioms BindingConstructors.identity_scheme
#print axioms BindingConstructors.request_scheme
#print axioms HandlerComposition.canonical_action
#print axioms HandlerComposition.arm_minima
#print axioms BoundaryEvidence.union_fixture_pending_with_model
#print axioms BoundaryEvidence.strip_and_strip2_exact_models
#print axioms BoundaryEvidence.unused_argument_row_weakening
#print axioms BoundaryEvidence.field_sees_first_label
#print axioms BoundaryEvidence.field_missing_label

end Yulang.I144.C690.CompositionAudit
