import Yulang.I144UniversalShadowControlsC695
open Yulang.I144 C695
#print axioms Shadow.obligation_exact
#print axioms ShadowPolicy.chooseWith_covered
#print axioms ShadowPolicy.coversWith
#print axioms Shadow.prepare_covered
#print axioms Shadow.bundle
#print axioms Shadow.annotation_same_view
#print axioms Shadow.explain_same_view
#print axioms Shadow.pending_receipt_kept
#print axioms Shadow.clarify_supported
#print axioms Shadow.kept_ground_residual_authentic
#print axioms Shadow.authentic_pending_refinement
#print axioms Shadow.not_an_answer
#print axioms Shadow.Controls.nested_structurally_supported
#print axioms Shadow.Controls.actual_nested_refinable
#guard Shadow.Controls.clarified NestedFinite.input
#guard (Shadow.explain (n := 1) NestedFinite.input).view.remaining.isSome
#guard (Shadow.explain (n := 1) NestedFinite.input).view.plans.isEmpty
#guard !(Shadow.explain (n := 1) NestedFinite.input).view.rejects
#guard !(Shadow.Controls.clarified Controls.earlyReturned)
#guard !(Shadow.Controls.clarified Controls.contradictionCall)
#guard !(Shadow.Controls.clarified Controls.invariant)
