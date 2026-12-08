import Yulang.I144FiniteDecisionsC692
import Yulang.I144OpenValidationC692
import Yulang.I144PolyValidationC692
import Yulang.I144OuterValidationC692
import Yulang.I144ValidationControlsC692
import Yulang.I144PolyWitnessC692
import Yulang.I144PolyWitnessProofC692
import Yulang.I144PolyWitnessCompileC692
import Yulang.I144PolyReturnC692
import Yulang.I144PolyReturnEntryC692
import Yulang.I144EscapingControlsC692
import Yulang.I144FamilyResidualC692
import Yulang.I144FamilyReplayC692
import Yulang.I144WitnessGateC692
import Yulang.I144EscapeValidationC692
import Yulang.I144WitnessControlsC692
import Yulang.I144FamilyModelControlsC692

#print axioms Yulang.I144.C692.Finite.Scalar.equivalent
#print axioms Yulang.I144.C692.Finite.confirmed_source
#print axioms Yulang.I144.C692.ValidationControls.root_int_checked
#print axioms Yulang.I144.C692.ValidationControls.root_int_empty_here
#print axioms Yulang.I144.C692.ValidationControls.requested_argument
#print axioms Yulang.I144.C692.ValidationControls.bound_argument_checked
#print axioms Yulang.I144.C692.ValidationControls.wrong_argument_only_unsuitable
#print axioms Yulang.I144.C692.ValidationControls.unknown_row_keeps_model
#print axioms Yulang.I144.C692.ValidationControls.same_fiber_has_type
#print axioms Yulang.I144.C692.ValidationControls.retained_effectful_capture
#print axioms Yulang.I144.C692.ValidationControls.unused_good_rhs_checked
#print axioms Yulang.I144.C692.ValidationControls.unused_bad_rhs_is_not_skipped
#print axioms Yulang.I144.C692.PolyWitness.binds_push
#print axioms Yulang.I144.C692.Escape.scheme_exact
#print axioms Yulang.I144.C692.Escape.actual_principal
#print axioms Yulang.I144.C692.Escape.actual_exact
#print axioms Yulang.I144.C692.Escape.keeps_symbolic
#print axioms Yulang.I144.C692.Escape.reject_safe
#print axioms Yulang.I144.C692.EscapeControls.escaping_actual
#print axioms Yulang.I144.C692.EscapeControls.escaping_principal
#print axioms Yulang.I144.C692.EscapeControls.escaping_inhabited
#print axioms Yulang.I144.C692.EscapeControls.twice_actual
#print axioms Yulang.I144.C692.EscapeControls.two_picks_admitted
#print axioms Yulang.I144.C692.EscapeControls.two_picks_keep_capture
#print axioms Yulang.I144.C692.EscapeControls.delayed_typed
#print axioms Yulang.I144.C692.EscapeControls.g_call
#print axioms Yulang.I144.C692.EscapeControls.two_lets_typed
#print axioms Yulang.I144.C692.EscapeControls.two_lets_still_pending
#print axioms Yulang.I144.C692.EscapeControls.two_lets_is_real_gap
#print axioms Yulang.I144.C692.FamilyResidual.interpret_declaration
#print axioms Yulang.I144.C692.FamilyResidual.interpret_table
#print axioms Yulang.I144.C692.FamilyResidual.source_exact
#print axioms Yulang.I144.C692.FamilyResidual.specialized_exact
#print axioms Yulang.I144.C692.FamilyReplay.closed_image
#print axioms Yulang.I144.C692.FamilyReplay.actual_checked
#print axioms Yulang.I144.C692.FamilyReplay.unavailable_preserves
#print axioms Yulang.I144.C692.FamilyReplay.realized_pending_model
#print axioms Yulang.I144.C692.Finite.WitnessGate.checked_source
#print axioms Yulang.I144.C692.Finite.WitnessGate.actual_selection
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.actual_exposed_value
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.bool_witness_works
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.int_witness_unsuitable_at_bool
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.int_witness_works_at_int
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.opaque_purity_pending
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.same_bool_fiber_inhabited
#print axioms Yulang.I144.C692.Finite.WitnessGate.Controls.both_values_checked
#print axioms Yulang.I144.C692.FamilyModelControls.actual_nested_residual
#print axioms Yulang.I144.C692.FamilyModelControls.nested_residual_exact
#print axioms Yulang.I144.C692.FamilyModelControls.source_model_at_bool
#print axioms Yulang.I144.C692.FamilyModelControls.specialized_original_model
#print axioms Yulang.I144.C692.FamilyModelControls.shared_center_syntactic_identity
#print axioms Yulang.I144.C692.Finite.checkType
#print axioms Yulang.I144.C692.Finite.openCode
#print axioms Yulang.I144.C692.Finite.polyCode
#print axioms Yulang.I144.C692.Finite.letCode
#print axioms Yulang.I144.C692.Finite.validate
#print axioms Yulang.I144.C692.PolyWitness.applyPacket
#print axioms Yulang.I144.C692.PolyWitness.polyCall
#print axioms Yulang.I144.C692.PolyWitness.computed
#print axioms Yulang.I144.C692.PolyWitness.compile
#print axioms Yulang.I144.C692.PolyReturn.generalized
#print axioms Yulang.I144.C692.Escape.candidate
#print axioms Yulang.I144.C692.Escape.Plan.scheme
#print axioms Yulang.I144.C692.FamilyResidual.packet
#print axioms Yulang.I144.C692.FamilyReplay.candidate
#print axioms Yulang.I144.C692.FamilyReplay.replay
#print axioms Yulang.I144.C692.Finite.WitnessGate.chosen
#print axioms Yulang.I144.C692.Finite.WitnessGate.evaluate

namespace Yulang.I144.C692.PublicControls
open C691
open C690.Fragment (Program)
open Yulang.I143.C689
open Finite (Decision)
def counts {i : Program s n} (out : Escape.Outcome i) := out.results.length
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
#guard (Outer.run PolyControls.former).results.length == 1
#guard (Outer.run PolyControls.escaping).results.isEmpty
#guard counts (Escape.candidate PolyControls.escaping) == 1
#guard counts (Escape.candidate EscapeControls.twoLets) == 0
#guard ValidationControls.good.label == "checked"
#guard ValidationControls.unsuitable.label == "argument unsuitable"
#guard ValidationControls.unavailable.label == "model pending"
#guard ((Finite.checkType (.base .int) (.base .bool)).map Decision.answer) == some false
#guard ((Finite.checkType (.union (.base .int) (.base .bool)) (.union (.base .bool) (.base .int))).map Decision.answer) == some true
end Yulang.I144.C692.PublicControls
