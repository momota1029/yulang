import Yulang.I146RowResidualIRC698
import Yulang.I146GroupSharedTailC698
import Yulang.I146StructuralPortAssemblyC698
import Yulang.I146AutoCallbackModelsC698
import Yulang.I146OrdinaryAssemblyModelsC698
import Yulang.I146OrdinaryFamilyBridgeC698
import Yulang.I146CommonFamilyAssemblyTestsC698
open Yulang.I146.C698.Shared.IR
open Yulang.I146.C698.Shared.Assembly
open Yulang.I144
#print axioms Yulang.I146.C698.Shared.IR.eval_from_row
#print axioms Yulang.I146.C698.Shared.IR.fold_append
#print axioms Yulang.I146.C698.Shared.IR.capture_union
#print axioms Yulang.I146.C698.Shared.IR.residual_append
#print axioms Yulang.I146.C698.Shared.IR.residual_no_keys
#print axioms Yulang.I146.C698.Shared.IR.fold_residual
#print axioms Yulang.I146.C698.Shared.IR.flatten_exact
#print axioms Yulang.I146.C698.Shared.IR.own_visible_removed
#print axioms Yulang.I146.C698.Shared.IR.other_visible_preserved
#print axioms Yulang.I146.C698.Shared.IR.piece_read_exact
#print axioms Yulang.I146.C698.Shared.IR.render_pieces_exact
#print axioms Yulang.I146.C698.Shared.IR.render_exact
#print axioms Yulang.I146.C698.Shared.IR.group_pieces
#print axioms Yulang.I146.C698.Shared.IR.group_exact
#print axioms Yulang.I146.C698.Shared.IR.formal_bound
#print axioms Yulang.I146.C698.Shared.IR.solved_group_joins
#print axioms Yulang.I146.C698.Shared.Assembly.auto_callback_checked
#print axioms Yulang.I146.C698.Shared.Assembly.port_quantifiers
#print axioms Yulang.I146.C698.Shared.Assembly.auto_callback_actual_all_models
#print axioms Yulang.I146.C698.Shared.Assembly.denied_ast_keeps_no_public_result
#print axioms Yulang.I146.C698.Shared.Assembly.fresh_centers
#print axioms Yulang.I146.C698.Shared.Assembly.ordinary_name_interp
#print axioms Yulang.I146.C698.Shared.Assembly.lift_ordinary_code
#print axioms Yulang.I146.C698.Shared.Assembly.simple_draft_fields
#print axioms Yulang.I146.C698.Shared.Assembly.ordinary_draft_models
#print axioms Yulang.I146.C698.Shared.Assembly.real_ordinary_ledger
#print axioms Yulang.I146.C698.Shared.Assembly.compare_above_cut
#print axioms Yulang.I146.C698.Shared.Assembly.actual_old_preview
#print axioms Yulang.I146.C698.Shared.Assembly.ordinary_family_emitter_same
#print axioms Yulang.I146.C698.Shared.Assembly.real_family_replay_with_display
#print axioms Yulang.I146.C698.Shared.Assembly.ordinary_family_replays
#print axioms Yulang.I146.C698.Shared.Assembly.replay_send
#print axioms Yulang.I146.C698.Shared.Assembly.replay_captured_record
#print axioms Yulang.I146.C698.Shared.Assembly.replay_escaping_poly
#print axioms Yulang.I146.C698.Shared.Assembly.replay_callback
#guard (presentation C690.Controls.send.table C690.Controls.send.ast).isSome
#guard (presentation C693.Structural.RecordGap.raw.table C693.Structural.RecordGap.raw.ast).isSome
#guard (presentation C692.PolyControls.escapingInput.table C692.PolyControls.escapingInput.ast).isSome
#guard (presentation Yulang.I145.C697.Tail.Actual.input.table Yulang.I145.C697.Tail.Actual.input.ast).isSome
#guard (group groupExample).isSome
#guard (group splitExample).isNone
