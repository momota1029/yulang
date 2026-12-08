import Yulang.I146CheckedClosureLedgerC698
import Yulang.I146ClosureLedgerComparisonsC698
open Yulang.I146.C698.Shared.Assembly
open Yulang.I144
open C690.Fragment (Program)
open C690.Controls (both echo strip strip2)
#print axioms Yulang.I146.C698.Shared.Assembly.original_closure_drop_was_unsound
#print axioms Yulang.I146.C698.Shared.Assembly.audited_keeps_bad_closure_unselected
#print axioms Yulang.I146.C698.Shared.Assembly.audited_both_unchanged
#print axioms Yulang.I146.C698.Shared.Assembly.audited_both_models
#print axioms Yulang.I146.C698.Shared.Assembly.discarded_good_typed
#print axioms Yulang.I146.C698.Shared.Assembly.discarded_good_emits
#print axioms Yulang.I146.C698.Shared.Assembly.unused_open_call_typed
#print axioms Yulang.I146.C698.Shared.Assembly.broad_candidate_still_not_total
#print axioms Yulang.I146.C698.Shared.Assembly.audited_replays_families
#print axioms Yulang.I146.C698.Shared.Assembly.audited_scalar_ground
#guard (auditedDisplay (Program.ground (n := 1) both)).isSome
#guard (auditedDisplay (Program.ground (n := 1) echo)).isSome
#guard (auditedDisplay (Program.ground (n := 1) strip)).isSome
#guard (auditedDisplay (Program.ground (n := 1) strip2)).isSome
#guard (auditedDisplay (Program.family (s := 1) C690.Controls.send)).isSome
#guard (auditedDisplay (Program.family (s := 1) C693.Structural.RecordGap.raw)).isSome
#guard (auditedDisplay (Program.family (s := 1) C692.PolyControls.escapingInput)).isSome
#guard (auditedDisplay (Program.family (s := 1) Yulang.I145.C697.Tail.Actual.input)).isSome
