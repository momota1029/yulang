import Yulang.I146GroundAssemblyC698
import Yulang.I146GroundAssemblyTestsC698
import Yulang.I146HigherAssemblyC698
import Yulang.I146AllRequiredDisplayC698
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly
open Yulang.I144
open C690.Fragment (Program)
open C690.Controls (both echo strip strip2)
#print axioms Yulang.I146.C698.Shared.Assembly.checked_ground_connection
#print axioms Yulang.I146.C698.Shared.Assembly.echo_generated
#print axioms Yulang.I146.C698.Shared.Assembly.strip_generated
#print axioms Yulang.I146.C698.Shared.Assembly.strip2_generated
#print axioms Yulang.I146.C698.Shared.Assembly.echo_actual_ground_display
#print axioms Yulang.I146.C698.Shared.Assembly.strip_actual_ground_display
#print axioms Yulang.I146.C698.Shared.Assembly.strip2_actual_ground_display
#print axioms Yulang.I146.C698.Shared.Assembly.family_uses_common_display
#print axioms Yulang.I146.C698.Shared.Assembly.gather_split_inverse
#print axioms Yulang.I146.C698.Shared.Assembly.lift_batch_eval
#print axioms Yulang.I146.C698.Shared.Assembly.both_out_has_materialized_captures
#print axioms Yulang.I146.C698.Shared.Assembly.checked_both_actual_models
#print axioms Yulang.I146.C698.Shared.Assembly.family_combined_display
#print axioms Yulang.I146.C698.Shared.Assembly.scalar_ground_combined
#print axioms Yulang.I146.C698.Shared.Assembly.echo_strip_preserved
#guard (combinedDisplay (Program.ground (n := 1) both)).isSome
#guard (combinedDisplay (Program.ground (n := 1) echo)).isSome
#guard (combinedDisplay (Program.ground (n := 1) strip)).isSome
#guard (combinedDisplay (Program.ground (n := 1) strip2)).isSome
#guard (combinedDisplay (Program.ground (n := 1) C690.Controls.echoBad)).isNone
#guard (combinedDisplay (Program.family (s := 1) C690.Controls.send)).isSome
#guard (combinedDisplay (Program.family (s := 1) C693.Structural.RecordGap.raw)).isSome
#guard (combinedDisplay (Program.family (s := 1) C692.PolyControls.escapingInput)).isSome
#guard (combinedDisplay (Program.family (s := 1) Yulang.I145.C697.Tail.Actual.input)).isSome
#guard (combinedDisplay (Program.family (s := 1) noPermission)).isNone
