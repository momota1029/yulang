import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectExamples609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5 PreHead
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

def childlessRootControls609 : IO Unit := do
  let some keep := readDirectRoot keepsRec.text.toByteArray 11
    | throw (IO.userError "actual recursive Keep failed the no-demand gate")
  let some direct := readDirectRoot Examples.actualDirect609.text.toByteArray 4
    | throw (IO.userError "actual direct output failed the no-demand gate")
  if keep.seat.implOwner != 9 || direct.seat.implOwner != 2 ||
      !keep.row.declaration.associated.isEmpty || direct.row.declaration.associated.length != 1 ||
      (readDirectRoot inspectsRec.text.toByteArray 11).isSome ||
      (readDirectRoot ambiguous.text.toByteArray 12).isSome ||
      (readDirectRoot checkRose.text.toByteArray 11).isSome ||
      (readDirectRoot Inspect.Examples.emptyChild604.text.toByteArray 12).isSome then
    throw (IO.userError "the no-where branch confused a written demand, ambiguity, or real eligible output")
  IO.println "PASS no-where reads of solved recursive Keep and direct literal, excluding demand, ambiguity and recursive stop"

#eval childlessRootControls609
#print axioms actual_childless_guard_recovers_the_original_no_where_declaration
#print axioms unchanged_scoped_original_childless_root_holds
#print axioms i116_original_no_child_selection_reaches_the_actual_guarded_declaration
#print axioms Examples.actual_direct_file_has_original_scope
#print axioms Examples.actual_direct_recursive_item_reaches_its_childless_source
#print axioms Examples.actual_keep_recursive_item_reaches_the_same_childless_boundary

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
