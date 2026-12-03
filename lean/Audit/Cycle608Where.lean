import Yulang.GeneralDeclarativeI65I74SurfaceA2S5WhereSettlement608

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596
open SurfaceA1Goal570 (key)
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000

def whereStageControls608 : IO Unit := do
  let some (closed,.equalClosed a) := readSettlement checkRose.text.toByteArray 11
    | throw (IO.userError "actual original matching clause did not settle")
  let some (bad,.closed actual expected false) := readAfterWrite wrongAzure.text.toByteArray 11
    | throw (IO.userError "actual original mismatch lost its child write")
  let some (captured,cap@(.capture binder ctor)) := readSettlement releaseStone.text.toByteArray 11
    | throw (IO.userError "actual output-only variable was not bound by settlement")
  if a != key 2 || actual != key 2 || expected != key 3 ||
      closed.outputSlot != bad.outputSlot || closed.writerOwner != bad.writerOwner ||
      (readSettlement wrongAzure.text.toByteArray 11).isSome ||
      binder != key 7+1 || ctor != key 3 || binder == captured.input.whereSite.id ||
      cap.lookup binder != some ctor || (cap.lookup captured.input.whereSite.id).isSome ||
      (readSettlement keepsRec.text.toByteArray 11).isSome ||
      (readSettlement inspectsRec.text.toByteArray 11).isSome ||
      (readSettlement ambiguous.text.toByteArray 12).isSome then
    throw (IO.userError "post-write where controls selected a wrong meaning or address")
  IO.println "PASS original matching, mismatching, output-only capture, no-demand/recursive/ambiguous where controls"

#eval whereStageControls608
#print axioms exact_child_post_write_discharges_only_its_written_where
#print axioms unchanged_scoped_original_post_where_holds

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
