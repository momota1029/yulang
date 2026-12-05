import OccurrenceGuard659
import AttachmentDomain659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "../i134-c656/fixtures/ordinary-kept.yu"
private def child := include_str "../i134-c656/fixtures/ingress-public.yu"
private def files (x y : String) : List OriginalFile :=
  [⟨"e.yu",x.toUTF8⟩,⟨"h.yu",y.toUTF8⟩]
private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let q : OriginalOccurrence := ⟨"e.yu",15⟩
  let badRow : OriginalOccurrence := ⟨"e.yu",14⟩
  let after : OriginalOccurrence := ⟨"e.yu",16⟩
  let noRoster := files raw "enum z = t\n"
  let some g := runGraph noRoster q | throw (IO.userError "missing empty-roster source graph")
  require "empty roster raw report rejects both adjacent ordinals in the same authored file"
    (g.receipts.isEmpty && checkGraph noRoster q g &&
      (runGraph noRoster badRow).isNone && !checkGraph noRoster badRow g &&
      (runGraph noRoster after).isNone && !checkGraph noRoster after g)
  let bad := files raw (child.replace "our x.v" "our x.z")
  let some j := runJoint bad q | throw (IO.userError "missing static result")
  let some b := runGraph bad q | throw (IO.userError "raw source graph must remain independently readable")
  require "actual raw row graph cannot be attached to a static-rejected original decision"
    (checkGraph bad q b && j.rows.isNone && checkJoint bad q j &&
      !checkJoint bad q {j with rows := some b})
  let good := files raw child
  let some normal := runJoint good q | throw (IO.userError "missing ordinary joint result")
  let some normalRow := normal.rows | throw (IO.userError "missing ordinary graph")
  require "ordinary attachment and separately read raw graph agree at their admitted ordinal"
    (checkGraph good q normalRow && checkJoint good q normal && (runJoint good badRow).isNone)
