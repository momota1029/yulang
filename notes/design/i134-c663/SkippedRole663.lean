import AllocationLaw663

open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open C660 AuthoredPair663

namespace SkippedRole663

/-- Moving physical rows by a different *excluded* declaration cannot
be detected by comparing only the allocator's graph id. Each original
bundle still needs its own receipt for the source occurrence. -/
theorem count_exactly_controls_id {files files' : List OriginalFile} {q q' : OriginalOccurrence}
    {a b : PreludePacket} (ha : PreludeOriginWritten files q a)
    (hb : PreludeOriginWritten files' q' b) :
    a.graph.actualItem = b.graph.actualItem ↔ a.lexical.length = b.lexical.length := by
  have h₁ := (authored_graph_index663 ha).1
  have h₂ := (authored_graph_index663 hb).1
  omega

private def shifted := include_str "fixtures/skipped-role.yu"

def main : IO Unit := do
  let some a := runPrelude (files before) (site 15) | throw (IO.userError "missing previous bundle")
  let some b := runPrelude (files shifted) (site 16) | throw (IO.userError "missing extra-role bundle")
  unless a.lexical.length == 7 && b.lexical.length == 7 &&
    a.source == b.source && a.graph.actualItem == 28 && b.graph.actualItem == 28 do
    throw (IO.userError "different normalized retained source")
  let some old := readEntry (files before) (site 15).path | throw (IO.userError "first entry")
  let some new := readEntry (files shifted) (site 16).path | throw (IO.userError "second entry")
  let some l := old.core.getLast? | throw (IO.userError "first terminal calls")
  let some r := new.core.getLast? | throw (IO.userError "second terminal calls")
  unless l.text == r.text && l.origin.row + 1 == r.origin.row &&
    l.origin.lo + 46 == r.origin.lo && l.origin.hi + 46 == r.origin.hi do
    throw (IO.userError s!"unexpected physical change {repr l.origin} {repr r.origin}")
  unless (runPrelude (files shifted) (site 15)).isNone &&
    (runPrelude (files before) (site 16)).isNone do
    throw (IO.userError "crossed source occurrence admitted")
  IO.println s!"PASS same retained source and id 28; original terminal calls shifted {repr l.origin} → {repr r.origin}"

end SkippedRole663

#eval SkippedRole663.main

#print axioms SkippedRole663.count_exactly_controls_id
