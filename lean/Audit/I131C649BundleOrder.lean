import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

private def inserts649 (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: tail => (a :: b :: tail) :: (inserts649 a tail).map (b :: ·)

private def perms649 : List α → List (List α)
  | [] => [[]]
  | a :: as => (perms649 as).flatMap (inserts649 a)

private def read649 (dir name path : String) : IO OriginalFile := do
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

/-- Change only the enumeration of the supplied input files. Authored
directives and their order inside each file stay byte-for-byte fixed. -/
def main (args : List String) : IO Unit := do
  let d := args.headD "../notes/design/i131-c648/fixtures"
  let safe ← read649 d "safe-our" "safe.yu"
  let second ← read649 d "second" "second.yu"
  let looping ← read649 d "looping" "looping.yu"
  let released ← read649 d "released" "released.yu"
  let mut total := 0
  for (kind,n) in [("safe",16),("both",17),("k2",17),("where",16),
      ("upper-field",17),("upper-companion",18),("upper-collision",18)] do
    let entry ← read649 d ("entry-" ++ kind) "entry.yu"
    let q : OriginalOccurrence := ⟨entry.path,n⟩
    let xs := [entry,safe,second,looping,released]
    let some base := runPilot648 xs q | throw (IO.userError ("initial fixture outside scope: " ++ kind))
    for files in perms649 xs do
      unless checkPilot648 files q base do
        throw (IO.userError ("bundle enumeration changed the certified output: " ++ kind))
      total := total+1
  unless total == 840 do throw (IO.userError ("unexpected enumeration count: " ++ toString total))
  IO.println s!"PASS {total} bundle-order cases across 7 fixtures; full unchanged qualified output"
