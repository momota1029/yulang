import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureControls620

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples

/-- Runtime regression against checked-in bytes; proof audits are separate. -/
def checkC620Corpus (d : System.FilePath) : IO Unit := do
  let b ← IO.FS.readBinFile (d / "positive.yu")
  let bs ← IO.FS.readBinFile (d / "swapped.yu")
  let ba ← IO.FS.readBinFile (d / "overlap.yu")
  let bm ← IO.FS.readBinFile (d / "late_mismatch.yu")
  let same := [b == positiveBytes,bs == swappedBytes,ba == overlapBytes,bm == late_mismatchBytes]
  let parse := [decide (decode b = some f),decide (decode bs = some swapped),
    decide (decode ba = some multiple),decide (decode bm = some late)]
  let physical := checkOriginal b 11 report wire
  let corruptions := [forgedWire,droppedWire,reorderedWire,wrongSite,wrongDest,wrongState].map
    (fun w => !checkOriginal b 11 report w)
  let stable := decide (((evaluate bs 11).map fun (r,w) => (r.dict,w.writes.map ClaimedWrite.value)) =
    some (dictionary {s with left:=9,right:=8},[3,2,2]))
  let ambiguity := (evaluate ba 12).isNone
  let mismatch := (evaluate bm 11).isNone
  IO.println s!"exact_bytes={same}; canonical_decodes={parse}; accepted={physical}"
  IO.println s!"mutations_refused={corruptions}; sibling_swap={stable}; overlap={ambiguity}; output_mismatch={mismatch}"
  if !(same ++ parse ++ physical :: corruptions ++ [stable,ambiguity,mismatch]).all id then
    throw (IO.userError "C620 byte corpus regression")

def runC620FromCheckout : IO Unit := do
  let published : System.FilePath := "../notes/handoff/verification/c620"
  let path ← if ← (published / "positive.yu").pathExists then pure published else pure "../fixtures"
  checkC620Corpus path
#eval runC620FromCheckout
