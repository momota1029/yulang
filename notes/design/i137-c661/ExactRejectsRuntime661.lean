import ExactRejects661

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Terminal661 I137Prefix661

private def ensure (label : String) (good : Bool) : IO Unit := do
  unless good do throw (IO.userError label)
  IO.println ("PASS " ++ label)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "specify the exact fixture directory")
  let read (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")
  let winner ← read "winner"
  let spare ← read "1-my-extra"
  ensure "exact frozen winner and spare are the same kernel proof files"
    (winner == I136.auditWinner.bytes && spare == I136.auditBad.bytes)
  let originalPacket : Pilot650 := .staticRejected [I136.auditFault651]
  for (name,left,line) in [("open-block-comment",commentPrefix661,auditedCallLine661),
      ("reserved-argument",originalBefore661,malformedText661)] do
    let fixture ← read name
    let e := variantEntry661 left line
    let bundle := variantBundle661 left line
    ensure (name ++ ": entire exact fixture is the kernel mutation, old accepts, new returns none")
      (fixture == e.bytes &&
        I136.runPilot651 bundle I136.auditSite651 == some originalPacket &&
        I136.checkPilot651 bundle I136.auditSite651 originalPacket &&
        (runPilot661 bundle I136.auditSite651).isNone &&
        !checkPilot661 bundle I136.auditSite651 originalPacket)
  let extra ← read "extra-space"
  let line := "my answer  = ({slot: wind released}).render (cobalt::blue)"
  let e := variantEntry661 originalBefore661 line
  let bundle := variantBundle661 originalBefore661 line
  ensure "entire spaced fixture equals the original plus its one gap change, accepts exact packet"
    (extra == e.bytes &&
      (I136.runPilot651 bundle I136.auditSite651).isNone &&
      runPilot661 bundle I136.auditSite651 == some originalPacket &&
      checkPilot661 bundle I136.auditSite651 originalPacket)
