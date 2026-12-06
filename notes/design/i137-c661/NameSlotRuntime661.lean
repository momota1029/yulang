import NameSlots661
import Yulang.I137C661Source

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "specify the fixture directory")
  let read (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")
  let base ← read "entry"
  let winner ← read "winner"
  let spare ← read "1-my-extra"
  let some src := String.fromUTF8? base | throw (IO.userError "expected UTF-8")
  let edited := (src.replace ").render (" ").if (").toUTF8
  let files : List OriginalFile :=
    [⟨"entry.yu",edited⟩,⟨"winner.yu",winner⟩,⟨"spare.yu",spare⟩]
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let some pk := lexicalPack files q | throw (IO.userError "static prefix no longer reaches anchor")
  let some (left,line) := sourceSlices files pk.call | throw (IO.userError "exact terminal slice absent")
  let some (.staticRejected ds) := I136.runPilot651 files q |
    throw (IO.userError "expected prior static packet")
  unless base != edited && !ds.isEmpty && pk.call == ⟨"entry.yu",21,1145,1198⟩ &&
      line == "my answer = ({slot: wind released}).if (cobalt::blue)" &&
      I137Prefix661.incomingRoot left.toList && (runPilot661 files q).isNone &&
      I137Terminal661.readsSlotLine line &&
      !I137Terminal661.readsSlotLine "my answer = ({slot: wind released}).if (if else)" do
    throw (IO.userError "slot control differs")
  IO.println "PASS field-slot countercheck: canonical C661 rejects contextual field name; split-slot reader admits field but still rejects malformed argument"
