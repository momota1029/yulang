import SlotPrediction662
import Counter662

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662

private def read (dir name path : String) : IO OriginalFile :=
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def test (msg : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

def main (args : List String) : IO Unit := do
  let [old,new] := args | throw (IO.userError "need exact sent fixture directories")
  let winner ← read old "winner" "winner.yu"
  let spare ← read old "1-my-extra" "spare.yu"
  let entry ← read old "entry" "entry.yu"
  let either : OriginalOccurrence := ⟨"entry.yu",21⟩
  let bundle (e : OriginalFile) := [e,winner,spare]
  let alternative ← read new "field-if" "entry.yu"
  let malformed ← read new "field-if-with-reserved-argument" "entry.yu"
  let some baseline := predict662 (bundle entry) either |
    throw (IO.userError "the exact original should generate a comparison")
  test "candidate slot parser keeps exactly the canonical baseline prediction"
    (decide (predictSlot662 (bundle entry) either = some baseline))
  let relative : Expected662 :=
    ⟨⟨either.path,either.row,1145,1198⟩,⟨⟨1157,1180⟩,⟨1180,1183⟩,⟨1184,1198⟩⟩⟩
  test "optional .if field obtains exact original spans, without changing canonical guard"
    (decide (predictSlot662 (bundle alternative) either = some relative) &&
      (predict662 (bundle alternative) either).isNone &&
      (runSealed662 (bundle alternative) either).isNone)
  test "ordinary if else still cannot borrow field-name acceptance"
    ((predictSlot662 (bundle malformed) either).isNone &&
     (runSealed662 (bundle malformed) either).isNone)
  test "two owners still fool only the abstract weaker pair check, not the strong one"
    (weakPair662 splitProbeTarget splitProbeBindings &&
      !compare splitProbeTarget splitProbeBindings (some []) splitProbeWanted)
