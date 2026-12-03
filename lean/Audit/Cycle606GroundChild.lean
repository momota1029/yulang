import Yulang.GeneralDeclarativeI65I74SurfaceA2S5GroundChild606
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Ground.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples

def readyRowControls : IO Unit := do
  let some ordinary := readSoleOrdinaryChild checkRose.text.toByteArray 11
    | throw (IO.userError "the original positive source did not recover its typed child")
  let some wrongExpected := readSoleOrdinaryChild wrongAzure.text.toByteArray 11
    | throw (IO.userError "a wrong expected output prefiltered the same original child")
  if ordinary.attempt != wrongExpected.attempt || ordinary.row != wrongExpected.row ||
      ordinary.attempt.implOwner != 5 || ordinary.attempt.implOrdinal != 0 ||
      ordinary.row.source != 5 || ordinary.row.ordinal != 0 then
    throw (IO.userError "ordinary choice or original typed payload changed with expected output")
  let b := ambiguous.text.toByteArray
  let some (.ordinaryProbe (.inspected _ (.named _ _ _) attempts)) := guardOriginalFirstProbe b 12
    | throw (IO.userError "duplicate fixture did not reach ordinary ground inspection")
  if (attempts.filter Attempt.affirmed).length != 2 ||
      (readSoleOrdinaryChild b 12).isSome then
    throw (IO.userError "physically distinct matching children collapsed to one receipt")
  if (readSoleOrdinaryChild inspectsRec.text.toByteArray 11).isSome ||
      (readSoleOrdinaryChild emptyChild604.text.toByteArray 12).isSome ||
      (readSoleOrdinaryChild keepsRec.text.toByteArray 11).isSome then
    throw (IO.userError "a stop, non-demand or empty child emitted a typed-child receipt")
  IO.println "PASS original typed child unchanged by wrong output, genuine duplicates stay multiple, and stop/no-demand/empty child emit no receipt"

#eval readyRowControls

#print axioms original_single_ground_child_supplies_its_actual_typed_source_row
#print axioms computed_child_receipt_certifies_its_own_written_payload

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Ground.Examples
