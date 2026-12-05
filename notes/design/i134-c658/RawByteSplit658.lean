import RawData658

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Raw
set_option maxRecDepth 38000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

private theorem entry_split : entryText = sharedText ++ (finalBlock.text ++ "\n") := rfl
private theorem old_split : C656OrdinaryData.entryText = sharedText ++ oldTail := rfl

theorem bytes : entryFile.bytes = rawPrefix ++ rawTail := by
  change entryText.toUTF8 = _
  rw [entry_split]
  rfl

theorem old_bytes :
    C656OrdinaryData.entryFile.bytes = rawPrefix ++ oldTail.toUTF8 := by
  change C656OrdinaryData.entryText.toUTF8 = _
  rw [old_split]
  rfl

theorem prefix_length : rawPrefix.size = 543 := by decide
theorem length : entryFile.bytes.size = 574 := by
  rw [bytes,ByteArray.size_append,prefix_length]
  decide


#print axioms bytes
#print axioms old_bytes
end C658Raw
