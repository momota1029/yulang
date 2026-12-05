import Raw658

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

namespace C658Raw
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000

private def oldBlock : Block := C656OrdinaryData.entryBlocks[14]'(by decide)

private theorem renderLast (b : Block) :
    "\n\n".intercalate ((prefixBlocks ++ [b]).map (·.text)) =
      "\n\n".intercalate (prefixBlocks.map (·.text)) ++ "\n\n" ++ b.text := by
  rw [List.map_append]
  change "\n\n".intercalate (prefixBlocks.map (·.text) ++ [b.text]) = _
  rw [String.intercalate_append_of_ne_nil (by intro h; cases h) (by intro h; cases h),
    String.intercalate_singleton]

private theorem cancelSuffix {x y z : String} (h : x ++ z = y ++ z) : x = y :=
  String.toList_injective (List.append_cancel_right
    (by simpa only [String.toList_append] using congrArg String.toList h))

private theorem prefixSpelled :
    earlyText = "\n\n".intercalate (prefixBlocks.map (·.text)) ++ "\n\n" := by
  have raw : C656OrdinaryData.entryText = earlyText ++ oldBlock.text ++ "\n" := rfl
  have oldBlocks : C656OrdinaryData.entryBlocks = prefixBlocks ++ [oldBlock] := rfl
  have written := C656OrdinaryLoader.entry_spelling
  rw [oldBlocks,renderLast] at written
  exact cancelSuffix (cancelSuffix (raw.symm.trans written))

theorem spelling : entryText = "\n\n".intercalate (blocks.map (·.text)) ++ "\n" := by
  have read : entryText = earlyText ++ tailBlock.text ++ "\n" := rfl
  change entryText = "\n\n".intercalate ((prefixBlocks ++ [tailBlock]).map (·.text)) ++ "\n"
  rw [renderLast,←prefixSpelled]
  exact read

#print axioms spelling
end C658Raw
