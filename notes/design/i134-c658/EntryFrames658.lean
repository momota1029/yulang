import EntryChecks658
import Spelling658

open C658Raw C656FramedFiles
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Raw
set_option maxRecDepth 27000
set_option cbv.maxSteps 15000000
set_option maxHeartbeats 78000000
attribute [local cbv_eval] String.contains_char_eq

theorem entry_frame : BlocksWritten entryFile blocks := by
  change BlocksWritten ⟨"e.yu",entryText.toUTF8⟩ blocks
  refine framed_blocks "e.yu" entryText
    ("\n\n".intercalate (blocks.map (·.text))) blocks ?_ ?_ ?_ ?_ ?_ ?_
  · exact spelling
  · rfl
  · intro h
    cases h
  · exact clean_entry
  · exact block_tape
  · change ∀ b ∈ blocks, IsOriginalBlock entryFile b
    exact consistent_entry

theorem child_frame : BlocksWritten childFile childBlocks := by
  change BlocksWritten ⟨"h.yu",childText.toUTF8⟩ childBlocks
  refine framed_blocks "h.yu" childText ("\n\n".intercalate (childBlocks.map (·.text))) childBlocks
    rfl rfl (by decide) ?_ (by cbv) ?_
  · intro t mem
    change t ∈ [C657Fallback.fromChild.text] at mem
    cases List.mem_singleton.mp mem
    exact (cleanScan_spec _).mp (by cbv)
  · intro b mem
    change b ∈ [C657Fallback.fromChild] at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,by decide,by decide,by cbv⟩


#print axioms entry_frame
#print axioms child_frame
end C658Raw
