import PureTape0
import PureTape1
import PureTape2

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C656FramedFiles
namespace C657Pure
set_option maxRecDepth 24000
set_option cbv.maxSteps 19000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

private theorem all_prepend {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (first : P x) (rest : ∀ v ∈ xs, P v) : ∀ v ∈ x::xs, P v := by
  intro v membership
  rcases List.mem_cons.mp membership with rfl | next
  · exact first
  · exact rest v next

theorem allWindows : ∀ b ∈ entryBlocks, IsOriginalBlock entryFile b :=
  (all_prepend window0 (all_prepend window1 (all_prepend window2 (all_prepend window3 (all_prepend window4 (all_prepend window5 (all_prepend window6 (all_prepend window7 (all_prepend window8 (all_prepend window9 (all_prepend window10 (all_prepend window11 (all_prepend window12 (all_prepend window13 (all_prepend window14 (fun _ (impossible : _ ∈ ([] : List Block)) => (List.not_mem_nil impossible).elim))))))))))))))))

theorem entry_spelling :
    entryText = "\n\n".intercalate (entryBlocks.map (·.text)) ++ "\n" := spelled_entry

theorem entry_offset_tape : checkOffsetTape656 entryBlocks 0 0 = true := by cbv

theorem entry_nonempty : entryBlocks ≠ [] := by
  intro h
  cases h

theorem entry_frame : BlocksWritten entryFile entryBlocks := by
  change BlocksWritten ⟨"e.yu",entryText.toUTF8⟩ entryBlocks
  refine framed_blocks "e.yu" entryText
    ("\n\n".intercalate (entryBlocks.map (·.text))) entryBlocks ?_ ?_ ?_ ?_ ?_ ?_
  · exact entry_spelling
  · rfl
  · exact entry_nonempty
  · exact entry_clean
  · exact entry_offset_tape
  · change ∀ b ∈ entryBlocks, IsOriginalBlock entryFile b
    exact allWindows


end C657Pure
