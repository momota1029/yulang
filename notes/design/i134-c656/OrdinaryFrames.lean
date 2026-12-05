import OrdinaryClean
import OrdinarySpelling

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C656FramedFiles C656OrdinaryData C656OrdinaryBytes C656OrdinaryFrames
namespace C656OrdinaryLoader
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

theorem entry_windows : ∀ b ∈ entryBlocks, IsOriginalBlock entryFile b :=
  (all_prepend entry_window0 (all_prepend entry_window1 (all_prepend entry_window2 (all_prepend entry_window3 (all_prepend entry_window4 (all_prepend entry_window5 (all_prepend entry_window6 (all_prepend entry_window7 (all_prepend entry_window8 (all_prepend entry_window9 (all_prepend entry_window10 (all_prepend entry_window11 (all_prepend entry_window12 (all_prepend entry_window13 (all_prepend entry_window14 (fun _ (impossible : _ ∈ ([] : List Block)) => (List.not_mem_nil impossible).elim))))))))))))))))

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
    exact entry_windows

theorem child_windows : ∀ b ∈ childBlocks, IsOriginalBlock childFile b := by
  intro b h
  simp only [childBlocks,List.mem_cons,List.not_mem_nil,or_false] at h
  subst b
  exact child_window0

theorem child_spelling :
    childText = "\n\n".intercalate (childBlocks.map (·.text)) ++ "\n" := by rfl

theorem child_offset_tape : checkOffsetTape656 childBlocks 0 0 = true := by cbv

theorem child_frame : BlocksWritten childFile childBlocks := by
  change BlocksWritten ⟨"h.yu",childText.toUTF8⟩ childBlocks
  exact framed_blocks "h.yu" childText
    ("\n\n".intercalate (childBlocks.map (·.text))) childBlocks
    child_spelling rfl (by decide) child_clean child_offset_tape child_windows

end C656OrdinaryLoader
