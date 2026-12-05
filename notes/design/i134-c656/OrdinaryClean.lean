import OrdinaryTapeA
import OrdinaryTapeB

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C656FramedFiles C656OrdinaryData C656OrdinaryBytes
namespace C656OrdinaryLoader
set_option maxRecDepth 24000
set_option cbv.maxSteps 19000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

private def cleanScan : List Char → Bool
  | [] => true
  | [x] => x != '\n'
  | x :: y :: ys => (x != '\n' || y != '\n') && cleanScan (y :: ys)
private theorem clean_scan_exact (xs : List Char) : cleanScan xs = true ↔ CleanBlock622 xs := by
  induction xs with
  | nil => simp [cleanScan,CleanBlock622]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cleanScan,CleanBlock622]
    | cons y ys => simp [cleanScan,CleanBlock622,ih]

theorem entry_clean : ∀ t ∈ entryBlocks.map (·.text), CleanBlock622 t.toList := by
  intro t h
  simp only [entryBlocks,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply (clean_scan_exact _).mp; cbv

theorem child_clean : ∀ t ∈ childBlocks.map (·.text), CleanBlock622 t.toList := by
  intro t h
  simp only [childBlocks,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  all_goals apply (clean_scan_exact _).mp; cbv


end C656OrdinaryLoader
