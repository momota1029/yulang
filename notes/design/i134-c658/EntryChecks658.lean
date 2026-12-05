import Raw658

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

def cleanScan : List Char → Bool
  | [] => true
  | [x] => x != '\n'
  | x::y::rest => (x != '\n' || y != '\n') && cleanScan (y::rest)

theorem cleanScan_spec (s : List Char) : cleanScan s = true ↔ CleanBlock622 s := by
  induction s with
  | nil => simp [cleanScan,CleanBlock622]
  | cons x rest ih =>
    cases rest with
    | nil => simp [cleanScan,CleanBlock622]
    | cons y rest => simp [cleanScan,CleanBlock622,ih]

theorem clean_entry : ∀ t ∈ blocks.map (·.text), CleanBlock622 t.toList := by
  intro t mt
  obtain ⟨b,bIn,rfl⟩ := List.mem_map.mp mt
  rcases List.mem_append.mp bIn with pre | post
  · exact C656OrdinaryLoader.entry_clean _ (List.mem_map.mpr ⟨b,List.mem_of_mem_take pre,rfl⟩)
  · cases List.mem_singleton.mp post
    exact (cleanScan_spec _).mp (by cbv)

private theorem pre_bounds_check :
    prefixBlocks.all (fun b => decide (b.origin.hi ≤ 543)) = true := by cbv

theorem pre_bounds : ∀ b ∈ prefixBlocks, b.origin.hi ≤ 543 := by
  intro b h
  exact of_decide_eq_true (List.all_eq_true.mp pre_bounds_check b h)

theorem consistent_entry : ∀ b ∈ blocks, IsOriginalBlock entryFile b := by
  intro b h
  rcases List.mem_append.mp h with pre | post
  · exact prefix_cut (C656OrdinaryLoader.entry_windows b (List.mem_of_mem_take pre)) (pre_bounds b pre)
  · cases List.mem_singleton.mp post
    exact body_window

theorem block_tape : checkOffsetTape656 blocks 0 0 = true := by cbv


#print axioms clean_entry
#print axioms consistent_entry
#print axioms block_tape
end C658Raw
