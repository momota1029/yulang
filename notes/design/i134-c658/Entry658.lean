import EntryFrames658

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

theorem root_written : EntryReadWritten files q.path root := by
  let mb : Block := atBlock 0
  have d : ModWritten mb "h" := (direct_mod_exact _ _).mp (by cbv)
  have yes : mb.text.startsWith "mod " = true := by rw [starts622]; decide
  have no : mb.text.startsWith "use " = false := by rw [starts622]; decide
  refine ⟨⟨"e","e",rfl,rfl⟩,rfl,⟨blocks,entry_frame,?_,rfl⟩,?_,?_,?_⟩
  ·
    have mod1 : (atBlock 1).text.startsWith "mod " = false := by rw [starts622]; decide
    have use1 : (atBlock 1).text.startsWith "use " = false := by rw [starts622]; decide
    change [mb] = ([mb,atBlock 1] ++ (blocks.drop 2)).takeWhile _
    simp only [List.cons_append,List.nil_append,List.takeWhile_cons,yes,mod1,use1,
      Bool.true_or,Bool.false_or,Bool.false_eq_true,ite_true,ite_false]
  · change Corresponds (ChildWritten files) ([mb].filter (·.text.startsWith "mod ")) [directChild]
    simp only [List.filter_cons,List.filter_nil,yes,ite_true]
    exact ⟨⟨d,rfl,rfl,rfl,child_frame⟩,True.intro⟩
  · change Corresponds UseWritten ([mb].filter (·.text.startsWith "use ")) []
    simp only [List.filter_cons,List.filter_nil,no,Bool.false_eq_true,ite_false]
    exact True.intro
  · refine ⟨by simp [root],?_,?_,?_,?_⟩
    · intro c mem
      change c ∈ [directChild] at mem
      cases List.mem_singleton.mp mem
      decide
    · intro c mem b hb
      change c ∈ [directChild] at mem
      cases List.mem_singleton.mp mem
      change b ∈ [C657Fallback.fromChild] at hb
      cases List.mem_singleton.mp hb
      rw [starts622]; decide
    · intro _ impossible; exact (List.not_mem_nil impossible).elim
    · change blocks.drop 1 ≠ []; nofun

theorem root_read : readEntry files q.path = some root :=
  (direct_entry_exact _ _ _).mpr root_written

#print axioms entry_frame
#print axioms root_read
end C658Raw
