import ComponentDefs

open C656Fixture C656ProducePacket C656Slices
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643 I133


namespace C656UpperComponents
set_option maxRecDepth 36000
set_option cbv.maxSteps 17000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

theorem row_written : BoundRowWritten655 entry terminal row := by
  refine ⟨pickBlock 10,"x","A","f","f",pickBlock 7,"A","r","f",pickBlock 9,"f",
    .operation "E" "o",some (pickBlock 8,"E","o"),?_,?_,?_,?_,rfl,?_,?_,?_,rfl,?_⟩
  · cbv
  · cbv
  · cbv
  · exact ⟨rfl,by cbv⟩
  · decide
  · decide
  · intro loc found
    cases Option.some.inj found
    decide
  · exact ⟨cut_argument,cut_declBinder,cut_fieldBinder,cut_ctorName,cut_callback,cut_family,cut_operation⟩

theorem row_read : readBoundRow655 entry terminal = some row :=
  (bound_row_exact655 _ _ _).mpr row_written

theorem member_read : readLocatedChoice655 entry terminal = some chosen := by
  apply (located_choice_exact655 _ _ _).mpr
  refine ⟨(upper_choice_exact655 _ _ _).mp (by cbv),?_⟩
  intro token inList
  simp only [chosen,MemberChoice655.tokens,List.mem_cons,List.not_mem_nil,or_false] at inList
  rcases inList with rfl | rfl
  · exact cut_memberName
  · exact cut_memberBody


end C656UpperComponents
