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

theorem terminal_written : TerminalWritten655 entry q terminal := by
  refine ⟨?_,?_,?_,rfl,cut_receiver,cut_method,cut_argument⟩
  · refine ⟨pickBlock 12,"my a = [e::t].p ()",finalBlock.text,rfl,?_,rfl,rfl,rfl,cut_wholeCall⟩
    cbv
  · exact (parse_parts_exact655 _ _).mp (by cbv)
  · exact (upper_receiver_exact655 _ _).mp (by cbv)

theorem terminal_read : readTerminal655 entry q = some terminal :=
  (terminal_exact655 _ _ _).mpr terminal_written


end C656UpperComponents
