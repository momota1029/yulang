import CycleHead660

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C660
set_option maxRecDepth 30000
set_option maxHeartbeats 45000000
set_option cbv.maxSteps 11000000
attribute [local cbv_eval] String.contains_char_eq

theorem raw_rows : readRowImplMethods cyclicFile cyclicBlock = some childMethod := by cbv

theorem static_child_read : readStaticChild (cyclicFile,cyclicBlock) = some childMethod := by
  simp only [readStaticChild,child_head,raw_rows] <;> rfl

theorem child_sites : staticChildSites cycleRoot = [(cyclicFile,cyclicBlock)] := by cbv

#print axioms raw_rows
#print axioms static_child_read

end C660
