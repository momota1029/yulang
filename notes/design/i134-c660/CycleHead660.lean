import CycleData660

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

theorem child_head_written : HeadWritten cyclicFile cyclicBlock actualHead := by
  refine ⟨hText,hHead,by cbv,by cbv,rfl,?_,?_⟩
  · change sliceWritten cyclicFile ⟨"h.yu",0,0,28⟩ "our impl V ({n: 'a}) (A 'r):"
    exact ⟨rfl,by decide,by decide,by cbv⟩
  · change sliceWritten cyclicFile ⟨"h.yu",0,24,26⟩ "'r"
    exact ⟨rfl,by decide,by decide,by cbv⟩

theorem child_head : readHead cyclicFile cyclicBlock = some actualHead :=
  (head_exact _ _ _).mpr child_head_written
theorem roster : readLoadedHeads cycleRoot actualArgument = [actualHead] := by
  simp only [readLoadedHeads,cycleRoot,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change ([cyclicBlock].filterMap (readHead cyclicFile)).filter (fun h => h.head.nominal == "A") = _
  simp [child_head,actualHead,packetHead,hHead]

theorem cycle_guarded : guardedInput files q = some cycleInput := by
  simp only [guardedInput,readInput,Option.bind_eq_bind,entry_read,argument_read,
    Option.bind_some,roster,cycleInput]
  have fresh : FreshHead actualHead := by decide
  simp [fresh]

#print axioms child_head
#print axioms cycle_guarded

end C660
