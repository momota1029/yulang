import OrdinaryArgReadTable

open C656OrdinaryData C656OrdinaryBytes
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C656OrdinaryArgument

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

theorem call_located : CallWritten root q callBlock :=
  ⟨blockAt 14,"my a = [e::t].p ()",callBlock.text,rfl,by cbv,rfl,rfl,rfl,
    entry_cut 15 543 566 "my b = ({n: j a}).v (x)" (by decide) (by decide) (by cbv)⟩

theorem call_decoded : readCall callBlock.text = some writtenCall := by cbv
theorem argument_authored : ArgumentWritten root q actualArgument := by
  refine ⟨callBlock,writtenCall,blockAt 12,"x","A","f","f",blockAt 9,"A","r","f",
    blockAt 11,"f",callbackBody,op,call_located,call_decoded,construction,declaration,callback,operation,
    rfl,by decide,by decide,?_,rfl,?_⟩
  · intro b eq
    cases Option.some.inj eq
    decide
  · unfold ArgumentWindowsWritten
    exact ⟨entry_cut 15 543 566 "my b = ({n: j a}).v (x)" (by decide) (by decide) (by cbv),
      entry_cut 15 564 565 "x" (by decide) (by decide) (by cbv),
      entry_cut 9 407 409 "'r" (by decide) (by decide) (by cbv),
      entry_cut 9 422 424 "'r" (by decide) (by decide) (by cbv),
      entry_cut 12 489 490 "A" (by decide) (by decide) (by cbv),
      entry_cut 11 474 480 "E::o()" (by decide) (by decide) (by cbv),
      entry_cut 10 438 439 "E" (by decide) (by decide) (by cbv),
      entry_cut 10 449 450 "o" (by decide) (by decide) (by cbv)⟩

theorem exact_argument : readArgument root q = some actualArgument :=
  (argument_exact _ _ _).mpr argument_authored

theorem head_authored : HeadWritten childFile hBlock actualHead := by
  refine ⟨hText,hHead,by cbv,by cbv,rfl,?_,?_⟩
  · exact child_cut 0 0 28 hText (by decide) (by decide) (by cbv)
  · exact child_cut 0 24 26 "'r" (by decide) (by decide) (by cbv)

theorem loaded_exact : readLoadedHeads root actualArgument = [actualHead] := by
  have rd := (head_exact _ _ _).mpr head_authored
  simp only [readLoadedHeads,root,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change ([hBlock].filterMap (readHead childFile)).filter (fun h => h.head.nominal == "A") = _
  simp [rd,actualHead,packetHead,hHead]

#print axioms exact_argument
#print axioms head_authored
#print axioms loaded_exact

end C656OrdinaryArgument
