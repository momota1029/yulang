import PureReadTable
import OrdinaryArgument

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Pure
set_option maxRecDepth 34000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def callBlock : Block := ⟨"my b = ({n: j a}).v (x)",⟨"e.yu",15,541,564⟩⟩
def actualArgument : ArgumentRead :=
  packet callBlock (atBlock 12) (atBlock 9) (atBlock 11)
    C656OrdinaryArgument.writtenCall "x" "A" "f" "f" "r" .pure none

def input : InputRead := ⟨actualArgument,[C656OrdinaryArgument.actualHead]⟩

theorem call_located : CallWritten root q callBlock :=
  ⟨atBlock 14,"my a = [e::t].p ()",callBlock.text,rfl,by cbv,rfl,rfl,rfl,
    entry_cut 15 541 564 "my b = ({n: j a}).v (x)" (by decide) (by decide) (by cbv)⟩

theorem argument_authored : ArgumentWritten root q actualArgument := by
  refine ⟨callBlock,C656OrdinaryArgument.writtenCall,atBlock 12,"x","A","f","f",
    atBlock 9,"A","r","f",atBlock 11,"f",.pure,none,call_located,
    C656OrdinaryArgument.call_decoded,construction,declaration,callback,?_,rfl,by decide,by decide,?_,rfl,?_⟩
  · rfl
  · intro x h; contradiction
  · unfold ArgumentWindowsWritten
    exact ⟨entry_cut 15 541 564 "my b = ({n: j a}).v (x)" (by decide) (by decide) (by cbv),
      entry_cut 15 562 563 "x" (by decide) (by decide) (by cbv),
      entry_cut 9 407 409 "'r" (by decide) (by decide) (by cbv),
      entry_cut 9 422 424 "'r" (by decide) (by decide) (by cbv),
      entry_cut 12 487 488 "A" (by decide) (by decide) (by cbv),
      entry_cut 11 474 478 "true" (by decide) (by decide) (by cbv),True.intro⟩

theorem exact_argument : readArgument root q = some actualArgument :=
  (argument_exact _ _ _).mpr argument_authored

theorem guarded_read : guardedInput bundle q = some input := by
  have h : readLoadedHeads root actualArgument = [C656OrdinaryArgument.actualHead] :=
    C656OrdinaryArgument.loaded_exact
  simp only [guardedInput,readInput,Option.bind_eq_bind,exact_root,Option.bind_some,exact_argument,h,input]
  cbv

theorem pure_ingress_uses_same_header :
    SourceIngress bundle q input ∧ input.argument.body.lower = [] ∧
      input.argument.operationDecl = none ∧ input.loaded = [C656OrdinaryArgument.actualHead] :=
  ⟨(source_ingress_exact _ _ _).mp guarded_read,rfl,rfl,rfl⟩

#print axioms pure_ingress_uses_same_header
end C657Pure
