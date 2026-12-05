import FallbackObserved

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
open I133

namespace C657Fallback
set_option maxRecDepth 24000
set_option maxHeartbeats 50000000
set_option cbv.maxSteps 9500000
attribute [local cbv_eval] String.contains_char_eq

def exactBlocks : List Block := [
  ⟨"mod h;",⟨"e.yu",0,0,6⟩⟩,
  ⟨"role V 'x 'y:\n    our x.v: 'y -> str",⟨"e.yu",1,8,44⟩⟩,
  ⟨"struct A 'r { f: () -> ['r] bool }",⟨"e.yu",2,46,80⟩⟩,
  ⟨"act E:\n    our o: () -> bool",⟨"e.yu",3,82,110⟩⟩,
  ⟨"my f () = E::o()",⟨"e.yu",4,112,128⟩⟩,
  ⟨"my x = A { f: f }",⟨"e.yu",5,130,147⟩⟩,
  ⟨"my a = true\nmy b = ({w: \\z -> \"ok\"}).v (x)",⟨"e.yu",6,149,191⟩⟩]
def exactRoot : ReadEntry :=
  ⟨entry,exactBlocks.take 1,[⟨"h",⟨"e.yu",0,0,6⟩,child,[fromChild]⟩],[],exactBlocks.drop 1⟩
def actualCall : Block := ⟨"my b = ({w: \\z -> \"ok\"}).v (x)",⟨"e.yu",7,161,191⟩⟩
def actualParts : CallParts655 := ⟨"b","{w: \\z -> \"ok\"}","v","x"⟩
def actualFront : Frontier655 := ⟨exactRoot,actualCall,actualParts⟩
def actualTerminal : UpperTerminal655 := slots655 actualCall actualParts (.field ⟨"w","z","ok"⟩)
def actualBindings : ImplMethods := ⟨⟨"V",⟨"h.yu",0,9,10⟩⟩,2,[⟨"v",⟨"h.yu",0,39,40⟩⟩]⟩
def actualMethods : LoadedMethods := ⟨[⟨⟨"V",⟨"e.yu",1,13,14⟩⟩,2,⟨"v",⟨"e.yu",1,32,33⟩⟩,false⟩],[actualBindings]⟩
def actualStatic : UpperStatic655 := ⟨actualTerminal,actualMethods,[]⟩

theorem exact_root_read : readEntry files q.path = some exactRoot := by cbv

theorem exact_front_read : readFrontier655 files q = some actualFront := by
  have c : checkedCallBlock exactRoot q = some actualCall := by cbv
  have p : parseParts655 actualCall.text = some actualParts := by cbv
  simp only [readFrontier655,Option.bind_eq_bind,Option.bind_some,exact_root_read,c,p,actualFront] <;> rfl

theorem exact_static_read : readUpperStatic655 files exactRoot q = some actualStatic := by
  have t : readTerminal655 exactRoot q = some actualTerminal := by cbv
  have m : readOriginalMethods exactRoot = some actualMethods := by cbv
  have n : actualMethods.tokens.all (checksName files) = true := by cbv
  have d : methodFaults actualMethods = some [] := by cbv
  simp only [readUpperStatic655,Option.bind_eq_bind,Option.bind_some,t,m,n,d,actualStatic,ite_true] <;> rfl

#print axioms exact_front_read
#print axioms exact_static_read
end C657Fallback
