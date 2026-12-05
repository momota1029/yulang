import NegativeHeadLex

open C656OrdinaryData C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C657
set_option maxRecDepth 39000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

theorem exact_roster (s : Side) : readLoadedHeads (variantRoot s) actualArgument = heads s := by
  simp only [readLoadedHeads,variantRoot,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases s
  · change ([hidBlock].filterMap (readHead (file .hidden))).filter (fun h => h.head.nominal == "A") = heads .hidden
    simp [read_hid,heads,hidHead,packetHead,hHead]
  · change ([ourAt 0 0,pubAt 1 49].filterMap (readHead (file .ourPub))).filter (fun h => h.head.nominal == "A") = heads .ourPub
    simp [read_our0,read_pub1,heads,ourHead,pubHead,packetHead,hHead]
  · change ([pubAt 0 0,ourAt 1 49].filterMap (readHead (file .pubOur))).filter (fun h => h.head.nominal == "A") = heads .pubOur
    simp [read_pub0,read_our1,heads,ourHead,pubHead,packetHead,hHead]

theorem exact_guarded (s : Side) : guardedInput (files s) q = some (inp s) := by
  simp only [guardedInput,readInput,Option.bind_eq_bind,variant_read,variant_argument,
    Option.bind_some,exact_roster,inp]
  cases s <;> cbv

theorem variant_sites (s : Side) : staticChildSites (variantRoot s) =
    (blocks s).map fun b => (file s,b) := by
  cases s <;> cbv


#print axioms exact_roster
#print axioms exact_guarded
end C657
