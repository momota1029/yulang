import NegativeHeads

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

theorem method_hid : readStaticChild (file .hidden,hidBlock) = some (mAt 0 0 true) := by cbv
theorem method_our0 : readStaticChild (file .ourPub,ourAt 0 0) = some (mAt 0 0 false) := by cbv
theorem method_pub1 : readStaticChild (file .ourPub,pubAt 1 49) = some (mAt 1 49 false) := by cbv
theorem method_pub0 : readStaticChild (file .pubOur,pubAt 0 0) = some (mAt 0 0 false) := by cbv
theorem method_our1 : readStaticChild (file .pubOur,ourAt 1 49) = some (mAt 1 49 false) := by cbv

theorem variant_methods (s : Side) : readOriginalMethods (variantRoot s) = some (methods s) := by
  open C656OrdinaryStatic in
  have roles : staticRoles (variantRoot s) = _ := roleInputs
  open C656OrdinaryStatic in
  have impls : staticEntryImpls (variantRoot s) = _ := implInputs
  simp only [readOriginalMethods,roles,impls,variant_sites,List.mapM_cons,List.mapM_nil,
    C656OrdinaryStatic.roleRead0,C656OrdinaryStatic.roleRead1,C656OrdinaryStatic.roleRead2,
    C656OrdinaryStatic.roleRead3,C656OrdinaryStatic.implRead0,C656OrdinaryStatic.implRead1,
    C656OrdinaryStatic.implRead2]
  cases s <;> simp only [blocks,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,
    method_hid,method_our0,method_pub1,method_pub0,method_our1] <;> rfl


#print axioms variant_methods
end C657
