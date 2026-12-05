import NegativeMethodLex

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657
set_option maxRecDepth 46000
set_option maxHeartbeats 95000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

private theorem sole_original_candidate {s : Side} {m : I133.ImplMethods}
    {ff : OriginalFile} {b : Block} {h : HeadRead}
    (site : matchingOriginalRow (staticChildSites (variantRoot s)) m = [(ff,b)])
    (raw : readOriginalWhere ff b = some (h,[]))
    (recognized : h.head.nominal = "A" ∧ FreshHead h ∧ h.head.role = "V") :
    readOneWhereCandidate (variantRoot s) roleInventory actualArgument m = some ⟨h,[],m⟩ := by
  have role : (unique (rolesNamed roleInventory "V")).any
      (fun r => r.arity == 2 && r.declaration.method == "v") = true := by cbv
  have fixedRole : (unique (rolesNamed roleInventory h.head.role)).any
      (fun r => r.arity == 2 && r.declaration.method == actualArgument.call.method) = true := by
    rw [recognized.2.2]
    exact role
  have nom : h.head.nominal = actualArgument.nominal := by
    rw [recognized.1]
    decide
  have fresh : FreshHead h := recognized.2.1
  have picked : unique (matchingOriginalRow (staticChildSites (variantRoot s)) m) = some (ff,b) :=
    (unique_exact _ _).mpr site
  simp [readOneWhereCandidate,picked,raw,nom,fresh,fixedRole]

private theorem rawMethod_hid :
    readRowImplMethods (file .hidden) hidBlock = some (mAt 0 0 true) := by
  simpa only [readStaticChild,read_hid] using method_hid

private theorem where_hid :
    readOriginalWhere (file .hidden) hidBlock = some (hidHead,[]) := by
  simp only [readOriginalWhere,Option.bind_eq_bind,read_hid,Option.bind_some]
  cbv

private theorem rawMethod_our0 :
    readRowImplMethods (file .ourPub) (ourAt 0 0) = some (mAt 0 0 false) := by
  simpa only [readStaticChild,read_our0] using method_our0

private theorem where_our0 :
    readOriginalWhere (file .ourPub) (ourAt 0 0) = some ((ourHead 0 0),[]) := by
  simp only [readOriginalWhere,Option.bind_eq_bind,read_our0,Option.bind_some]
  cbv

private theorem rawMethod_pub1 :
    readRowImplMethods (file .ourPub) (pubAt 1 49) = some (mAt 1 49 false) := by
  simpa only [readStaticChild,read_pub1] using method_pub1

private theorem where_pub1 :
    readOriginalWhere (file .ourPub) (pubAt 1 49) = some ((pubHead 1 49),[]) := by
  simp only [readOriginalWhere,Option.bind_eq_bind,read_pub1,Option.bind_some]
  cbv

private theorem rawMethod_pub0 :
    readRowImplMethods (file .pubOur) (pubAt 0 0) = some (mAt 0 0 false) := by
  simpa only [readStaticChild,read_pub0] using method_pub0

private theorem where_pub0 :
    readOriginalWhere (file .pubOur) (pubAt 0 0) = some ((pubHead 0 0),[]) := by
  simp only [readOriginalWhere,Option.bind_eq_bind,read_pub0,Option.bind_some]
  cbv

private theorem rawMethod_our1 :
    readRowImplMethods (file .pubOur) (ourAt 1 49) = some (mAt 1 49 false) := by
  simpa only [readStaticChild,read_our1] using method_our1

private theorem where_our1 :
    readOriginalWhere (file .pubOur) (ourAt 1 49) = some ((ourHead 1 49),[]) := by
  simp only [readOriginalWhere,Option.bind_eq_bind,read_our1,Option.bind_some]
  cbv

private theorem early_late : mAt 0 0 false ≠ mAt 1 49 false := by decide
private theorem late_early : mAt 1 49 false ≠ mAt 0 0 false := Ne.symm early_late

theorem one_hid : readOneWhereCandidate (variantRoot .hidden) roleInventory actualArgument
    (mAt 0 0 true) = some ⟨hidHead,[],mAt 0 0 true⟩ := by
  refine sole_original_candidate ?_ where_hid ?_
  · rw [variant_sites]
    simp only [blocks,List.map_cons,List.map_nil,matchingOriginalRow,List.filter_cons,List.filter_nil,
      rawMethod_hid]
    simp
  · exact ⟨rfl,by decide,rfl⟩

theorem one_our0 : readOneWhereCandidate (variantRoot .ourPub) roleInventory actualArgument
    (mAt 0 0 false) = some ⟨(ourHead 0 0),[],mAt 0 0 false⟩ := by
  refine sole_original_candidate ?_ where_our0 ?_
  · rw [variant_sites]
    simp only [blocks,List.map_cons,List.map_nil,matchingOriginalRow,List.filter_cons,List.filter_nil,
      rawMethod_our0,rawMethod_pub1]
    simp [late_early]
  · exact ⟨rfl,by decide,rfl⟩

theorem one_pub1 : readOneWhereCandidate (variantRoot .ourPub) roleInventory actualArgument
    (mAt 1 49 false) = some ⟨(pubHead 1 49),[],mAt 1 49 false⟩ := by
  refine sole_original_candidate ?_ where_pub1 ?_
  · rw [variant_sites]
    simp only [blocks,List.map_cons,List.map_nil,matchingOriginalRow,List.filter_cons,List.filter_nil,
      rawMethod_our0,rawMethod_pub1]
    simp [early_late]
  · exact ⟨rfl,by decide,rfl⟩

theorem one_pub0 : readOneWhereCandidate (variantRoot .pubOur) roleInventory actualArgument
    (mAt 0 0 false) = some ⟨(pubHead 0 0),[],mAt 0 0 false⟩ := by
  refine sole_original_candidate ?_ where_pub0 ?_
  · rw [variant_sites]
    simp only [blocks,List.map_cons,List.map_nil,matchingOriginalRow,List.filter_cons,List.filter_nil,
      rawMethod_pub0,rawMethod_our1]
    simp [late_early]
  · exact ⟨rfl,by decide,rfl⟩

theorem one_our1 : readOneWhereCandidate (variantRoot .pubOur) roleInventory actualArgument
    (mAt 1 49 false) = some ⟨(ourHead 1 49),[],mAt 1 49 false⟩ := by
  refine sole_original_candidate ?_ where_our1 ?_
  · rw [variant_sites]
    simp only [blocks,List.map_cons,List.map_nil,matchingOriginalRow,List.filter_cons,List.filter_nil,
      rawMethod_pub0,rawMethod_our1]
    simp [early_late]
  · exact ⟨rfl,by decide,rfl⟩


#print axioms one_hid
#print axioms one_our0
end C657
