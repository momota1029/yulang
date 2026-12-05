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

def roleBlock (i : Nat) : PackedBlock := PackedBlock.literal (pickBlock i)
def implSlice (i : Nat) : ImplSlice := ⟨.entryLocal,(pickBlock i).text,0,pickBlock i⟩

theorem roster_role_inputs :
    staticRoles entry = [roleBlock 1,roleBlock 2,roleBlock 3] := by cbv
theorem roster_impl_inputs :
    staticEntryImpls entry = [implSlice 4,implSlice 5,implSlice 6] := by cbv
theorem roster_child_inputs : staticChildSites entry = [] := by rfl

theorem exact_role0 : roleMethods (roleBlock 1) = roster.roles[0]? := by cbv
theorem exact_role1 : roleMethods (roleBlock 2) = roster.roles[1]? := by cbv
theorem exact_role2 : roleMethods (roleBlock 3) = roster.roles[2]? := by cbv
theorem exact_impl0 : readEntryImplMethods (implSlice 4) = roster.impls[0]? := by cbv
theorem exact_impl1 : readEntryImplMethods (implSlice 5) = roster.impls[1]? := by cbv
theorem exact_impl2 : readEntryImplMethods (implSlice 6) = roster.impls[2]? := by cbv

theorem roster_read : readOriginalMethods entry = some roster := by
  simp only [readOriginalMethods,roster_role_inputs,roster_impl_inputs,roster_child_inputs,
    List.mapM_cons,List.mapM_nil,exact_role0,exact_role1,exact_role2,
    exact_impl0,exact_impl1,exact_impl2]
  rfl

private theorem name_ok {s : FileSite} {t : String} (w : sliceWritten fixture s t) :
    checksName files ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨fixture,?_,lo,hi,bytes⟩
  change files.filter (fun f => f.path == s.path) = [fixture]
  rw [path]
  rfl

theorem roster_tokens : roster.tokens.all (checksName files) = true := by
  simp only [roster,LoadedMethods.tokens,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨name_ok cut_leftRole,name_ok cut_leftMethod,name_ok cut_rightRole,name_ok cut_rightMethod,
    name_ok cut_parentRole,name_ok cut_parentMethod,name_ok cut_leftImpl,name_ok cut_rightImpl,
    name_ok cut_parentImpl,name_ok cut_implMethod⟩

theorem roster_clean : methodFaults roster = some [] := by cbv


end C656UpperComponents
