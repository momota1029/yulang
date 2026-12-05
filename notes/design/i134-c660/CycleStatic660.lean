import CycleLex660

open C656OrdinaryData C656OrdinaryBytes C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C660
set_option maxRecDepth 42000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def cycleMethods : LoadedMethods :=
  ⟨C656OrdinaryStatic.methods.roles,C656OrdinaryStatic.methods.impls.take 3 ++ [childMethod]⟩

theorem read_cycle_methods : readOriginalMethods cycleRoot = some cycleMethods := by
  have rs : staticRoles cycleRoot = _ := C656OrdinaryStatic.roleInputs
  have ms : staticEntryImpls cycleRoot = _ := C656OrdinaryStatic.implInputs
  simp only [readOriginalMethods,rs,ms,child_sites,List.mapM_cons,List.mapM_nil,
    C656OrdinaryStatic.roleRead0,C656OrdinaryStatic.roleRead1,C656OrdinaryStatic.roleRead2,
    C656OrdinaryStatic.roleRead3,C656OrdinaryStatic.implRead0,C656OrdinaryStatic.implRead1,
    C656OrdinaryStatic.implRead2,static_child_read]
  rfl

private theorem entry_name {w : FileSite} {t : String}
    (slice : sliceWritten entryFile w t) : checksName files ⟨t,w⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := slice
  apply (checks_name_exact _ _).mpr
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem child_name {w : FileSite} {t : String}
    (slice : sliceWritten cyclicFile w t) : checksName files ⟨t,w⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := slice
  apply (checks_name_exact _ _).mpr
  refine ⟨cyclicFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem entry_roles_ok :
    (C656OrdinaryStatic.methods.roles.flatMap fun r => [r.role,r.signature]).all
      (checksName files) = true := by
  simp only [C656OrdinaryStatic.methods,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name (entry_cut 2 25 26 "L" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 2 56 57 "l" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 3 94 95 "R" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 3 125 126 "r" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 4 163 164 "P" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 4 201 202 "p" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 8 365 366 "V" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 8 384 385 "v" (by decide) (by decide) (by cbv))⟩

private theorem entry_impls_ok :
    ((C656OrdinaryStatic.methods.impls.take 3).flatMap fun i => i.role :: i.own).all
      (checksName files) = true := by
  simp only [C656OrdinaryStatic.methods,List.take_succ_cons,List.take_zero,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name (entry_cut 5 218 219 "L" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 6 228 229 "R" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 7 238 239 "P" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 7 348 349 "p" (by decide) (by decide) (by cbv))⟩

private theorem child_names : ([childMethod].flatMap fun i => i.role :: i.own).all
    (checksName files) = true := by
  simp only [childMethod,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
    List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨child_name (by exact ⟨rfl,by decide,by decide,by cbv⟩),
    child_name (by exact ⟨rfl,by decide,by decide,by cbv⟩)⟩

theorem all_cycle_names : cycleMethods.tokens.all (checksName files) = true := by
  simp only [LoadedMethods.tokens,cycleMethods,List.flatMap_append,List.all_append]
  rw [entry_roles_ok,entry_impls_ok,child_names]
  rfl

def cycleStatic : OriginalStatic654 := ⟨writtenCall,callBlock.origin,cycleMethods,[]⟩

theorem no_faults : methodFaults cycleMethods = some [] := by cbv

theorem read_static : readOriginalStatic files q = some cycleStatic := by
  have call := (call_block_exact _ _ _).mpr call_written
  simp only [readOriginalStatic,Option.bind_eq_bind,Option.bind_some,entry_read,call,call_decoded,
    read_cycle_methods,all_cycle_names,no_faults,ite_true,cycleStatic] <;> rfl

#print axioms read_cycle_methods
#print axioms all_cycle_names
#print axioms read_static
end C660
