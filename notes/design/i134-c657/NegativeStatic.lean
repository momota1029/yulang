import NegativeMethodLex

open C656OrdinaryData C656OrdinaryBytes C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C657
set_option maxRecDepth 42000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

private theorem entry_name (s : Side) {w : FileSite} {t : String}
    (slice : sliceWritten entryFile w t) : checksName (files s) ⟨t,w⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := slice
  apply (checks_name_exact _ _).mpr
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem child_name (s : Side) {w : FileSite} {t : String}
    (slice : sliceWritten (file s) w t) : checksName (files s) ⟨t,w⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := slice
  apply (checks_name_exact _ _).mpr
  refine ⟨file s,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem entry_roles_ok (s : Side) :
    (C656OrdinaryStatic.methods.roles.flatMap fun r => [r.role,r.signature]).all
      (checksName (files s)) = true := by
  simp only [C656OrdinaryStatic.methods,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name s (entry_cut 2 25 26 "L" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 2 56 57 "l" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 3 94 95 "R" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 3 125 126 "r" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 4 163 164 "P" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 4 201 202 "p" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 8 365 366 "V" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 8 384 385 "v" (by decide) (by decide) (by cbv))⟩

private theorem entry_impls_ok (s : Side) :
    ((C656OrdinaryStatic.methods.impls.take 3).flatMap fun i => i.role :: i.own).all
      (checksName (files s)) = true := by
  simp only [C656OrdinaryStatic.methods,List.take_succ_cons,List.take_zero,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name s (entry_cut 5 218 219 "L" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 6 228 229 "R" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 7 238 239 "P" (by decide) (by decide) (by cbv)),
    entry_name s (entry_cut 7 348 349 "p" (by decide) (by decide) (by cbv))⟩

private theorem childImplsOk (s : Side) :
    ((childMethods s).flatMap fun i => i.role :: i.own).all (checksName (files s)) = true := by
  cases s <;> simp only [childMethods,mAt,Bool.false_eq_true,ite_true,ite_false,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.all_cons,List.all_nil,
    Bool.and_eq_true,and_true]
  all_goals repeat' first | apply And.intro | apply child_name; exact ⟨rfl,by decide,by decide,by cbv⟩

theorem variant_names (s : Side) : (methods s).tokens.all (checksName (files s)) = true := by
  simp only [LoadedMethods.tokens,methods,List.flatMap_append,List.all_append]
  rw [entry_roles_ok,entry_impls_ok,childImplsOk]
  rfl

def stat (s : Side) : OriginalStatic654 := ⟨writtenCall,callBlock.origin,methods s,[]⟩

theorem variant_faults (s : Side) : methodFaults (methods s) = some [] := by cases s <;> cbv

theorem variant_static (s : Side) : readOriginalStatic (files s) q = some (stat s) := by
  have call := (call_block_exact _ _ _).mpr (variant_call s)
  simp only [readOriginalStatic,Option.bind_eq_bind,Option.bind_some,variant_read,call,call_decoded,
    variant_methods,variant_names,variant_faults,ite_true,stat] <;> rfl

#print axioms variant_names
#print axioms variant_static
end C657
