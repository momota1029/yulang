import PureArgument
import OrdinaryStatic

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C657Pure
set_option maxRecDepth 41000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

private theorem entry_name {s : FileSite} {t : String} (w : sliceWritten entryFile s t) :
    checksName bundle ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem child_name {s : FileSite} {t : String} (w : sliceWritten childFile s t) :
    checksName bundle ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨childFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

theorem pure_names : C656OrdinaryStatic.methods.tokens.all (checksName bundle) = true := by
  simp only [C656OrdinaryStatic.methods,LoadedMethods.tokens,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name (entry_cut 2 25 26 "L" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 2 56 57 "l" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 3 94 95 "R" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 3 125 126 "r" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 4 163 164 "P" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 4 201 202 "p" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 8 365 366 "V" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 8 384 385 "v" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 5 218 219 "L" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 6 228 229 "R" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 7 238 239 "P" (by decide) (by decide) (by cbv)),
    entry_name (entry_cut 7 348 349 "p" (by decide) (by decide) (by cbv)),
    child_name (C656OrdinaryBytes.child_cut 0 9 10 "V" (by decide) (by decide) (by cbv)),
    child_name (C656OrdinaryBytes.child_cut 0 39 40 "v" (by decide) (by decide) (by cbv))⟩


#print axioms pure_names
end C657Pure
