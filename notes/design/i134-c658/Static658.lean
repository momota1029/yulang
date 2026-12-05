import Terminal658
import OrdinaryStatic
import OrdinaryElection

open C658Raw C656OrdinaryArgument C656OrdinaryStatic
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133

namespace C658Source
set_option maxRecDepth 36000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def corePrefix : List Block := prefixBlocks.drop 1

private theorem core_now : root.core = corePrefix ++ [tailBlock] := rfl
private theorem core_then : C656OrdinaryData.root.core = corePrefix ++ [C656OrdinaryArgument.blockAt 14] := rfl
private theorem no_tail_role : tailBlock.text.startsWith "role " = false := by rw [starts622]; decide
private theorem no_old_role : (blockAt 14).text.startsWith "role " = false := by rw [starts622]; decide
private theorem no_intro (b : Block) (a : b.text.startsWith "our impl " = false)
    (c : b.text.startsWith "pub impl " = false) (d : b.text.startsWith "my impl " = false)
    (e : b.text.startsWith "impl " = false) : readImplIntro b = none := by
  simp [readImplIntro,a,c,d,e]
private theorem no_tail_impl : readImplIntro tailBlock = none := by
  apply no_intro <;> rw [starts622] <;> decide
private theorem no_old_impl : readImplIntro (blockAt 14) = none := by
  apply no_intro <;> rw [starts622] <;> decide

theorem role_blocks : entryRoleBlocks root = entryRoleBlocks C656OrdinaryData.root := by
  unfold entryRoleBlocks
  rw [core_now,core_then,List.filter_append,List.filter_append]
  simp only [List.filter_cons,List.filter_nil,no_tail_role,no_old_role,Bool.false_eq_true,ite_false]

theorem role_inputs : staticRoles root = staticRoles C656OrdinaryData.root := by
  have r := congrArg (List.map PackedBlock.literal) role_blocks
  exact r

theorem impl_inputs : staticEntryImpls root = staticEntryImpls C656OrdinaryData.root := by
  unfold staticEntryImpls
  rw [core_now,core_then,List.filterMap_append,List.filterMap_append]
  simp only [List.filterMap_cons,List.filterMap_nil,no_tail_impl,no_old_impl]

theorem child_sites : staticChildSites root = [(childFile,C657Fallback.fromChild)] := by cbv
theorem child_method : readStaticChild (childFile,C657Fallback.fromChild) = methods.impls[3]? := by cbv

theorem original_methods : readOriginalMethods root = some methods := by
  simp only [readOriginalMethods,role_inputs,impl_inputs,roleInputs,implInputs,child_sites,
    List.mapM_cons,List.mapM_nil,roleRead0,roleRead1,roleRead2,roleRead3,implRead0,implRead1,implRead2,child_method]
  rfl

private theorem entry_name {s : FileSite} {t : String} (w : sliceWritten entryFile s t) :
    checksName files ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem child_name {s : FileSite} {t : String} (w : sliceWritten childFile s t) :
    checksName files ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨childFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

theorem names_written : C656OrdinaryStatic.methods.tokens.all (checksName files) = true := by
  simp only [C656OrdinaryStatic.methods,LoadedMethods.tokens,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 2 25 26 "L" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 2 56 57 "l" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 3 94 95 "R" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 3 125 126 "r" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 4 163 164 "P" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 4 201 202 "p" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 8 365 366 "V" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 8 384 385 "v" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 5 218 219 "L" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 6 228 229 "R" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 7 238 239 "P" (by decide) (by decide) (by cbv)) (by decide)),
    entry_name (prefix_cut (C656OrdinaryBytes.entry_cut 7 348 349 "p" (by decide) (by decide) (by cbv)) (by decide)),
    child_name (show sliceWritten childFile ⟨"h.yu",0,9,10⟩ "V" from ⟨rfl,by decide,by decide,by cbv⟩),
    child_name (show sliceWritten childFile ⟨"h.yu",0,39,40⟩ "v" from ⟨rfl,by decide,by decide,by cbv⟩)⟩


def staticPacket : UpperStatic655 := ⟨term,methods,[]⟩

theorem static_read : readUpperStatic655 files root q = some staticPacket := by
  simp only [readUpperStatic655,Option.bind_eq_bind,Option.bind_some,term_read,original_methods,
    names_written,C656OrdinaryStatic.no_faults,ite_true,staticPacket] <;> rfl

#print axioms original_methods
#print axioms names_written
#print axioms static_read
end C658Source
