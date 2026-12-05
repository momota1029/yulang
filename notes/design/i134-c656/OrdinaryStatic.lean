import OrdinaryArgData

open C656OrdinaryData C656OrdinaryBytes C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C656OrdinaryStatic
set_option maxRecDepth 34000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 21000000
attribute [local cbv_eval] String.contains_char_eq

def methods : LoadedMethods := ⟨[
⟨⟨"L",⟨"e.yu",2,25,26⟩⟩,1,⟨"l",⟨"e.yu",2,56,57⟩⟩,true⟩,⟨⟨"R",⟨"e.yu",3,94,95⟩⟩,1,⟨"r",⟨"e.yu",3,125,126⟩⟩,true⟩,⟨⟨"P",⟨"e.yu",4,163,164⟩⟩,1,⟨"p",⟨"e.yu",4,201,202⟩⟩,false⟩,⟨⟨"V",⟨"e.yu",8,365,366⟩⟩,2,⟨"v",⟨"e.yu",8,384,385⟩⟩,false⟩],
[⟨⟨"L",⟨"e.yu",5,218,219⟩⟩,1,[]⟩,⟨⟨"R",⟨"e.yu",6,228,229⟩⟩,1,[]⟩,⟨⟨"P",⟨"e.yu",7,238,239⟩⟩,1,[⟨"p",⟨"e.yu",7,348,349⟩⟩]⟩,⟨⟨"V",⟨"h.yu",0,9,10⟩⟩,2,[⟨"v",⟨"h.yu",0,39,40⟩⟩]⟩]⟩

def static : OriginalStatic654 := ⟨writtenCall,callBlock.origin,methods,[]⟩
def roleBlock (i : Nat) : PackedBlock := PackedBlock.literal (blockAt i)
def implSlice (i : Nat) : ImplSlice := ⟨.entryLocal,(blockAt i).text,0,blockAt i⟩

private theorem core_blocks : root.core = [blockAt 1,blockAt 2,blockAt 3,blockAt 4,blockAt 5,blockAt 6,blockAt 7,blockAt 8,blockAt 9,blockAt 10,blockAt 11,blockAt 12,blockAt 13,blockAt 14] := rfl


private theorem rolePrefix1 : (blockAt 1).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro1 : readImplIntro (blockAt 1) = none := by
  have a : (blockAt 1).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 1).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 1).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 1).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix2 : (blockAt 2).text.startsWith "role " = true := by
  rw [starts622]
  decide

private theorem implIntro2 : readImplIntro (blockAt 2) = none := by
  have a : (blockAt 2).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 2).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 2).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 2).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix3 : (blockAt 3).text.startsWith "role " = true := by
  rw [starts622]
  decide

private theorem implIntro3 : readImplIntro (blockAt 3) = none := by
  have a : (blockAt 3).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 3).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 3).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 3).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix4 : (blockAt 4).text.startsWith "role " = true := by
  rw [starts622]
  decide

private theorem implIntro4 : readImplIntro (blockAt 4) = none := by
  have a : (blockAt 4).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 4).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 4).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 4).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix5 : (blockAt 5).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro5 : readImplIntro (blockAt 5) = some (implSlice 5) := by
  have a : (blockAt 5).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 5).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 5).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 5).text.startsWith "impl " = true := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false,ite_true]
  rfl

private theorem rolePrefix6 : (blockAt 6).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro6 : readImplIntro (blockAt 6) = some (implSlice 6) := by
  have a : (blockAt 6).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 6).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 6).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 6).text.startsWith "impl " = true := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false,ite_true]
  rfl

private theorem rolePrefix7 : (blockAt 7).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro7 : readImplIntro (blockAt 7) = some (implSlice 7) := by
  have a : (blockAt 7).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 7).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 7).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 7).text.startsWith "impl " = true := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false,ite_true]
  rfl

private theorem rolePrefix8 : (blockAt 8).text.startsWith "role " = true := by
  rw [starts622]
  decide

private theorem implIntro8 : readImplIntro (blockAt 8) = none := by
  have a : (blockAt 8).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 8).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 8).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 8).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix9 : (blockAt 9).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro9 : readImplIntro (blockAt 9) = none := by
  have a : (blockAt 9).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 9).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 9).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 9).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix10 : (blockAt 10).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro10 : readImplIntro (blockAt 10) = none := by
  have a : (blockAt 10).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 10).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 10).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 10).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix11 : (blockAt 11).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro11 : readImplIntro (blockAt 11) = none := by
  have a : (blockAt 11).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 11).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 11).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 11).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix12 : (blockAt 12).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro12 : readImplIntro (blockAt 12) = none := by
  have a : (blockAt 12).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 12).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 12).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 12).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix13 : (blockAt 13).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro13 : readImplIntro (blockAt 13) = none := by
  have a : (blockAt 13).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 13).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 13).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 13).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

private theorem rolePrefix14 : (blockAt 14).text.startsWith "role " = false := by
  rw [starts622]
  decide

private theorem implIntro14 : readImplIntro (blockAt 14) = none := by
  have a : (blockAt 14).text.startsWith "our impl " = false := by rw [starts622]; decide
  have b : (blockAt 14).text.startsWith "pub impl " = false := by rw [starts622]; decide
  have c : (blockAt 14).text.startsWith "my impl " = false := by rw [starts622]; decide
  have d : (blockAt 14).text.startsWith "impl " = false := by rw [starts622]; decide
  simp only [readImplIntro,a,b,c,d,Bool.false_eq_true,ite_false]

theorem roleInputs :
    staticRoles root = [roleBlock 2,roleBlock 3,roleBlock 4,roleBlock 8] := by
  simp only [staticRoles,core_blocks,List.filter_cons,List.filter_nil,rolePrefix1,rolePrefix2,rolePrefix3,rolePrefix4,rolePrefix5,rolePrefix6,rolePrefix7,rolePrefix8,rolePrefix9,rolePrefix10,rolePrefix11,rolePrefix12,rolePrefix13,rolePrefix14]
  rfl

theorem implInputs :
    staticEntryImpls root = [implSlice 5,implSlice 6,implSlice 7] := by
  simp only [staticEntryImpls,core_blocks,List.filterMap_cons,List.filterMap_nil,implIntro1,implIntro2,implIntro3,implIntro4,implIntro5,implIntro6,implIntro7,implIntro8,implIntro9,implIntro10,implIntro11,implIntro12,implIntro13,implIntro14]

theorem childInputs : staticChildSites root = [(childFile,hBlock)] := by cbv

theorem roleRead0 : roleMethods (roleBlock 2) = methods.roles[0]? := by cbv
theorem roleRead1 : roleMethods (roleBlock 3) = methods.roles[1]? := by cbv
theorem roleRead2 : roleMethods (roleBlock 4) = methods.roles[2]? := by cbv
theorem roleRead3 : roleMethods (roleBlock 8) = methods.roles[3]? := by cbv
theorem implRead0 : readEntryImplMethods (implSlice 5) = methods.impls[0]? := by cbv
theorem implRead1 : readEntryImplMethods (implSlice 6) = methods.impls[1]? := by cbv
theorem implRead2 : readEntryImplMethods (implSlice 7) = methods.impls[2]? := by cbv

theorem childRead : readStaticChild (childFile,hBlock) = methods.impls[3]? := by cbv

theorem methods_read : readOriginalMethods root = some methods := by
  simp only [readOriginalMethods,roleInputs,implInputs,childInputs,List.mapM_nil,List.mapM_cons,
    roleRead0,roleRead1,roleRead2,roleRead3,implRead0,implRead1,implRead2,childRead]
  rfl

private theorem check_entry_name {s : FileSite} {t : String} (w : sliceWritten entryFile s t) :
    checksName bundle ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]
  rfl

private theorem check_child_name {s : FileSite} {t : String} (w : sliceWritten childFile s t) :
    checksName bundle ⟨t,s⟩ = true := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  apply (checks_name_exact _ _).mpr
  refine ⟨childFile,?_,lo,hi,bytes⟩
  rw [path]
  rfl
private theorem name0 : checksName bundle ⟨"L",⟨"e.yu",2,25,26⟩⟩ = true :=
  check_entry_name (entry_cut 2 25 26 "L" (by decide) (by decide) (by cbv))
private theorem name1 : checksName bundle ⟨"l",⟨"e.yu",2,56,57⟩⟩ = true :=
  check_entry_name (entry_cut 2 56 57 "l" (by decide) (by decide) (by cbv))
private theorem name2 : checksName bundle ⟨"R",⟨"e.yu",3,94,95⟩⟩ = true :=
  check_entry_name (entry_cut 3 94 95 "R" (by decide) (by decide) (by cbv))
private theorem name3 : checksName bundle ⟨"r",⟨"e.yu",3,125,126⟩⟩ = true :=
  check_entry_name (entry_cut 3 125 126 "r" (by decide) (by decide) (by cbv))
private theorem name4 : checksName bundle ⟨"P",⟨"e.yu",4,163,164⟩⟩ = true :=
  check_entry_name (entry_cut 4 163 164 "P" (by decide) (by decide) (by cbv))
private theorem name5 : checksName bundle ⟨"p",⟨"e.yu",4,201,202⟩⟩ = true :=
  check_entry_name (entry_cut 4 201 202 "p" (by decide) (by decide) (by cbv))
private theorem name6 : checksName bundle ⟨"V",⟨"e.yu",8,365,366⟩⟩ = true :=
  check_entry_name (entry_cut 8 365 366 "V" (by decide) (by decide) (by cbv))
private theorem name7 : checksName bundle ⟨"v",⟨"e.yu",8,384,385⟩⟩ = true :=
  check_entry_name (entry_cut 8 384 385 "v" (by decide) (by decide) (by cbv))
private theorem name8 : checksName bundle ⟨"L",⟨"e.yu",5,218,219⟩⟩ = true :=
  check_entry_name (entry_cut 5 218 219 "L" (by decide) (by decide) (by cbv))
private theorem name9 : checksName bundle ⟨"R",⟨"e.yu",6,228,229⟩⟩ = true :=
  check_entry_name (entry_cut 6 228 229 "R" (by decide) (by decide) (by cbv))
private theorem name10 : checksName bundle ⟨"P",⟨"e.yu",7,238,239⟩⟩ = true :=
  check_entry_name (entry_cut 7 238 239 "P" (by decide) (by decide) (by cbv))
private theorem name11 : checksName bundle ⟨"p",⟨"e.yu",7,348,349⟩⟩ = true :=
  check_entry_name (entry_cut 7 348 349 "p" (by decide) (by decide) (by cbv))
private theorem name12 : checksName bundle ⟨"V",⟨"h.yu",0,9,10⟩⟩ = true :=
  check_child_name (child_cut 0 9 10 "V" (by decide) (by decide) (by cbv))
private theorem name13 : checksName bundle ⟨"v",⟨"h.yu",0,39,40⟩⟩ = true :=
  check_child_name (child_cut 0 39 40 "v" (by decide) (by decide) (by cbv))

theorem all_names : methods.tokens.all (checksName bundle) = true := by
  simp only [methods,LoadedMethods.tokens,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨name0,name1,name2,name3,name4,name5,name6,name7,name8,name9,name10,name11,name12,name13⟩

theorem no_faults : methodFaults methods = some [] := by cbv

#print axioms methods_read
#print axioms all_names
#print axioms no_faults
end C656OrdinaryStatic
