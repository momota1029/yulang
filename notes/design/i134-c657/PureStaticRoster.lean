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

def entryPrefix : List Block := C656OrdinaryData.root.core.take 10
def pureTail : List Block := [atBlock 11,atBlock 12,atBlock 13,atBlock 14]
def originalTail : List Block := C656OrdinaryData.root.core.drop 10

private theorem core_pure : root.core = entryPrefix ++ pureTail := rfl
private theorem core_original : C656OrdinaryData.root.core = entryPrefix ++ originalTail := rfl

private theorem pure_tail_literal : pureTail =
    [atBlock 11,atBlock 12,atBlock 13,atBlock 14] := rfl
private theorem original_tail_literal : originalTail =
    [C656OrdinaryArgument.blockAt 11,C656OrdinaryArgument.blockAt 12,
      C656OrdinaryArgument.blockAt 13,C656OrdinaryArgument.blockAt 14] := rfl

private theorem no_role (b : Block) (h : b.text.startsWith "role " = false) :
    b.text.startsWith "role " = false := h

private theorem not_impl (b : Block)
    (a : b.text.startsWith "our impl " = false)
    (c : b.text.startsWith "pub impl " = false)
    (d : b.text.startsWith "my impl " = false)
    (e : b.text.startsWith "impl " = false) : readImplIntro b = none := by
  simp [readImplIntro,a,c,d,e]

theorem pure_tail_no_roles : pureTail.filter (·.text.startsWith "role ") = [] := by
  have c0 : (atBlock 11).text.startsWith "role " = false := by rw [starts622]; decide
  have c1 : (atBlock 12).text.startsWith "role " = false := by rw [starts622]; decide
  have c2 : (atBlock 13).text.startsWith "role " = false := by rw [starts622]; decide
  have c3 : (atBlock 14).text.startsWith "role " = false := by rw [starts622]; decide
  simp only [pure_tail_literal,List.filter_cons,List.filter_nil,c0,c1,c2,c3,ite_false,Bool.false_eq_true]

private theorem original_tail_no_roles : originalTail.filter (·.text.startsWith "role ") = [] := by
  let bh := C656OrdinaryArgument.blockAt
  have c0 : (bh 11).text.startsWith "role " = false := by rw [starts622]; decide
  have c1 : (bh 12).text.startsWith "role " = false := by rw [starts622]; decide
  have c2 : (bh 13).text.startsWith "role " = false := by rw [starts622]; decide
  have c3 : (bh 14).text.startsWith "role " = false := by rw [starts622]; decide
  change [bh 11,bh 12,bh 13,bh 14].filter (·.text.startsWith "role ") = []
  simp only [List.filter_cons,List.filter_nil,c0,c1,c2,c3,ite_false,Bool.false_eq_true]

theorem entry_role_prefix : staticRoles root = staticRoles C656OrdinaryData.root := by
  unfold staticRoles
  rw [core_pure,core_original,List.filter_append,List.filter_append,
    pure_tail_no_roles,original_tail_no_roles]

theorem entry_impl_prefix : staticEntryImpls root = staticEntryImpls C656OrdinaryData.root := by
  let a := atBlock
  let b := C656OrdinaryArgument.blockAt
  have p0 : readImplIntro (a 11) = none := by apply not_impl <;> rw [starts622] <;> decide
  have p1 : readImplIntro (a 12) = none := by apply not_impl <;> rw [starts622] <;> decide
  have p2 : readImplIntro (a 13) = none := by apply not_impl <;> rw [starts622] <;> decide
  have p3 : readImplIntro (a 14) = none := by apply not_impl <;> rw [starts622] <;> decide
  have o0 : readImplIntro (b 11) = none := by apply not_impl <;> rw [starts622] <;> decide
  have o1 : readImplIntro (b 12) = none := by apply not_impl <;> rw [starts622] <;> decide
  have o2 : readImplIntro (b 13) = none := by apply not_impl <;> rw [starts622] <;> decide
  have o3 : readImplIntro (b 14) = none := by apply not_impl <;> rw [starts622] <;> decide
  unfold staticEntryImpls
  rw [core_pure,core_original,List.filterMap_append,List.filterMap_append]
  change entryPrefix.filterMap readImplIntro ++ [a 11,a 12,a 13,a 14].filterMap readImplIntro =
    entryPrefix.filterMap readImplIntro ++ [b 11,b 12,b 13,b 14].filterMap readImplIntro
  simp only [List.filterMap_cons,List.filterMap_nil,p0,p1,p2,p3,o0,o1,o2,o3]

theorem pure_methods : readOriginalMethods root = some C656OrdinaryStatic.methods := by
  have sameChildren : staticChildSites root = staticChildSites C656OrdinaryData.root := rfl
  unfold readOriginalMethods
  rw [entry_role_prefix,entry_impl_prefix,sameChildren]
  exact C656OrdinaryStatic.methods_read


#print axioms pure_methods
end C657Pure
