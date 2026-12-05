import OrdinaryFrames

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C656FramedFiles C656OrdinaryData C656OrdinaryBytes
namespace C656OrdinaryLoader
set_option maxRecDepth 24000
set_option cbv.maxSteps 19000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

private theorem actual_mod : ModWritten (entryBlocks[0]'(by decide)) "h" := by
  apply (direct_mod_exact _ _).mp
  change readDirectMod ⟨"mod h;",⟨"e.yu",0,0,6⟩⟩ = some "h"
  cbv

private theorem actual_child : ChildWritten bundle (entryBlocks[0]'(by decide)) child := by
  refine ⟨actual_mod,rfl,?_,?_,child_frame⟩
  · rfl
  · rfl

private theorem exact_directives : root.directives = entryBlocks.takeWhile (fun b =>
    b.text.startsWith "mod " || b.text.startsWith "use ") := by
  have yes : "mod h;".startsWith "mod " = true := by rw [starts622]; decide
  have nomod : "enum e = t".startsWith "mod " = false := by rw [starts622]; decide
  have nouse : "enum e = t".startsWith "use " = false := by rw [starts622]; decide
  simp only [root,entryBlocks,List.take_succ_cons,List.take_zero,List.takeWhile_cons,yes,nomod,nouse,
    Bool.true_or,Bool.false_or,ite_true,Bool.false_eq_true,ite_false]

theorem exact_root_written : EntryReadWritten bundle q.path root := by
  refine ⟨⟨"e","e",rfl,rfl⟩,rfl,⟨entryBlocks,entry_frame,exact_directives,rfl⟩,?_,?_,?_⟩
  · change Corresponds (ChildWritten bundle)
      ([entryBlocks[0]'(by decide)].filter (fun b => b.text.startsWith "mod ")) [C656OrdinaryData.child]
    have yes : (entryBlocks[0]'(by decide)).text.startsWith "mod " = true := by
      change "mod h;".startsWith "mod " = true
      rw [starts622]
      decide
    simp only [List.filter_cons,List.filter_nil,yes,ite_true]
    exact ⟨actual_child,True.intro⟩
  · change Corresponds UseWritten
      ([entryBlocks[0]'(by decide)].filter (fun b => b.text.startsWith "use ")) []
    have no : (entryBlocks[0]'(by decide)).text.startsWith "use " = false := by
      change "mod h;".startsWith "use " = false
      rw [starts622]
      decide
    simp only [List.filter_cons,List.filter_nil,no,Bool.false_eq_true,ite_false]
    exact True.intro
  · refine ⟨by simp [root],?_,?_,?_,?_⟩
    · intro c mem
      change c ∈ [C656OrdinaryData.child] at mem
      cases List.mem_singleton.mp mem
      change "h.yu" ≠ "e.yu"
      decide
    · intro c mem b one
      change c ∈ [C656OrdinaryData.child] at mem
      cases List.mem_singleton.mp mem
      change b ∈ childBlocks at one
      simp only [childBlocks,List.mem_cons,List.not_mem_nil,or_false] at one
      cases one
      rw [starts622]
      decide
    · intro c impossible
      exact (List.not_mem_nil impossible).elim
    · change entryBlocks.drop 1 ≠ []
      intro impossible
      cases impossible

theorem exact_root : readEntry bundle q.path = some root :=
  (direct_entry_exact _ _ _).mpr exact_root_written

#print axioms entry_frame
#print axioms child_frame
#print axioms exact_root
end C656OrdinaryLoader
