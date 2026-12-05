import NominalBareGap658

open C658Bare
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658BareActual
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option cbv.maxSteps 12000000
attribute [local cbv_eval] String.contains_char_eq

def raw := include_str "fixtures/bare-nominal-entry.yu"
def entry : OriginalFile := ⟨"e.yu",raw.toUTF8⟩
def child : OriginalFile := ⟨"h.yu",(include_str "fixtures/producer-child.yu").toUTF8⟩
def input : List OriginalFile := [entry,child]
def occurrence : OriginalOccurrence := ⟨"e.yu",9⟩

def witness : BareNominal :=
  ⟨⟨"struct Z { w: e }",⟨"e.yu",2,20,37⟩⟩,⟨"enum e = t",⟨"e.yu",1,8,18⟩⟩⟩

theorem actual_read658 : readBareGap input occurrence = some witness := by cbv

theorem actual_bare_boundary658 :
    BareGapWritten input occurrence witness ∧
    sliceWritten entry witness.owner.origin witness.owner.text ∧
    sliceWritten entry witness.enumeration.origin witness.enumeration.text ∧
    runFinalView655 input occurrence = none := by
  have wr := (bare_gap_exact658 _ _ _).mp actual_read658
  exact ⟨wr,⟨rfl,by decide,by decide,by cbv⟩,⟨rfl,by decide,by decide,by cbv⟩,
    authored_bare_gap_excluded_from_old_upper658 wr⟩

#print axioms actual_read658
#print axioms actual_bare_boundary658
end C658BareActual
