import K2Join659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C659Actual

private def k2Text := include_str "../i134-c654/fixtures/where-k2.yu"
private def k2File : OriginalFile := ⟨"rowgood.yu",k2Text.toUTF8⟩
private def k2Block : Block := ⟨k2Text.trimAscii.toString,⟨"rowgood.yu",0,0,k2Text.utf8ByteSize⟩⟩
private def cycleValue : Shape := .record "n" (.cycle 13)
private def cleanValue : Shape := .record "n" (.nominal "rose")

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option cbv.maxSteps 7000000
attribute [local cbv_eval] String.contains_char_eq

private def inspect (v : Shape) : Bool :=
  (readOriginalWhere k2File k2Block).any fun p => seenWhereCycle p.1 v p.2

private theorem leaf_reduces659 : inspect cycleValue = true ∧ inspect cleanValue = false := by
  constructor <;> cbv

/-- Kernel check of the exact authored child's where cycle for a cyclic
receiver, with a noncyclic contrast. The supplied receiver is explicit;
this leaf proof does not classify the whole original producer pipeline. -/
theorem original_k2_child_window659 :
    ∃ h ws, OriginalWhereWritten k2File k2Block h ws ∧
      WhereCycleWritten h cycleValue ws ∧ ¬ WhereCycleWritten h cleanValue ws := by
  have r := leaf_reduces659
  cases read : readOriginalWhere k2File k2Block with
  | none => simp [inspect,read] at r
  | some a =>
    obtain ⟨h,ws⟩ := a
    have bit : seenWhereCycle h cycleValue ws = true := by
      simpa [inspect,read] using r.1
    have notBit : seenWhereCycle h cleanValue ws = false := by
      simpa [inspect,read] using r.2
    refine ⟨h,ws,(original_where_exact _ _ _ _).mp read,(where_cycle_exact _ _ _).mp bit,?_⟩
    intro cycle
    have hit := (where_cycle_exact _ _ _).mpr cycle
    rw [notBit] at hit
    contradiction

#print axioms original_k2_child_window659
end C659Actual
