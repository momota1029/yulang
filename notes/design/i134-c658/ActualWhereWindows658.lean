import WhereFieldCriterion658
import WhereNoninspection658

open C658Where
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658SourceWhere
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 1800000
attribute [local cbv_eval] String.contains_char_eq

def closedText := include_str "fixtures/where-closed-child.yu"
def capturedText := include_str "fixtures/where-captured-child.yu"
def closedFile : OriginalFile := ⟨"h.yu",closedText.toUTF8⟩
def capturedFile : OriginalFile := ⟨"h.yu",capturedText.toUTF8⟩
def closedBlock : Block :=
  ⟨"our impl V ({w: 'a}) (A 'r):\n    where Q(E)\n    our x.v y = \"\"",⟨"h.yu",0,0,62⟩⟩
def capturedBlock : Block :=
  ⟨"our impl V ({w: 'a}) (A 'r):\n    where Q('a)\n    our x.v y = \"\"",⟨"h.yu",0,0,63⟩⟩
def closedClause : WhereAt := ⟨⟨"Q",[.nominal "E"],none⟩,⟨"h.yu",0,29,43⟩⟩
def capturedClause : WhereAt := ⟨⟨"Q",[.var "a"],none⟩,⟨"h.yu",0,29,44⟩⟩

theorem original_where_lines658 :
    OriginalWhereWritten closedFile closedBlock C657Fallback.rowHead [closedClause] ∧
    OriginalWhereWritten capturedFile capturedBlock C657Fallback.rowHead [capturedClause] := by
  exact ⟨(original_where_exact _ _ _ _).mp (by cbv),(original_where_exact _ _ _ _).mp (by cbv)⟩

/-- A physical where window changes just the direct read permission
when its argument is switched from a fixed nominal to the captured
field's binder. This is a lexical observation with abstract test
payloads, not evidence that a role dictionary or fallback is authored. -/
theorem original_where_guard_differentiates658 :
    (∀ p, ¬ WhereCycleWritten C657Fallback.rowHead (.record "w" p) [closedClause]) ∧
    (∀ k, WhereCycleWritten C657Fallback.rowHead (.record "w" (.cycle k)) [capturedClause]) := by
  refine ⟨fun p => no_direct_cycle_if_disjoint658 _ ?_,fun k => (where_cycle_exact _ _ _).mp ?_⟩
  · intro w member n useBinder
    cases List.mem_singleton.mp member
    simp [closedClause] at useBinder
  · apply (direct_field_demands_cyclic_payload_iff658 _ _ "w" "a" k rfl).mpr
    exact ⟨capturedClause,by simp,by simp [capturedClause]⟩

#print axioms original_where_lines658
#print axioms original_where_guard_differentiates658
end C658SourceWhere
