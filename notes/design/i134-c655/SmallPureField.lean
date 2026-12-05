import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperWire655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

set_option maxRecDepth 26000
set_option cbv.maxSteps 10000000
set_option maxHeartbeats 60000000
attribute [local cbv_eval] String.contains_char_eq

namespace C655SmallPureField

def files : List OriginalFile :=
  [⟨"a.yu",(include_str "fixtures/small-pure-field.yu").toUTF8⟩]

def q : OriginalOccurrence := ⟨"a.yu",4⟩

def observed (r : Priority655) : Bool :=
  match r with
  | .upper a@(.checked _ row (.field name body)) =>
    row.body.lower.isEmpty && name.spelling == "v" && body.spelling == "\"ok\"" &&
      (readUpperWire655 a).any (fun w => w.rowEdges.length == 3 && w.memberName.site.path == "a.yu")
  | _ => false

theorem actual_field_with_empty_row_computes :
    (runPriority655 files q).any observed = true := by
  cbv

theorem actual_field_with_empty_row_has_original_priority :
    ∃ out, PriorityWritten655 files q out ∧ observed out = true := by
  cases read : runPriority655 files q with
  | none =>
    have check := actual_field_with_empty_row_computes
    simp [read] at check
  | some p =>
    have check := actual_field_with_empty_row_computes
    rw [read] at check
    exact ⟨p,(priority_exact655 _ _ _).mp read,check⟩

theorem wrong_ordinal_has_no_priority :
    runPriority655 files ⟨"a.yu",3⟩ = none := by
  cbv

#print axioms actual_field_with_empty_row_has_original_priority
#print axioms wrong_ordinal_has_no_priority

end C655SmallPureField
