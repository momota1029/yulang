import Yulang.GeneralDeclarativeI65I74SurfaceA2I134FaultOrder654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

set_option maxRecDepth 22000
set_option cbv.maxSteps 4000000
set_option maxHeartbeats 20000000
attribute [local cbv_eval] String.contains_char_eq

namespace C654SmallActual

def files : List OriginalFile :=
  [⟨"entry.yu",(include_str "fixtures/static-small-entry.yu").toUTF8⟩,
   ⟨"h.yu",(include_str "fixtures/static-small-child.yu").toUTF8⟩]

def observed (r : Combined654) : Bool :=
  match r.report with
  | .staticRejected p =>
    p.faults.map (fun d => (d.kind,d.method.name,d.implementation.site.path)) ==
      [(.missing,"m","h.yu"),(.unexpected,"extra","h.yu")] && r.dictionary.isNone
  | _ => false

theorem actual_bad_loaded_row_computes :
    (runCombined files ⟨"entry.yu",3⟩).any observed = true := by
  cbv

theorem actual_bad_loaded_row_has_ordered_written_result :
    ∃ r, CombinedBoundaryWritten files ⟨"entry.yu",3⟩ r ∧ observed r = true := by
  cases run : runCombined files ⟨"entry.yu",3⟩ with
  | none => have w := actual_bad_loaded_row_computes; simp [run] at w
  | some r =>
    have w := actual_bad_loaded_row_computes
    rw [run] at w
    exact ⟨r,(combined_boundary_exact _ _ _).mp run,w⟩

#print axioms actual_bad_loaded_row_has_ordered_written_result

end C654SmallActual
