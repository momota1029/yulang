import PacketChecks658

open C658
open C657Fallback (runClosedLiteralFallback657 runExtendedFallback657)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- A successful previous result, including a diagnostic, remains the
only accepted report for that original. Late producer evidence cannot
replace it or be added as a second choice. -/
theorem previous_result_keeps_exact_priority658 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (old : runFinalView655 files q = some v) (r : Report658) :
    checkReport files q r = true ↔ r = ⟨.previous v,none⟩ := by
  have read : runReport files q = some ⟨.previous v,none⟩ := by
    simp [runReport,runExtendedFallback657,old]
  rw [checkReport,decide_eq_true_eq,read,Option.some.injEq]
  exact eq_comm

/-- Producer evidence on its own does not broaden the domain of the
previous-plus-bounded-fallback classifier. -/
theorem missing_both_classifiers_cannot_accept_a_report658 {files : List OriginalFile}
    {q : OriginalOccurrence} (old : runFinalView655 files q = none)
    (fallback : runClosedLiteralFallback657 files q = none) (r : Report658) :
    checkReport files q r = false := by
  have read : runReport files q = none := by
    simp [runReport,runExtendedFallback657,old,fallback]
  simp [checkReport,read]

#print axioms previous_result_keeps_exact_priority658
#print axioms missing_both_classifiers_cannot_accept_a_report658
end C658
