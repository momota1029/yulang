import FallbackWithProducer658

open C657Fallback
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

def checkReport (files : List OriginalFile) (q : OriginalOccurrence) (r : Report658) : Bool :=
  decide (runReport files q = some r)

theorem checked_report_exact658 (files : List OriginalFile) (q : OriginalOccurrence) (r : Report658) :
    checkReport files q r = true ↔ ReportWritten files q r := by
  simp only [checkReport,decide_eq_true_eq,report_exact658]

theorem authored_report_unique658 {files : List OriginalFile} {q : OriginalOccurrence}
    {r s : Report658} (hr : ReportWritten files q r) (hs : ReportWritten files q s) : r = s :=
  Option.some.inj (((report_exact658 _ _ _).mpr hr).symm.trans ((report_exact658 _ _ _).mpr hs))

/-- "Optional" documents the distinction between no authored producer
and a certified one, not permission to remove a producer which exists
in the source. This includes non-selected fallback outcomes. -/
theorem absent_evidence_rejects_forged_certificate658 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : ExtendedFallback657} (noneReport : ReportWritten files q ⟨r,none⟩)
    (evidence : ProducerEvidence) : checkReport files q ⟨r,some evidence⟩ = false := by
  cases h : checkReport files q ⟨r,some evidence⟩ with
  | false => rfl
  | true =>
    have impossible := congrArg Report658.retained (authored_report_unique658 noneReport
      ((checked_report_exact658 _ _ _).mp h))
    contradiction

theorem retained_evidence_cannot_be_dropped658 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : ExtendedFallback657} {evidence : ProducerEvidence}
    (previous : ReportWritten files q ⟨r,some evidence⟩) :
    checkReport files q ⟨r,none⟩ = false := by
  cases h : checkReport files q ⟨r,none⟩ with
  | false => rfl
  | true =>
    have impossible := congrArg Report658.retained (authored_report_unique658 previous
      ((checked_report_exact658 _ _ _).mp h))
    contradiction

/-- A certified fallback-side producer depends on the independent
producer condition, not on whether the preceding election kept a
candidate or happened to yield a literal member. -/
theorem independent_producer_retains_fallback658 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : OriginalElection} {m} {g : UpperProducer655}
    (f : runExtendedFallback657 files q = some (.literalFallback r m))
    (p : AuthoredProducerAt files q g) :
    ∃ e, e.producer = g ∧
      runReport files q = some ⟨.literalFallback r m,some e⟩ := by
  obtain ⟨e,eq,_,read⟩ := evidence_total_on_authored_producer658 p
  exact ⟨e,eq,by simp [runReport,f,read]⟩

#print axioms checked_report_exact658
#print axioms absent_evidence_rejects_forged_certificate658
#print axioms retained_evidence_cannot_be_dropped658
#print axioms independent_producer_retains_fallback658
end C658
