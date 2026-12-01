import Yulang.GeneralDeclarativeI65I74G07SelectedReportCoverage516

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open G06Scope498 (G06OriginalSite498)

/-- A conservative proxy someone might try: every cell must come from the
finite G06 frames already listed in the ledger. -/
def OnlyReadsAlreadyListedG06Frames516 {p : FullProblem} (s : SourceLedger502 p)
    (read : ReadActualEvents509 p) : Prop :=
  ∀ q index cell, read q index = some cell →
    ∃ frame : G06OriginalSite498 p, frame ∈ s.frames ∧ HEq frame.frame cell.1.frame

theorem an_empty_g06_frame_list_cannot_give_any_selected_addressed_tree516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (listed : OnlyReadsAlreadyListedG06Frames516 s read) (empty : s.frames = [])
    {q d} (t : OriginalSelectedTree508 p q d) :
    ¬ OriginalTreeAddressed509 read t := by
  intro atTree
  cases t with
  | node e selected kids =>
    obtain ⟨index,readAt⟩ := atTree.1
    obtain ⟨frame,inside,_⟩ := listed _ _ _ readAt
    rw [empty] at inside
    exact List.not_mem_nil inside

namespace Counterexample509

theorem the_exact_held_source_report_does_not_require_a_G06_frame_to_exist516 :
    ledger509.frames = [] ∧ ExactResidualReport508 problem509 ledger509 selectedReport509 :=
  ⟨rfl,the_frozen_selected_report_has_a_real_original_tree_and_write509⟩

theorem for_the_actual_C509_report_no_listed_G06_frames_only_reader_accepts_any_selected_wire516
    (read : ReadActualEvents509 problem509) (limited : OnlyReadsAlreadyListedG06Frames516 ledger509 read) :
    ¬ ∃ w, checkPostwriteFlat516 ledger509 read (.inr selectedReport509) (.inr w) = true := by
  rintro ⟨w,run⟩
  change checkPostwriteFlat516 ledger509 read
    (.inr (.selected site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509))
    (.inr w) = true at run
  obtain ⟨rows,d,t,a,addressed,_⟩ :=
    (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mp ⟨w,run⟩
  exact (an_empty_g06_frame_list_cannot_give_any_selected_addressed_tree516 ledger509 read limited rfl t)
    addressed

theorem the_linear_residual_geometry_ledger_is_not_a_complete_selected_source_catalogue516
    (read : ReadActualEvents509 problem509) (limited : OnlyReadsAlreadyListedG06Frames516 ledger509 read) :
    ¬ CoversOriginalSelectedReports516 ledger509 read := by
  intro covers
  have accepts := (exactly_original_report_coverage_is_needed_for_this_executable_envelope516 ledger509 read).mpr
    covers selectedReport509
  exact for_the_actual_C509_report_no_listed_G06_frames_only_reader_accepts_any_selected_wire516 read limited
    (accepts.mpr the_frozen_selected_report_has_a_real_original_tree_and_write509)

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
