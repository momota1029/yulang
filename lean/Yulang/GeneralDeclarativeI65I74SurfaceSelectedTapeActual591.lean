import Yulang.GeneralDeclarativeI65I74SurfaceSelectedTapeReads591
import Yulang.GeneralDeclarativeI65I74SurfaceQuotedBoundary591

/-! Apply the entire joint tape and stage statement to both actual
positive files; no hypothetical runner or check result is assumed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1 S1.S2 S1.S2.S3 S1.S2.S3.Acceptance589

theorem actual_seed_and_keep_use_the_entire_shared_tape_and_stage_theorem :
    (∃ c t p s, Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 c t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage seedFile 10 c p s ∧ ReportTapeReads t 10 writtenSeedReport ∧
      SelectedWhereAlignment seedFile s writtenSeedReport) ∧
    (∃ c t p s, Emit574.emit captureFile 10 = some t ∧ ExactTape captureFile 10 c t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage captureFile 10 c p s ∧ ReportTapeReads t 10 writtenKeepReport ∧
      SelectedWhereAlignment captureFile s writtenKeepReport) :=
  ⟨positive_file_gate_has_one_shared_tape_and_stage_with_exact_authored_reads
      actual_seed_with_hand_read_reference_is_accepted,
    positive_file_gate_has_one_shared_tape_and_stage_with_exact_authored_reads
      actual_keep_with_hand_read_reference_is_accepted⟩

theorem actual_keep_reads_no_where_child_at_the_selected_root :
    (Emit574.emittedTape captureFile 10).child 8 .literalWhere = none := by
  obtain ⟨_,t,_,_,em,_,_,_,_,read,_⟩ :=
    actual_seed_and_keep_use_the_entire_shared_tape_and_stage_theorem.2
  have same : Emit574.emittedTape captureFile 10 = t := Option.some.inj em
  rw [same]
  exact read.2.2

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
