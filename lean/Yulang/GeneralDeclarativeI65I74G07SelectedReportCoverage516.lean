import Yulang.GeneralDeclarativeI65I74G07PostwriteFlatEnvelope516

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply507)

/-- One actual representative of the fixed report, not the entire
space of proof-relevant elaboration frames. -/
def CoversOriginalSelectedReports516 {p : FullProblem} (s : SourceLedger502 p)
    (read : ReadActualEvents509 p) : Prop :=
  ∀ k lo hi key r, ExactResidualReport508 p s (.selected k lo hi key r) →
    ∃ rows : List (RetainedEquation p.state.base),
      OriginalCataloguedProposal509 s read k lo hi key r rows

theorem exactly_original_report_coverage_is_needed_for_this_executable_envelope516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    (∀ r, (∃ w, checkPostwriteFlat516 s read (.inr r) (.inr w) = true) ↔
      ExactResidualReport508 p s r) ↔ CoversOriginalSelectedReports516 s read := by
  constructor
  · intro all k lo hi key r before
    exact (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mp
      ((all (.selected k lo hi key r)).mpr before)
  · intro cover r
    constructor
    · rintro ⟨w,ran⟩
      exact (every_accepted_postwrite_wire_is_original_and_meaningful_at_its_fixed_epoch516 s read r w ran).1
    · intro before
      cases r with
      | rawRoot => exact (residual_scope_raw_iff_original_root_cycle508 s).mpr before
      | values k lo hi => exact (residual_value_envelope_iff_original_receipt508 s k lo hi).mpr before
      | selected k lo hi key r =>
        exact (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mpr
          (cover k lo hi key r before)

/-- This only names what the specific executable candidate still needs.
It does not augment the fixed premise or prove that a reader exists. -/
def PostwriteFrameCoverageFromFixedSupply516 : Prop :=
  SourceSupply507 → ∀ p : FullProblem,
    ∃ read : (s : SourceLedger502 p) → ReadActualEvents509 p,
      ∀ s, CoversOriginalSelectedReports516 s (read s)

theorem the_frozen_postwrite_goal_follows_if_the_actual_source_supplies_report_coverage516
    (cover : PostwriteFrameCoverageFromFixedSupply516) : G07Goal515 := by
  intro supplied p
  obtain ⟨read,covered⟩ := cover supplied p
  refine ⟨fun s => checkPostwriteFlat516 s (read s),?_,?_,?_,?_,?_⟩
  · intro s
    exact (postwrite_flat_retains_the_old_flat_and_mixed_tag_laws516 s (read s)).1
  · intro s
    exact (postwrite_flat_retains_the_old_flat_and_mixed_tag_laws516 s (read s)).2
  · intro s
    exact (postwrite_flat_reads_the_original_raw_root_iff_and_raw_priority516 s (read s)).1
  · intro s
    exact (postwrite_flat_reads_the_original_raw_root_iff_and_raw_priority516 s (read s)).2
  · intro s r
    exact ⟨fun w run => every_accepted_postwrite_wire_is_original_and_meaningful_at_its_fixed_epoch516 s (read s) r w run,
      ((exactly_original_report_coverage_is_needed_for_this_executable_envelope516 s (read s)).mpr (covered s) r).mpr⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
