import Yulang.GeneralDeclarativeI65I74G21OriginalCaptureEvidenceFrame548

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546

def PreparedLocalCaptureFrame.groundCheck {s : State} {seed : Model}
    (p : PreparedLocalCaptureFrame s seed) (depth : Nat) : Check :=
  frameGroundSlotComparison (finiteCodesFromActualValues depth seed.assignment) p.table 0 p.captures

def materializePreparedLocalCapture {s : State} {seed : Model}
    (p : PreparedLocalCaptureFrame s seed) (depth : Nat) (q : SourceQuery) : Option Model :=
  if p.groundCheck depth = Check.yes then
    (executeCounterfit p.table (bundlePremises p.captures p.ordinary) (lowerQuestion q)).map
      (rebuildCaptured s seed)
  else none

theorem every_materialized_local_evidence_counterfit_is_an_actual_original_fit
    {s : State} {seed out : Model} (p : PreparedLocalCaptureFrame s seed)
    (depth : Nat) (q : SourceQuery)
    (seedOk : Fits (retainedValueSeedFrame543 s p.kept) seed)
    (got : materializePreparedLocalCapture p depth q = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q out := by
  unfold materializePreparedLocalCapture at got
  split at got
  · rename_i check
    have support := prepared_source_evidence_certifies_all_its_absolute_effect_slots p
    have code := finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame depth seed.assignment
    have agree := (a_certified_frame_table_checks_shared_place_agreement_without_changing_values seed.assignment
      (finiteCodesFromActualValues depth seed.assignment) p.table 0 p.captures code support).1 check
    obtain ⟨r,ran,done⟩ := Option.map_eq_some_iff.mp got
    subst out
    obtain ⟨rows,o,_,inside,outside⟩ := executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence ran
    obtain ⟨fit,same⟩ := a_compatible_shared_place_solution_reconstructs_the_original_value_frame
      p.sourceReads support agree seedOk rows
    exact ⟨fit,same,fun h => outside (((lowered_query_reads_the_actual_written_source_row_goal
      q (rebuildCaptured s seed r) (supportRows p.table)).mpr h) o inside)⟩
  · cases got

theorem a_refuted_prepared_local_capture_can_materialize_a_concrete_candidate
    {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed)
    (depth : Nat) (q : SourceQuery) (bad : answerPreparedLocalCapture p depth q = some .refuted) :
    ∃ out, materializePreparedLocalCapture p depth q = some out := by
  unfold answerPreparedLocalCapture answerFromActualGroundSeed answerFrameGroundSharedPlaces at bad
  rw [p.sourceReads] at bad
  change (match p.groundCheck depth with
    | .yes => some (decideRowsCompact (supportedProfiles p.table)
        (bundlePremises p.captures p.ordinary) (lowerQuestion q))
    | .no => some .noModel
    | .unknown => none) = some .refuted at bad
  cases h : p.groundCheck depth
  · rw [h] at bad
    have outcome := Option.some.inj bad
    rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts] at outcome
    obtain ⟨r,ran⟩ := (executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case p.table
      (bundlePremises p.captures p.ordinary) (lowerQuestion q)).mpr outcome
    exact ⟨rebuildCaptured s seed r,by simp [materializePreparedLocalCapture,h,ran]⟩
  · rw [h] at bad
    cases bad
  · rw [h] at bad
    cases bad

end Yulang.G21OriginalKind535.FixedEffect545
