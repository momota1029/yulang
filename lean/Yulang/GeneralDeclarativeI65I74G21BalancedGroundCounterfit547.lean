import Yulang.GeneralDeclarativeI65I74G21BalancedSourceGroundAnswers547

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546

def materializeBalancedGroundCounterfit (s : State) (seed : Model)
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Model := do
  let vs ← recoverBalancedWrittenCaptures s.current.visible
  let pr := withWrittenViews s vs
  let (ks,cs,_) ← sharedBundleFrameData pr
  if groundSlotComparison table 0 ks = Check.yes then
    let r ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
    pure (rebuildCaptured pr seed r)
  else none

theorem a_balanced_ground_counterfit_keeps_the_exact_original_visible_state_and_native_syntax
    {s : State} {vs : List AuthoredNominal} {seed out : Model} {ks : List CapturedArrow} {cs kept}
    {table : List (List Common.Occurrence)} {q : SourceQuery}
    (gathered : recoverBalancedWrittenCaptures s.current.visible = some vs)
    (read : sharedBundleFrameData (withWrittenViews s vs) = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 (withWrittenViews s vs) kept) seed)
    (result : materializeBalancedGroundCounterfit s seed table q = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q out := by
  let pr := withWrittenViews s vs
  unfold materializeBalancedGroundCounterfit at result
  rw [gathered] at result
  change (do let (a,b,_) ← sharedBundleFrameData pr
             if groundSlotComparison table 0 a = Check.yes then
               let r ← executeCounterfit table (bundlePremises a b) (lowerQuestion q)
               pure (rebuildCaptured pr seed r)
             else none) = some out at result
  rw [read] at result
  change (if groundSlotComparison table 0 ks = Check.yes then
    (do let r ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
        pure (rebuildCaptured pr seed r)) else none) = some out at result
  split at result
  · rename_i agree
    have compatible := (exact_ground_slots_validate_original_representatives_without_a_value_oracle
      seed.assignment table 0 ks cap).1 agree
    obtain ⟨r,ran,finished⟩ := Option.bind_eq_some_iff.mp result
    cases Option.some.inj finished
    obtain ⟨holds,w,_,yes,no⟩ := executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence ran
    obtain ⟨fit,exactSyntax⟩ := a_compatible_shared_place_solution_reconstructs_the_original_value_frame
      read cap compatible seedOk holds
    exact ⟨(the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly gathered seed _).mpr fit,
      exactSyntax,fun h => no (((lowered_query_reads_the_actual_written_source_row_goal q (rebuildCaptured pr seed r)
        (supportRows table)).mpr h) w yes)⟩
  · cases result

theorem any_refuted_balanced_answer_has_a_concretely_materialized_candidate
    {s : State} {vs : List AuthoredNominal} (seed : Model) {ks : List CapturedArrow} {cs kept}
    {table : List (List Common.Occurrence)} {q : SourceQuery}
    (gathered : recoverBalancedWrittenCaptures s.current.visible = some vs)
    (read : sharedBundleFrameData (withWrittenViews s vs) = some (ks,cs,kept))
    (bad : answerBalancedSourceGround s table q = some .refuted) :
    ∃ out, materializeBalancedGroundCounterfit s seed table q = some out := by
  let pr := withWrittenViews s vs
  unfold answerBalancedSourceGround at bad
  rw [gathered] at bad
  change answerGroundSharedPlaces pr table q = some .refuted at bad
  unfold answerGroundSharedPlaces at bad
  rw [read] at bad
  change (match groundSlotComparison table 0 ks with
    | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
    | .no => some .noModel
    | .unknown => none) = some .refuted at bad
  cases h : groundSlotComparison table 0 ks
  · rw [h] at bad
    have low := Option.some.inj bad
    rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts] at low
    obtain ⟨r,ran⟩ := (executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case
      table (bundlePremises ks cs) (lowerQuestion q)).mpr low
    refine ⟨rebuildCaptured pr seed r,?_⟩
    unfold materializeBalancedGroundCounterfit
    rw [gathered]
    change (do let (a,b,_) ← sharedBundleFrameData pr
               if groundSlotComparison table 0 a = Check.yes then
                 let x ← executeCounterfit table (bundlePremises a b) (lowerQuestion q)
                 pure (rebuildCaptured pr seed x)
               else none) = _
    rw [read]
    change (if groundSlotComparison table 0 ks = Check.yes then
      (do let x ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
          pure (rebuildCaptured pr seed x)) else none) = _
    simp [h,ran]
  · rw [h] at bad
    cases bad
  · rw [h] at bad
    cases bad

end Yulang.G21OriginalKind535.FixedEffect545
