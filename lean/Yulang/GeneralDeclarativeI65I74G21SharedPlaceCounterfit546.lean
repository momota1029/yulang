import Yulang.GeneralDeclarativeI65I74G21CertifiedSharedPlaceAnswers546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)

def materializeOriginalSharedCounterfit {Atom : Type} [DecidableEq Atom] (s : State) (seed : Model)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Model := do
  let (ks,cs,_) ← sharedBundleFrameData s
  if checkKnownPlaces CapturedArrow.place view ks = .yes then
    let rows ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
    pure (rebuildCaptured s seed rows)
  else none

theorem a_shared_place_counterfit_preserves_original_values_and_native_syntax
    {Atom : Type} [DecidableEq Atom] {s : State} {seed actual : Model}
    {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)} {q : SourceQuery}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (atom : Atom → CommonNominalFullCarrier.Ty)
    (inj : ∀ x y, atom x = atom y → x = y)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (cert : ∀ k ∈ ks, ∀ v, view k = some v →
      encodeActualFiniteArrow atom v.meaning = authoredCanonicalValue540 seed.assignment k.before)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (out : materializeOriginalSharedCounterfit s seed view table q = some actual) :
    ScopedFit s seed actual ∧ actual.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q actual := by
  unfold materializeOriginalSharedCounterfit at out
  rw [read] at out
  change (if checkKnownPlaces CapturedArrow.place view ks = .yes then
    (do let rows ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
        pure (rebuildCaptured s seed rows)) else none) = some actual at out
  split at out
  · rename_i ok
    have yes := original_representative_status_is_checked_against_the_old_authored_values
      atom inj view ks seed cert
    unfold originalRepresentativeStatus at yes
    rw [ok] at yes
    obtain ⟨r,eval,done⟩ := Option.bind_eq_some_iff.mp out
    cases Option.some.inj done
    obtain ⟨holds,w,_,left,right⟩ := executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence eval
    obtain ⟨fit,exactSyntax⟩ :=
      a_compatible_shared_place_solution_reconstructs_the_original_value_frame read cap yes seedOk holds
    exact ⟨fit,exactSyntax,fun h =>
      right (((lowered_query_reads_the_actual_written_source_row_goal q (rebuildCaptured s seed r)
        (supportRows table)).mpr h) w left)⟩
  · cases out

theorem every_refuted_shared_place_query_materializes_an_original_candidate
    {Atom : Type} [DecidableEq Atom] {s : State} (seed : Model)
    {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)} {q : SourceQuery}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (refuted : checkOriginalSamePlaceAnswer s view table q = some .refuted) :
    ∃ actual, materializeOriginalSharedCounterfit s seed view table q = some actual := by
  unfold checkOriginalSamePlaceAnswer at refuted
  rw [read] at refuted
  change checkedRepresentativeAnswer s table (originalRepresentativeStatus view ks) q = some .refuted at refuted
  unfold originalRepresentativeStatus at refuted
  cases check : checkKnownPlaces CapturedArrow.place view ks
  · rw [check] at refuted
    change answerCompatibleCapturedBundle s table q = some .refuted at refuted
    unfold answerCompatibleCapturedBundle at refuted
    rw [read] at refuted
    have low : decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q) = .refuted :=
      Option.some.inj refuted
    rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts] at low
    obtain ⟨r,done⟩ := (executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case
      table (bundlePremises ks cs) (lowerQuestion q)).mpr low
    refine ⟨rebuildCaptured s seed r,?_⟩
    unfold materializeOriginalSharedCounterfit
    rw [read]
    change (if checkKnownPlaces CapturedArrow.place view ks = .yes then
      (do let rows ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
          pure (rebuildCaptured s seed rows)) else none) = _
    simp [check,done]
  · rw [check] at refuted
    simp [checkedRepresentativeAnswer,read] at refuted
  · rw [check] at refuted
    cases refuted

end Yulang.G21OriginalKind535.FixedEffect545
