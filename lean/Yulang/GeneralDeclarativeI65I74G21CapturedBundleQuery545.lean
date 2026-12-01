import Yulang.GeneralDeclarativeI65I74G21DeduplicatedFixedDecision545
import Yulang.GeneralDeclarativeI65I74G21OriginalCapturedBundleFrame545
import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open Common (rowLe)

def answerCapturedBundle (s : State) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,cs,_) ← bundleFrameData s
  pure (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))

theorem every_bundle_answer_is_exact_for_the_original_fit_in_the_given_value_frame
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    (data : bundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed) (q : SourceQuery) :
    (answerCapturedBundle s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerCapturedBundle s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerCapturedBundle s table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  let f := supportRows table
  have give (m : Model) (h : ScopedFit s seed m) :
      fits (bundlePremises ks cs) (fun n => (m.assignment n).2) f :=
    every_original_fit_checks_all_disjoint_bundle_rows data cap h
  have take (r : Rows) (h : fits (bundlePremises ks cs) r f) :
      ScopedFit s seed (rebuildCaptured s seed r) :=
    (every_disjoint_bundle_solution_reconstructs_the_original_value_frame data cap seedOk h).1
  have ex : (∃ r, fits (bundlePremises ks cs) r f) ↔ ∃ m, ScopedFit s seed m :=
    ⟨fun ⟨r,h⟩ => ⟨_,take r h⟩,fun ⟨m,h⟩ => ⟨_,give m h⟩⟩
  have all : (∀ r, fits (bundlePremises ks cs) r f →
      rowLe ((lowerQuestion q).1.rows r f) ((lowerQuestion q).2.rows r f)) ↔
      ∀ m, ScopedFit s seed m → sourceQueryHolds q m := by
    constructor
    · intro h m good
      exact (lowered_query_reads_the_actual_written_source_row_goal q m f).mp (h _ (give m good))
    · intro h r good
      exact (lowered_query_reads_the_actual_written_source_row_goal q (rebuildCaptured s seed r) f).mpr
        (h _ (take r good))
  have bad : (∃ r, fits (bundlePremises ks cs) r f ∧
      ¬ rowLe ((lowerQuestion q).1.rows r f) ((lowerQuestion q).2.rows r f)) ↔
      ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m := by
    constructor
    · rintro ⟨r,good,no⟩
      exact ⟨_,take r good,fun h => no ((lowered_query_reads_the_actual_written_source_row_goal q
        (rebuildCaptured s seed r) f).mpr h)⟩
    · rintro ⟨m,good,no⟩
      exact ⟨_,give m good,fun h => no ((lowered_query_reads_the_actual_written_source_row_goal q m f).mp h)⟩
  have answer := three_answers_keep_inconsistency_and_refutation_separate (actual_finite_anchor_support_certifies_coverage_and_realizability table)
    (c := bundlePremises ks cs) (q := lowerQuestion q)
  have eval : answerCapturedBundle s table q = some (decideRows (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q)) := by
    unfold answerCapturedBundle
    rw [data]
    change some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q)) = _
    rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts]
  simp only [eval,Option.some.injEq]
  exact ⟨answer.1.trans (not_congr ex),answer.2.1.trans (and_congr ex all),answer.2.2.trans bad⟩

def materializeBundleCounterfit (s : State) (seed : Model)
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Model := do
  let (ks,cs,_) ← bundleFrameData s
  let rows ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
  pure (rebuildCaptured s seed rows)

theorem bundle_counterfit_preserves_real_original_values_and_native_syntax
    {s : State} {seed out : Model} {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    {q : SourceQuery} (data : bundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (got : materializeBundleCounterfit s seed table q = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q out := by
  unfold materializeBundleCounterfit at got
  rw [data] at got
  change (do let rows ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
             pure (rebuildCaptured s seed rows)) = some out at got
  obtain ⟨r,eval,done⟩ := Option.bind_eq_some_iff.mp got
  cases Option.some.inj done
  obtain ⟨fit,o,_,yes,no⟩ := executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence eval
  obtain ⟨old,nativeEq⟩ := every_disjoint_bundle_solution_reconstructs_the_original_value_frame data cap seedOk fit
  exact ⟨old,nativeEq,fun h => no (((lowered_query_reads_the_actual_written_source_row_goal q
    (rebuildCaptured s seed r) (supportRows table)).mpr h) o yes)⟩

theorem a_refuted_bundle_query_has_an_executable_fit_candidate
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    {q : SourceQuery} (d : bundleFrameData s = some (ks,cs,kept))
    (bad : answerCapturedBundle s table q = some .refuted) :
    ∃ m, materializeBundleCounterfit s seed table q = some m := by
  unfold answerCapturedBundle at bad
  rw [d] at bad
  have verdict : decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q) = .refuted :=
    Option.some.inj bad
  rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts] at verdict
  obtain ⟨r,made⟩ := (executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case table
    (bundlePremises ks cs) (lowerQuestion q)).mpr verdict
  refine ⟨rebuildCaptured s seed r,?_⟩
  unfold materializeBundleCounterfit
  rw [d]
  change (do let row ← executeCounterfit table (bundlePremises ks cs) (lowerQuestion q)
             pure (rebuildCaptured s seed row)) = _
  rw [made]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
