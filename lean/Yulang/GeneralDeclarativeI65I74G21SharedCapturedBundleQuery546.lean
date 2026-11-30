import Yulang.GeneralDeclarativeI65I74G21DeduplicatedFixedDecision545
import Yulang.GeneralDeclarativeI65I74G21SharedCapturedOriginalFrame546
import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open Common (rowLe)

def answerCompatibleCapturedBundle (s : State) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,cs,_) ← sharedBundleFrameData s
  pure (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))

theorem every_compatible_shared_bundle_answer_is_exact_for_the_original_fit
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    (data : sharedBundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (reps : samePlaceRepresentatives ks seed.assignment)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed) (q : SourceQuery) :
    (answerCompatibleCapturedBundle s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerCompatibleCapturedBundle s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerCompatibleCapturedBundle s table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  let f := supportRows table
  have give (m : Model) (h : ScopedFit s seed m) :
      fits (bundlePremises ks cs) (fun n => (m.assignment n).2) f :=
    (every_original_shared_place_fit_checks_rows_and_representatives data cap h).1
  have take (r : Rows) (h : fits (bundlePremises ks cs) r f) :
      ScopedFit s seed (rebuildCaptured s seed r) :=
    (a_compatible_shared_place_solution_reconstructs_the_original_value_frame data cap reps seedOk h).1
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
  have eval : answerCompatibleCapturedBundle s table q = some (decideRows (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q)) := by
    unfold answerCompatibleCapturedBundle
    rw [data]
    change some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q)) = _
    rw [deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts]
  simp only [eval,Option.some.injEq]
  exact ⟨answer.1.trans (not_congr ex),answer.2.1.trans (and_congr ex all),answer.2.2.trans bad⟩


inductive RepresentativeStatus where
  | compatible | conflict | unknown
  deriving Repr, DecidableEq

def checkedRepresentativeAnswer (s : State) (table : List (List Common.Occurrence))
    (status : RepresentativeStatus) (q : SourceQuery) : Option Answer :=
  match status with
  | .compatible => answerCompatibleCapturedBundle s table q
  | .conflict => (sharedBundleFrameData s).map (fun _ => .noModel)
  | .unknown => none

def representativeStatusIsValid (ks : List CapturedArrow) (seed : Model) : RepresentativeStatus → Prop
  | .compatible => samePlaceRepresentatives ks seed.assignment
  | .conflict => ¬ samePlaceRepresentatives ks seed.assignment
  | .unknown => True

theorem unknown_representatives_do_not_create_a_counterfit_or_a_no_model_verdict
    (s : State) (t : List (List Common.Occurrence)) (q : SourceQuery) :
    checkedRepresentativeAnswer s t .unknown q = none := rfl

theorem verified_same_place_value_conflict_produces_no_model_never_a_refutation
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (bad : representativeStatusIsValid ks seed .conflict) (t : List (List Common.Occurrence)) (q : SourceQuery) :
    checkedRepresentativeAnswer s t .conflict q = some .noModel ∧ ¬ ∃ m, ScopedFit s seed m := by
  refine ⟨?_,original_shared_place_value_conflict_has_no_scoped_fit read bad⟩
  simp [checkedRepresentativeAnswer,read]

end Yulang.G21OriginalKind535.FixedEffect545
