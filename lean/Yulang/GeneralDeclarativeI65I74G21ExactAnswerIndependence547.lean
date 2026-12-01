import Yulang.GeneralDeclarativeI65I74G21BalancedSourceGroundAnswers547

/-! The result is independent of the presentation *once both
presentations are independently certified and resolved*. It does not make a
promise about syntactic acceptance or the time spent to find the witnesses. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Yulang.G21OriginalKind535.SharedPlace546

def HasExactOriginalAnswer (s : State) (seed : Model) (q : SourceQuery)
    (x : Option Answer) : Prop :=
  (x = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
  (x = some .implied ↔ (∃ m, ScopedFit s seed m) ∧ ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
  (x = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m)

theorem there_is_only_one_exact_decision_for_an_actual_original_query
    (s : State) (seed : Model) (q : SourceQuery) {x y : Option Answer}
    (a : HasExactOriginalAnswer s seed q x) (b : HasExactOriginalAnswer s seed q y) :
    x = y := by
  classical
  by_cases existsFit : ∃ m, ScopedFit s seed m
  · by_cases holds : ∀ m, ScopedFit s seed m → sourceQueryHolds q m
    · exact (a.2.1.mpr ⟨existsFit,holds⟩).trans (b.2.1.mpr ⟨existsFit,holds⟩).symm
    · have witness : ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m := by
        apply Classical.byContradiction
        intro empty
        apply holds
        intro m good
        exact Classical.byContradiction (fun bad => empty ⟨m,good,bad⟩)
      exact (a.2.2.mpr witness).trans (b.2.2.mpr witness).symm
  · exact (a.1.mpr existsFit).trans (b.1.mpr existsFit).symm

theorem a_certified_exact_answer_can_be_transported_back_across_visible_permutation
    (s : State) (views : List AuthoredNominal) (permutation : writtenViewsUnchanged s views)
    (seed : Model) (q : SourceQuery) (x : Option Answer)
    (given : HasExactOriginalAnswer (withWrittenViews s views) seed q x) :
    HasExactOriginalAnswer s seed q x := by
  let same := rescheduling_visible_views_preserves_the_original_models_in_the_same_value_frame s views permutation seed
  have ex : (∃ m, ScopedFit (withWrittenViews s views) seed m) ↔ ∃ m, ScopedFit s seed m :=
    ⟨fun ⟨m,fit⟩ => ⟨m,(same m).mpr fit⟩,fun ⟨m,fit⟩ => ⟨m,(same m).mp fit⟩⟩
  have all : (∀ m, ScopedFit (withWrittenViews s views) seed m → sourceQueryHolds q m) ↔
      ∀ m, ScopedFit s seed m → sourceQueryHolds q m :=
    ⟨fun a m h => a m ((same m).mp h),fun a m h => a m ((same m).mpr h)⟩
  exact ⟨given.1.trans (not_congr ex),given.2.1.trans (and_congr ex all),
    given.2.2.trans (a_source_order_change_alone_does_not_make_an_original_row_counterexample_illegal
      s views permutation seed q).symm⟩

theorem independently_certified_presentations_of_the_same_original_views_give_the_same_resolved_answer
    {s : State} {seed : Model} {vs ws : List AuthoredNominal}
    (vSame : writtenViewsUnchanged s vs) (wSame : writtenViewsUnchanged s ws)
    {ks ls : List CapturedArrow} {cs ds keepL keepR}
    (left : sharedBundleFrameData (withWrittenViews s vs) = some (ks,cs,keepL))
    (right : sharedBundleFrameData (withWrittenViews s ws) = some (ls,ds,keepR))
    (vTable wTable : List (List Common.Occurrence)) (q : SourceQuery)
    (vCap : knownCapturedEffects seed.assignment (supportRows vTable) 0 ks)
    (wCap : knownCapturedEffects seed.assignment (supportRows wTable) 0 ls)
    (vSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s vs) keepL) seed)
    (wSeed : Fits (retainedValueSeedFrame543 (withWrittenViews s ws) keepR) seed)
    (vResolves : groundSlotComparison vTable 0 ks ≠ .unknown)
    (wResolves : groundSlotComparison wTable 0 ls ≠ .unknown) :
    answerGroundSharedPlaces (withWrittenViews s vs) vTable q =
      answerGroundSharedPlaces (withWrittenViews s ws) wTable q := by
  apply there_is_only_one_exact_decision_for_an_actual_original_query s seed q
  · exact a_certified_exact_answer_can_be_transported_back_across_visible_permutation s vs vSame seed q _
      (resolved_ground_slot_codes_give_exact_original_answers_including_nested_pairs left vTable q vCap vSeed vResolves)
  · exact a_certified_exact_answer_can_be_transported_back_across_visible_permutation s ws wSame seed q _
      (resolved_ground_slot_codes_give_exact_original_answers_including_nested_pairs right wTable q wCap wSeed wResolves)

end Yulang.G21OriginalKind535.FixedEffect545
