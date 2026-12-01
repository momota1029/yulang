import Yulang.GeneralDeclarativeI65I74G21BalancedWrittenCaptureRecovery547

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546

def answerBalancedSourceGround (s : State) (table : List (List Common.Occurrence))
    (q : SourceQuery) : Option Answer := do
  let views ← recoverBalancedWrittenCaptures s.current.visible
  answerGroundSharedPlaces (withWrittenViews s views) table q

theorem a_balanced_pairing_answer_keeps_the_semantics_of_the_unreordered_actual_state
    {s : State} {views : List AuthoredNominal} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (gathered : recoverBalancedWrittenCaptures s.current.visible = some views)
    (read : sharedBundleFrameData (withWrittenViews s views) = some (ks,cs,kept))
    (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 (withWrittenViews s views) kept) seed)
    (resolved : groundSlotComparison table 0 ks ≠ .unknown) :
    (answerBalancedSourceGround s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerBalancedSourceGround s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerBalancedSourceGround s table q = some .refuted ↔
       ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  let relocated := withWrittenViews s views
  have fit (m : Model) : ScopedFit s seed m ↔ ScopedFit relocated seed m :=
    the_recovered_balanced_bundle_preserves_an_actual_old_fit_exactly gathered seed m
  have existsFit : (∃ m, ScopedFit relocated seed m) ↔ ∃ m, ScopedFit s seed m :=
    ⟨fun ⟨m,h⟩ => ⟨m,(fit m).mpr h⟩,fun ⟨m,h⟩ => ⟨m,(fit m).mp h⟩⟩
  have allFit : (∀ m, ScopedFit relocated seed m → sourceQueryHolds q m) ↔
      ∀ m, ScopedFit s seed m → sourceQueryHolds q m :=
    ⟨fun p m h => p m ((fit m).mp h),fun p m h => p m ((fit m).mpr h)⟩
  have witness : (∃ m, ScopedFit relocated seed m ∧ ¬ sourceQueryHolds q m) ↔
      ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m :=
    ⟨fun ⟨m,h,no⟩ => ⟨m,(fit m).mpr h,no⟩,fun ⟨m,h,no⟩ => ⟨m,(fit m).mp h,no⟩⟩
  have run : answerBalancedSourceGround s table q = answerGroundSharedPlaces relocated table q := by
    unfold answerBalancedSourceGround
    rw [gathered]
    rfl
  rw [run]
  have q' := resolved_ground_slot_codes_give_exact_original_answers_including_nested_pairs read table q cap seedOk resolved
  exact ⟨q'.1.trans (not_congr existsFit),q'.2.1.trans (and_congr existsFit allFit),q'.2.2.trans witness⟩

theorem a_source_outside_the_balanced_readable_fragment_stays_unclassified
    (s : State) (tab : List (List Common.Occurrence)) (q : SourceQuery)
    (stuck : recoverBalancedWrittenCaptures s.current.visible = none) :
    answerBalancedSourceGround s tab q = none := by
  unfold answerBalancedSourceGround
  simp [stuck]

end Yulang.G21OriginalKind535.FixedEffect545
