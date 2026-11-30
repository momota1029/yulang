import Yulang.GeneralDeclarativeI65I74G21IndexedLiteralCaptures546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)

def answerLiteralSharedPlaces (s : State) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,cs,_) ← sharedBundleFrameData s
  match literalSlotComparison table 0 ks with
  | .yes => pure (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
  | .no => pure .noModel
  | .unknown => none

theorem resolved_literal_slot_codes_give_exact_answers_without_a_caller_supplied_comparer
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (resolves : literalSlotComparison table 0 ks ≠ .unknown) :
    (answerLiteralSharedPlaces s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerLiteralSharedPlaces s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerLiteralSharedPlaces s table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  have rep := exact_supported_slots_can_certify_original_representatives_or_exhibit_a_conflict
    seed.assignment table 0 ks cap
  cases h : literalSlotComparison table 0 ks
  · have eq : answerLiteralSharedPlaces s table q = answerCompatibleCapturedBundle s table q := by
      unfold answerLiteralSharedPlaces answerCompatibleCapturedBundle
      rw [read]
      change (match literalSlotComparison table 0 ks with
        | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
        | .no => some .noModel
        | .unknown => none) = _
      rw [h]
      rfl
    rw [eq]
    exact every_compatible_shared_bundle_answer_is_exact_for_the_original_fit read cap (rep.1 h) seedOk q
  · have eq : answerLiteralSharedPlaces s table q = some .noModel := by
      unfold answerLiteralSharedPlaces
      rw [read]
      change (match literalSlotComparison table 0 ks with
        | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
        | .no => some .noModel
        | .unknown => none) = _
      rw [h]
    have noneFit := original_shared_place_value_conflict_has_no_scoped_fit read (rep.2 h)
    refine ⟨⟨fun _ => noneFit,fun _ => eq⟩,?_,?_⟩
    · constructor
      · rw [eq]
        intro impossible
        cases impossible
      · exact fun h => False.elim (noneFit h.1)
    · constructor
      · rw [eq]
        intro impossible
        cases impossible
      · rintro ⟨m,fit,_⟩
        exact False.elim (noneFit ⟨m,fit⟩)
  · exact False.elim (resolves h)

theorem unknown_literal_slot_comparison_is_not_an_actual_no_model_answer
    {s : State} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept)) (table : List (List Common.Occurrence)) (q : SourceQuery)
    (openSlots : literalSlotComparison table 0 ks = .unknown) :
    answerLiteralSharedPlaces s table q = none := by
  unfold answerLiteralSharedPlaces
  rw [read]
  change (match literalSlotComparison table 0 ks with
    | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
    | .no => some .noModel
    | .unknown => none) = _
  rw [openSlots]

end Yulang.G21OriginalKind535.FixedEffect545
