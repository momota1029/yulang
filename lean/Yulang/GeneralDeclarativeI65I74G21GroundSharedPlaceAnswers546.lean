import Yulang.GeneralDeclarativeI65I74G21IndexedGroundCaptures546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)

def answerGroundSharedPlaces (s : State) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,cs,_) ← sharedBundleFrameData s
  match groundSlotComparison table 0 ks with
  | .yes => pure (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
  | .no => pure .noModel
  | .unknown => none

theorem resolved_ground_slot_codes_give_exact_original_answers_including_nested_pairs
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (resolves : groundSlotComparison table 0 ks ≠ .unknown) :
    (answerGroundSharedPlaces s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerGroundSharedPlaces s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerGroundSharedPlaces s table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  have rep := exact_ground_slots_validate_original_representatives_without_a_value_oracle
    seed.assignment table 0 ks cap
  cases h : groundSlotComparison table 0 ks
  · have eq : answerGroundSharedPlaces s table q = answerCompatibleCapturedBundle s table q := by
      unfold answerGroundSharedPlaces answerCompatibleCapturedBundle
      rw [read]
      change (match groundSlotComparison table 0 ks with
        | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
        | .no => some .noModel
        | .unknown => none) = _
      rw [h]
      rfl
    rw [eq]
    exact every_compatible_shared_bundle_answer_is_exact_for_the_original_fit read cap (rep.1 h) seedOk q
  · have eq : answerGroundSharedPlaces s table q = some .noModel := by
      unfold answerGroundSharedPlaces
      rw [read]
      change (match groundSlotComparison table 0 ks with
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

theorem unsupported_ground_payloads_do_not_become_false_no_model_answers
    {s : State} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept)) (table : List (List Common.Occurrence)) (q : SourceQuery)
    (openSlots : groundSlotComparison table 0 ks = .unknown) :
    answerGroundSharedPlaces s table q = none := by
  unfold answerGroundSharedPlaces
  rw [read]
  change (match groundSlotComparison table 0 ks with
    | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
    | .no => some .noModel
    | .unknown => none) = _
  rw [openSlots]

end Yulang.G21OriginalKind535.FixedEffect545
