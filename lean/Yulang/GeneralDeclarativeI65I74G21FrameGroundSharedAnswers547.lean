import Yulang.GeneralDeclarativeI65I74G21IndexedFrameGroundCaptures547

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)

def answerFrameGroundSharedPlaces (s : State) (lookup : Nat → Option GroundPayloadCode) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (ks,cs,_) ← sharedBundleFrameData s
  match frameGroundSlotComparison lookup table 0 ks with
  | .yes => pure (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
  | .no => pure .noModel
  | .unknown => none

theorem an_exact_seed_variable_lookup_extends_the_actual_fixed_row_answer
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (lookup : Nat → Option GroundPayloadCode) (cert : groundedValueFrame lookup seed.assignment)
    (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (resolves : frameGroundSlotComparison lookup table 0 ks ≠ .unknown) :
    (answerFrameGroundSharedPlaces s lookup table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerFrameGroundSharedPlaces s lookup table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerFrameGroundSharedPlaces s lookup table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  have rep := a_certified_frame_table_checks_shared_place_agreement_without_changing_values
    seed.assignment lookup table 0 ks cert cap
  cases h : frameGroundSlotComparison lookup table 0 ks
  · have eq : answerFrameGroundSharedPlaces s lookup table q = answerCompatibleCapturedBundle s table q := by
      unfold answerFrameGroundSharedPlaces answerCompatibleCapturedBundle
      rw [read]
      change (match frameGroundSlotComparison lookup table 0 ks with
        | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
        | .no => some .noModel
        | .unknown => none) = _
      rw [h]
      rfl
    rw [eq]
    exact every_compatible_shared_bundle_answer_is_exact_for_the_original_fit read cap (rep.1 h) seedOk q
  · have eq : answerFrameGroundSharedPlaces s lookup table q = some .noModel := by
      unfold answerFrameGroundSharedPlaces
      rw [read]
      change (match frameGroundSlotComparison lookup table 0 ks with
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

theorem missing_ground_frame_values_stay_unclassified_when_comparison_is_unresolved
    {s : State} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (lookup : Nat → Option GroundPayloadCode) (table : List (List Common.Occurrence)) (q : SourceQuery)
    (openSlots : frameGroundSlotComparison lookup table 0 ks = .unknown) :
    answerFrameGroundSharedPlaces s lookup table q = none := by
  unfold answerFrameGroundSharedPlaces
  rw [read]
  change (match frameGroundSlotComparison lookup table 0 ks with
    | .yes => some (decideRowsCompact (supportedProfiles table) (bundlePremises ks cs) (lowerQuestion q))
    | .no => some .noModel
    | .unknown => none) = _
  rw [openSlots]

end Yulang.G21OriginalKind535.FixedEffect545
