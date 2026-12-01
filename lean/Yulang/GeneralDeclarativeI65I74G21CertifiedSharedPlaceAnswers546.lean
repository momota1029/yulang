import Yulang.GeneralDeclarativeI65I74G21ActualSharedPlaceCheck546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open GeneralDeclarativeI65 (State Model Fits)

theorem a_read_shared_place_answer_is_exact_when_the_certified_comparison_is_resolved
    {Atom : Type} [DecidableEq Atom] {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (atom : Atom → CommonNominalFullCarrier.Ty)
    (inj : ∀ x y, atom x = atom y → x = y)
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (cert : ∀ k ∈ ks, ∀ v, view k = some v →
      encodeActualFiniteArrow atom v.meaning = authoredCanonicalValue540 seed.assignment k.before)
    (resolved : checkKnownPlaces CapturedArrow.place view ks ≠ .unknown)
    (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed) :
    (checkOriginalSamePlaceAnswer s view table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (checkOriginalSamePlaceAnswer s view table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (checkOriginalSamePlaceAnswer s view table q = some .refuted ↔
       ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  cases c : checkKnownPlaces CapturedArrow.place view ks
  · have evidence := original_representative_status_is_checked_against_the_old_authored_values
      atom inj view ks seed cert
    have yes : originalRepresentativeStatus view ks = .compatible := by simp [originalRepresentativeStatus,c]
    rw [yes] at evidence
    have eval : checkOriginalSamePlaceAnswer s view table q = answerCompatibleCapturedBundle s table q := by
      unfold checkOriginalSamePlaceAnswer
      rw [read]
      change checkedRepresentativeAnswer s table (originalRepresentativeStatus view ks) q = _
      rw [yes]
      rfl
    simp only [eval]
    exact every_compatible_shared_bundle_answer_is_exact_for_the_original_fit read cap evidence seedOk q
  · obtain ⟨eval,no⟩ := certified_shared_place_conflict_makes_the_actual_original_frame_unsatisfiable
      read atom inj view cert c table q
    refine ⟨⟨fun _ => no,fun _ => eval⟩,?_,?_⟩
    · constructor
      · rw [eval]
        intro impossible
        cases impossible
      · exact fun h => False.elim (no h.1)
    · constructor
      · rw [eval]
        intro impossible
        cases impossible
      · rintro ⟨m,fit,_⟩
        exact False.elim (no ⟨m,fit⟩)
  · exact False.elim (resolved c)

theorem an_unresolved_original_representation_never_claims_inconsistency
    {Atom : Type} [DecidableEq Atom] {s : State} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (view : CapturedArrow → Option (ArrowViewCode Atom Common.Occurrence))
    (openCheck : checkKnownPlaces CapturedArrow.place view ks = .unknown)
    (table : List (List Common.Occurrence)) (q : SourceQuery) :
    checkOriginalSamePlaceAnswer s view table q = none := by
  unfold checkOriginalSamePlaceAnswer
  rw [read]
  change checkedRepresentativeAnswer s table (originalRepresentativeStatus view ks) q = _
  simp [originalRepresentativeStatus,openCheck,checkedRepresentativeAnswer]

end Yulang.G21OriginalKind535.FixedEffect545
