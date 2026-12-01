import Yulang.GeneralDeclarativeI65I74G21KnownPlaceRepresentatives546

namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Entry Key Atom Occ : Type} [DecidableEq Key] [DecidableEq Atom] [DecidableEq Occ]

def knownPairsAgree (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ))
    (xs : List Entry) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, key a = key b →
    ∀ v w, view a = some v → view b = some w → v.meaning = w.meaning

def fullyDecoded (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) : Prop :=
  ∀ a ∈ xs, ∃ v, view a = some v

omit [DecidableEq Atom] [DecidableEq Occ] in
theorem fully_decoded_flag_names_a_code_for_every_written_entry
    (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) :
    xs.all (fun a => (view a).isSome) = true ↔ fullyDecoded view xs := by
  rw [List.all_eq_true]
  constructor <;> intro done a seen
  · have yes := done a seen
    cases h : view a <;> simp_all
  · obtain ⟨v,h⟩ := done a seen
    simp [h]

theorem the_known_place_outcomes_are_exact_and_keep_unknown_separate
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) :
    (checkKnownPlaces key view xs = .yes ↔ fullyDecoded view xs ∧ knownPairsAgree key view xs) ∧
    (checkKnownPlaces key view xs = .no ↔ ¬ knownPairsAgree key view xs) ∧
    (checkKnownPlaces key view xs = .unknown ↔ ¬ fullyDecoded view xs ∧ knownPairsAgree key view xs) := by
  have exactYes := the_decoded_sublist_check_is_exact_on_finite_arrow_meanings key view xs
  change (checkAnchoredArrows key view (decodedEntries view xs) = .yes ↔ knownPairsAgree key view xs) at exactYes
  have noUnknown := the_decoded_sublist_never_uses_an_unavailable_code key view xs
  have decoded := fully_decoded_flag_names_a_code_for_every_written_entry view xs
  unfold checkKnownPlaces
  cases h : checkAnchoredArrows key view (decodedEntries view xs)
  · cases hh : xs.all (fun a => (view a).isSome) <;> simp_all
  · simp_all
  · exact False.elim (noUnknown h)

theorem every_output_is_invariant_under_permutation_of_the_written_views
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) {xs ys : List Entry}
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    checkKnownPlaces key view xs = checkKnownPlaces key view ys := by
  have ds : fullyDecoded view xs ↔ fullyDecoded view ys :=
    ⟨fun p a h => p a ((same a).mpr h),fun p a h => p a ((same a).mp h)⟩
  have ps : knownPairsAgree key view xs ↔ knownPairsAgree key view ys :=
    ⟨fun p a ha b hb => p a ((same a).mpr ha) b ((same b).mpr hb),
     fun p a ha b hb => p a ((same a).mp ha) b ((same b).mp hb)⟩
  have qx := the_known_place_outcomes_are_exact_and_keep_unknown_separate key view xs
  have qy := the_known_place_outcomes_are_exact_and_keep_unknown_separate key view ys
  cases h : checkKnownPlaces key view xs
  · obtain ⟨d,p⟩ := qx.1.mp h
    exact (qy.1.mpr ⟨ds.mp d,ps.mp p⟩).symm
  · exact (qy.2.1.mpr (fun p => (qx.2.1.mp h) (ps.mpr p))).symm
  · obtain ⟨d,p⟩ := qx.2.2.mp h
    exact (qy.2.2.mpr ⟨fun h => d (ds.mpr h),ps.mp p⟩).symm

end Yulang.G21OriginalKind535.SharedPlace546
