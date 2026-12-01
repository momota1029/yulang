import Yulang.GeneralDeclarativeI65I74I107SourceOrdinaryPackets553

namespace Yulang.I107FixedGoals550

open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model Fits)

def groupWindowsBySourceCentre554 {n p : Nat}
    (centre : Fin n → Fin p) (windows : Fin n → List OrdinaryWindow553) (j : Fin p) :
    List OrdinaryWindow553 :=
  (List.finRange n).flatMap (fun k => if centre k = j then windows k else [])

theorem group_membership_means_the_window_comes_from_a_slot_with_that_centre554
    {n p : Nat} (centre : Fin n → Fin p) (windows : Fin n → List OrdinaryWindow553)
    (j : Fin p) (w : OrdinaryWindow553) :
    w ∈ groupWindowsBySourceCentre554 centre windows j ↔
      ∃ k, centre k = j ∧ w ∈ windows k := by
  rw [groupWindowsBySourceCentre554,List.mem_flatMap]
  constructor
  · rintro ⟨k,_,has⟩
    by_cases h : centre k = j
    · exact ⟨k,h,by simpa [h] using has⟩
    · simp [h] at has
  · rintro ⟨k,rfl,has⟩
    exact ⟨k,List.mem_finRange k,by simpa using has⟩

def FitsLinkedSourceCentres554 {n p : Nat} (m : Assignment550)
    (centre : Fin n → Fin p) (windows : Fin n → List OrdinaryWindow553) (values : Fin p → TyTerm Nat) :
    Prop :=
  ∀ k, OneTypeForWindows553 m (windows k) (values (centre k))

theorem the_linked_tuple_fits_iff_each_group_has_one_type_at_its_original_centre554
    {n p : Nat} (m : Assignment550) (centre : Fin n → Fin p)
    (windows : Fin n → List OrdinaryWindow553) (values : Fin p → TyTerm Nat) :
    FitsLinkedSourceCentres554 m centre windows values ↔
      ∀ j, OneTypeForWindows553 m (groupWindowsBySourceCentre554 centre windows j) (values j) := by
  constructor
  · intro fit j w present
    obtain ⟨k,rfl,inSlot⟩ := (group_membership_means_the_window_comes_from_a_slot_with_that_centre554
      centre windows j w).mp present
    exact fit k w inSlot
  · intro byGroup k w present
    exact byGroup (centre k) w ((group_membership_means_the_window_comes_from_a_slot_with_that_centre554
      centre windows (centre k) w).mpr ⟨k,rfl,present⟩)

theorem linked_centres_exist_iff_all_cross_bounds_hold_between_windows_with_the_same_centre554
    {n p : Nat} (m : Assignment550) (centre : Fin n → Fin p)
    (windows : Fin n → List OrdinaryWindow553) :
    (∃ v, FitsLinkedSourceCentres554 m centre windows v) ↔
      ∀ j, AllCrossBounds553 m (groupWindowsBySourceCentre554 centre windows j) := by
  constructor
  · rintro ⟨v,fit⟩ j
    exact one_common_type_implies_all_cross_bounds_including_the_diagonal553
      ((the_linked_tuple_fits_iff_each_group_has_one_type_at_its_original_centre554 m centre windows v).mp fit j)
  · intro crosses
    let v := fun j => lowerUnion553 (groupWindowsBySourceCentre554 centre windows j)
    exact ⟨v,(the_linked_tuple_fits_iff_each_group_has_one_type_at_its_original_centre554 m centre windows v).mpr
      (fun j => all_cross_bounds_make_the_lower_union_a_common_actual_type553 (crosses j))⟩

theorem attested_group_cross_bounds_supply_a_written_tuple_for_the_supplied_centre_links554
    {n p : Nat} (centre : Fin n → Fin p) (windows : Fin n → List OrdinaryWindow553)
    (s : State) (lib : G20OrdinarySupply)
    (packet : (j : Fin p) → CrossMatrix553 (groupWindowsBySourceCentre554 centre windows j))
    (pass : ∀ j, checkSourceCrossMatrix553 s lib (groupWindowsBySourceCentre554 centre windows j) (packet j) = true)
    (m : Model) (fit : Fits s m) :
    FitsLinkedSourceCentres554 m.assignment centre windows
      (fun j => lowerUnion553 (groupWindowsBySourceCentre554 centre windows j)) := by
  apply (the_linked_tuple_fits_iff_each_group_has_one_type_at_its_original_centre554 _ centre windows _).mpr
  intro j
  exact a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553
    s lib _ (packet j) (pass j) m fit

def extremeBySlot554 (k : Fin 2) : List OrdinaryWindow553 :=
  if k.val = 0 then [bottomClosedWindow553] else [topClosedWindow553]

theorem each_slot_can_fit_while_its_original_shared_centre_cannot554 (m : Assignment550) :
    (∀ k, ∃ t, OneTypeForWindows553 m (extremeBySlot554 k) t) ∧
    ¬ (∃ v, FitsLinkedSourceCentres554 m (fun _ : Fin 2 => (0 : Fin 1)) extremeBySlot554 v) := by
  constructor
  · intro k
    by_cases h : k.val = 0
    · refine ⟨.bottom,?_⟩
      intro w hw
      have eq : w = bottomClosedWindow553 := by simpa [extremeBySlot554,h] using hw
      subst w
      exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
    · refine ⟨.top,?_⟩
      intro w hw
      have eq : w = topClosedWindow553 := by simpa [extremeBySlot554,h] using hw
      subst w
      exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · rintro ⟨v,p⟩
    have low := p (0 : Fin 2) bottomClosedWindow553 (by simp [extremeBySlot554])
    have high := p (1 : Fin 2) topClosedWindow553 (by simp [extremeBySlot554])
    have notDown := (ordinary_extreme_endpoints_use_the_actual_kernel_comparison552 extremeInvariantTable552 m).2.2.2
    exact notDown (.ordinary (CommonNominalFullCarrier.subtype_trans high.1 low.2))

end Yulang.I107FixedGoals550
