import Yulang.GeneralDeclarativeI65I74I107SourceOrdinaryPackets553

namespace Yulang.I107FixedGoals550
open CommonNominalFullCarrier (Equivalent)
open GeneralDeclarativeI65 (State)

theorem the_constructed_type_is_unchanged_up_to_subtyping_when_the_same_windows_are_listed553
    (m : Assignment550) (before after : List OrdinaryWindow553)
    (same : ∀ x, x ∈ before ↔ x ∈ after) :
    Equivalent (OrdinaryTyAt552 m (lowerUnion553 before)) (OrdinaryTyAt552 m (lowerUnion553 after)) := by
  constructor
  · apply (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553
      m before (lowerUnion553 after)).mpr
    exact fun w mem => every_written_lower_bound_is_below_the_constructed_lower_union553 m after w ((same w).mp mem)
  · apply (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553
      m after (lowerUnion553 before)).mpr
    exact fun w mem => every_written_lower_bound_is_below_the_constructed_lower_union553 m before w ((same w).mpr mem)

theorem the_common_type_property_depends_on_the_actual_windows_not_their_enum_order553
    (m : Assignment550) (before after : List OrdinaryWindow553)
    (same : ∀ w, w ∈ before ↔ w ∈ after) :
    (∃ w, OneTypeForWindows553 m before w) ↔ ∃ w, OneTypeForWindows553 m after w := by
  constructor
  · rintro ⟨w,has⟩
    exact ⟨w,fun x mem => has x ((same x).mpr mem)⟩
  · rintro ⟨w,has⟩
    exact ⟨w,fun x mem => has x ((same x).mp mem)⟩

def reindexCrossReceipts553 {before after : List OrdinaryWindow553}
    (old : CrossMatrix553 before) (f : Fin after.length → Fin before.length) : CrossMatrix553 after :=
  fun i j => old (f i) (f j)

theorem source_cross_receipts_can_be_reindexed_only_using_the_same_ordered_operands553
    (s : State) (lib : G20OrdinarySupply) (before after : List OrdinaryWindow553)
    (old : CrossMatrix553 before) (f : Fin after.length → Fin before.length)
    (same : ∀ j, kthWindow553 after j = kthWindow553 before (f j))
    (onto : ∀ i, ∃ j, f j = i) :
    checkSourceCrossMatrix553 s lib after (reindexCrossReceipts553 old f) = true ↔
    checkSourceCrossMatrix553 s lib before old = true := by
  rw [checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt,
    checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt]
  constructor
  · intro h i j
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨y,rfl⟩ := onto j
    simpa only [reindexCrossReceipts553,crossObligation553,same] using h x y
  · intro h x y
    simpa only [reindexCrossReceipts553,crossObligation553,same] using h (f x) (f y)

end Yulang.I107FixedGoals550
