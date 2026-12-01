import Yulang.GeneralDeclarativeI65I74I107NominalCentresSound554

namespace Yulang.I107FixedGoals550.LinkedNominalProfiles554

open NominalCentresSound554
open ConcreteCentreCarrier554 (Assignment)
open CommonDeclaredNominalInspection (Registry)
open CommonNominalFullCarrier (Ty Subtype subtype_trans)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)

def rowsToColumns554 {n : Nat} (rows : List (Fin n → OrdinaryWindow)) (k : Fin n) :
    List OrdinaryWindow := rows.map (fun row => row k)

def FitsOriginalCentreRows554 {n p : Nat} (m : Assignment) (keys : Fin n → Fin p)
    (rows : List (Fin n → OrdinaryWindow)) (values : Fin p → Ty) : Prop :=
  ∀ row ∈ rows, ∀ k,
    Subtype ((row k).1.eval CommonNominalFullCarrier.model m) (values (keys k)) ∧
    Subtype (values (keys k)) ((row k).2.eval CommonNominalFullCarrier.model m)

theorem the_original_row_constraints_can_be_checked_across_any_two_rows_at_same_source_key554
    {n p : Nat} (m : Assignment) (keys : Fin n → Fin p) (rows : List (Fin n → OrdinaryWindow)) :
    (∃ values, FitsOriginalCentreRows554 m keys rows values) ↔
    (∀ a ∈ rows, ∀ b ∈ rows, ∀ k l, keys k = keys l →
      Subtype ((a k).1.eval CommonNominalFullCarrier.model m) ((b l).2.eval CommonNominalFullCarrier.model m)) := by
  constructor
  · rintro ⟨_,fit⟩ a ha b hb k l same
    have lower := (fit a ha k).1
    rw [same] at lower
    exact subtype_trans lower (fit b hb l).2
  · intro crosses
    obtain ⟨v,fit⟩ := (ConcreteCentreCarrier554.actual_full_carrier_has_a_common_type_at_each_supplied_centre_iff_all_linked_windows_cross554
      m keys (rowsToColumns554 rows)).mpr (by
        intro k l same a ha b hb
        obtain ⟨rowA,presentA,rfl⟩ := List.mem_map.mp ha
        obtain ⟨rowB,presentB,rfl⟩ := List.mem_map.mp hb
        exact crosses rowA presentA rowB presentB k l same)
    exact ⟨v,fun row hr k => fit k (row k) (List.mem_map.mpr ⟨row,hr,rfl⟩)⟩

theorem one_fitting_centre_tuple_implies_the_pairwise_existing_declared_nominal_checks554
    {n p : Nat} {reg : Registry} {m : Assignment} {key : Nat}
    (declared : reg[key]? = some (invariantDeclaration554 n))
    (keys : Fin n → Fin p) (rows : List (Fin n → OrdinaryWindow))
    (has : ∃ v, FitsOriginalCentreRows554 m keys rows v) :
    ∀ a ∈ rows, ∀ b ∈ rows,
      ContextDerives reg m false (invariantNominal554 key a) (invariantNominal554 key b) := by
  obtain ⟨_,fit⟩ := has
  intro a ha b hb
  apply (real_nominal_comparison_in_the_registered_ordinary_invariant_fragment_is_slotwise554 declared a b).mpr
  intro k x hx y hy
  have xx : x = a k ∨ x = b k := by simpa using hx
  have yy : y = a k ∨ y = b k := by simpa using hy
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl
  · exact subtype_trans (fit a ha k).1 (fit a ha k).2
  · exact subtype_trans (fit a ha k).1 (fit b hb k).2
  · exact subtype_trans (fit b hb k).1 (fit a ha k).2
  · exact subtype_trans (fit b hb k).1 (fit b hb k).2

theorem when_each_declared_slot_has_its_own_key_the_existing_pairwise_checks_are_also_sufficient554
    {n : Nat} {reg : Registry} {m : Assignment} {key : Nat}
    (declared : reg[key]? = some (invariantDeclaration554 n))
    (rows : List (Fin n → OrdinaryWindow))
    (pairwise : ∀ a ∈ rows, ∀ b ∈ rows,
      ContextDerives reg m false (invariantNominal554 key a) (invariantNominal554 key b)) :
    ∃ v, FitsOriginalCentreRows554 m id rows v := by
  apply (the_original_row_constraints_can_be_checked_across_any_two_rows_at_same_source_key554 m id rows).mpr
  intro a ha b hb k l same
  change k = l at same
  subst l
  exact (real_nominal_comparison_in_the_registered_ordinary_invariant_fragment_is_slotwise554 declared a b).mp
    (pairwise a ha b hb) k _ (by simp) _ (by simp)

end Yulang.I107FixedGoals550.LinkedNominalProfiles554
