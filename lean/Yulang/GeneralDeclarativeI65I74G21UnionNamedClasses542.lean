import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def checkUnionRowEquality542 (cs : List UnionRowConstraint541) (a b : RowTerm Nat) : Bool :=
  checkDistinctFiniteUnionSliceEntailment541 cs a b && checkDistinctFiniteUnionSliceEntailment541 cs b a

def pureUnionEquality542 (cs : List UnionRowConstraint541) (a b : RowTerm Nat) : Prop :=
  ∀ m : AuthoredAssignment541, ModelsActualUnionSlice541 cs m →
    a.eval CommonNominalFullCarrier.model m = b.eval CommonNominalFullCarrier.model m

theorem checking_mutual_union_inclusion_is_exactly_actual_row_equality542
    (cs : List UnionRowConstraint541) (a b : RowTerm Nat) :
    checkUnionRowEquality542 cs a b = true ↔ pureUnionEquality542 cs a b := by
  simp only [checkUnionRowEquality542, Bool.and_eq_true, deduplicated_union_checker_returns_the_same_boolean541,
    finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541]
  constructor
  · rintro ⟨ab,ba⟩ m hm
    exact Common.rowLe_antisymm (ab m hm) (ba m hm)
  · intro eq
    constructor <;> intro m hm <;> rw [eq m hm] <;> exact Common.rowLe_refl _

def unionNamedClass542 (cs : List UnionRowConstraint541) (names : List Nat) (root : Nat) : Nat :=
  (names.find? (fun n => checkUnionRowEquality542 cs (.var root) (.var n))).getD root

theorem a_chosen_union_class_representative_has_the_actual_row_of_its_source542
    (cs : List UnionRowConstraint541) (names : List Nat) (root : Nat) :
    pureUnionEquality542 cs (.var root) (.var (unionNamedClass542 cs names root)) := by
  unfold unionNamedClass542
  cases found : names.find? (fun n => checkUnionRowEquality542 cs (.var root) (.var n)) with
  | none => exact fun _ _ => rfl
  | some n =>
    exact (checking_mutual_union_inclusion_is_exactly_actual_row_equality542 _ _ _).mp
      (List.find?_some (p := fun a => checkUnionRowEquality542 cs (.var root) (.var a)) found)

theorem equal_original_effects_search_with_identical_union_class_predicates542
    (cs : List UnionRowConstraint541) {a b : Nat}
    (equal : pureUnionEquality542 cs (.var a) (.var b)) :
    (fun n => checkUnionRowEquality542 cs (.var a) (.var n)) =
      (fun n => checkUnionRowEquality542 cs (.var b) (.var n)) := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [checking_mutual_union_inclusion_is_exactly_actual_row_equality542,
    checking_mutual_union_inclusion_is_exactly_actual_row_equality542]
  constructor
  · intro h m fit
    exact (equal m fit).symm.trans (h m fit)
  · intro h m fit
    exact (equal m fit).trans (h m fit)

theorem finite_union_named_colors_identify_exactly_equal_effects_on_the_roster542
    (cs : List UnionRowConstraint541) (names : List Nat) {a b : Nat} (member : a ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
    pureUnionEquality542 cs (.var a) (.var b) := by
  constructor
  · intro same m fit
    have left := a_chosen_union_class_representative_has_the_actual_row_of_its_source542 cs names a m fit
    have right := a_chosen_union_class_representative_has_the_actual_row_of_its_source542 cs names b m fit
    rw [same] at left
    exact left.trans right.symm
  · intro eq
    unfold unionNamedClass542
    rw [equal_original_effects_search_with_identical_union_class_predicates542 cs eq]
    cases found : names.find? (fun n => checkUnionRowEquality542 cs (.var b) (.var n)) with
    | some n => rfl
    | none =>
      have self : checkUnionRowEquality542 cs (.var b) (.var a) = true :=
        (checking_mutual_union_inclusion_is_exactly_actual_row_equality542 _ _ _).mpr
          (fun m fit => (eq m fit).symm)
      exact False.elim ((List.find?_eq_none.mp found) a member self)

end Yulang.G21OriginalKind535
