import Yulang.GeneralDeclarativeI65I74G21ActualOriginalUnionFrame542
import Yulang.GeneralDeclarativeI65I74G21UnionClassesRealized542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)

def selectedFullUnionFit542 (s : State) (seed : Model)
    (cs : List UnionRowConstraint541) (names : List Nat) : Model :=
  restoreFullUnionFrameModel542 s seed
    (oneActualUnionSeparatingAssignment542 cs (allNamedUnionQueries542 names))

theorem the_finite_union_separator_rebuilds_one_actual_fitting_source_model542
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (compiled : compileOriginalFullUnionFrame542 s = some cs) (oldFit : Fits s seed)
    (names : List Nat) :
    Fits s (selectedFullUnionFit542 s seed cs names) :=
  any_fitting_union_assignment_lifts_to_original_full_fit_with_an_old_seed542 compiled oldFit
    (the_one_common_union_separator_satisfies_all_actual_written_premises542 _ _)

theorem selected_original_fit_realizes_every_named_class_from_the_pure_union_table542
    (s : State) (seed : Model) (cs : List UnionRowConstraint541) (names : List Nat)
    {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ((selectedFullUnionFit542 s seed cs names).assignment a).2 =
        ((selectedFullUnionFit542 s seed cs names).assignment b).2 :=
  computed_union_classes_match_actual_row_values_in_the_single_named_separator542 cs names ha hb

theorem computed_union_colors_characterize_named_row_equality_in_every_original_fit542
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (compiled : compileOriginalFullUnionFrame542 s = some cs) (old : Fits s seed)
    (names : List Nat) {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
      ∀ m, Fits s m → (m.assignment a).2 = (m.assignment b).2 := by
  constructor
  · intro same m hm
    exact (finite_union_named_colors_identify_exactly_equal_effects_on_the_roster542 cs names ha).mp
      same m.assignment (actual_model_projection_satisfies_every_compiled_row_union542 compiled hm)
  · intro all
    exact (selected_original_fit_realizes_every_named_class_from_the_pure_union_table542
      s seed cs names ha hb).mpr (all _ (the_finite_union_separator_rebuilds_one_actual_fitting_source_model542
        compiled old names))

end Yulang.G21OriginalKind535
