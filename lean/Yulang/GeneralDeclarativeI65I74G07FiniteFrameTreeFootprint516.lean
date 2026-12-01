import Yulang.GeneralDeclarativeI65I74G07FiniteFrameSameOriginalWrites516

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

/-- Only a definitional-index transport for a proven equal ordered list.
This does not change, permute, or add a where child. -/
def reindexOriginalForestByEqualChildren516 {p ds} {qs other : List I72.Request}
    (equal : qs = other) (forest : OriginalSelectedForest508 p qs ds) :
    OriginalSelectedForest508 p other ds :=
  equal ▸ forest

theorem transport_across_the_same_actual_children_changes_no_preorder_writes516
    {p ds} {qs other : List I72.Request} (equal : qs = other)
    (forest : OriginalSelectedForest508 p qs ds) :
    exactForestWrites508 (reindexOriginalForestByEqualChildren516 equal forest) =
      exactForestWrites508 forest := by
  cases equal
  rfl

mutual
def restoreFiniteSelectedTree516 {p q d} : OriginalSelectedTree508 p q d → OriginalSelectedTree508 p q d
  | .node e selected kids =>
    .node (restoreOriginalEventWithFiniteFrame516 e selected.node)
      (restoreOriginalSelectedEvent516 e selected)
      (reindexOriginalForestByEqualChildren516
        (finite_original_event_preserves_the_entire_written_child_request_list516 e selected.node).symm
        (restoreFiniteSelectedForest516 kids))

def restoreFiniteSelectedForest516 {p qs ds} :
    OriginalSelectedForest508 p qs ds → OriginalSelectedForest508 p qs ds
  | .nil => .nil
  | .cons t tail => .cons (restoreFiniteSelectedTree516 t) (restoreFiniteSelectedForest516 tail)
end

mutual
theorem restoring_the_finite_slots_preserves_every_original_tree_write516 {p q d}
    (t : OriginalSelectedTree508 p q d) :
    exactTreeWrites508 (restoreFiniteSelectedTree516 t) = exactTreeWrites508 t := by
  cases t with
  | node e choice kids =>
    simp only [restoreFiniteSelectedTree516,exactTreeWrites508,
      finite_original_event_preserves_every_literal_output_row_and_its_order516,
      transport_across_the_same_actual_children_changes_no_preorder_writes516,
      restoring_the_finite_slots_preserves_every_original_forest_write516 kids]

theorem restoring_the_finite_slots_preserves_every_original_forest_write516 {p qs ds}
    (f : OriginalSelectedForest508 p qs ds) :
    exactForestWrites508 (restoreFiniteSelectedForest516 f) = exactForestWrites508 f := by
  cases f with
  | nil => rfl
  | cons t rest =>
    simp only [restoreFiniteSelectedForest516,exactForestWrites508,
      restoring_the_finite_slots_preserves_every_original_tree_write516 t,
      restoring_the_finite_slots_preserves_every_original_forest_write516 rest]
end

theorem restored_tree_starts_at_the_same_exact_authored_declaration_and_finite_frame516 {p q d}
    (t : OriginalSelectedTree508 p q d) :
    (restoreFiniteSelectedTree516 t).frame = restoreFiniteOriginalFrame516 t.frame := by
  cases t
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
