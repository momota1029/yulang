import Yulang.GeneralDeclarativeI65I74G07RetainedReport509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)

def originalEventRows509 {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) :
    List (RetainedEquation p.state.base) :=
  List.ofFn fun i => ⟨q,e.frame,i,e.outputs i⟩

mutual
def originalTreeRows509 {p q d} : OriginalSelectedTree508 p q d → List (RetainedEquation p.state.base)
  | .node e _ kids => originalEventRows509 e ++ originalForestRows509 kids

def originalForestRows509 {p qs ds} : OriginalSelectedForest508 p qs ds → List (RetainedEquation p.state.base)
  | .nil => []
  | .cons h t => originalTreeRows509 h ++ originalForestRows509 t
end

def decodeRowWrite509 {s : I72.State} (r : RetainedEquation s) : Check408.Write :=
  ⟨r.occurrence,r.declarationOrdinal,r.outputOrdinal.val,r.request.demand.outputs[r.outputOrdinal],
   r.body,Check408.encodeRhs r.rhs⟩

theorem physical_event_rows_reencode_the_same_demand_writes509 {p : FullProblem} {q : I72.Request}
    (e : Event p.old.state q) :
    (originalEventRows509 e).map decodeRowWrite509 = Check408.encodedEventWrites e := by
  simp only [originalEventRows509,List.map_ofFn,Check408.encodedEventWrites]
  rfl

mutual
theorem physical_tree_rows_reencode_the_exact_preorder_writes509 {p q d}
    (tree : OriginalSelectedTree508 p q d) :
    (originalTreeRows509 tree).map decodeRowWrite509 = exactTreeWrites508 tree := by
  cases tree with
  | node e chosen kids =>
    simp [originalTreeRows509,exactTreeWrites508,physical_event_rows_reencode_the_same_demand_writes509,
      physical_forest_rows_reencode_the_exact_preorder_writes509 kids]

theorem physical_forest_rows_reencode_the_exact_preorder_writes509 {p qs ds}
    (forest : OriginalSelectedForest508 p qs ds) :
    (originalForestRows509 forest).map decodeRowWrite509 = exactForestWrites508 forest := by
  cases forest with
  | nil => rfl
  | cons hd tl => simp [originalForestRows509,exactForestWrites508,
      physical_tree_rows_reencode_the_exact_preorder_writes509 hd,
      physical_forest_rows_reencode_the_exact_preorder_writes509 tl]
end

def appendExactRows509 (p : FullProblem)
    (rows : List (RetainedEquation p.state.base)) : FullProblem :=
  ⟨⟨p.state.base,p.state.retained ++ rows⟩,p.root⟩

theorem appending_original_target_rows_keeps_all_old_constraints509
    (p : FullProblem) (rows : List (RetainedEquation p.state.base)) (m : I72.Model) :
    FitsFull (appendExactRows509 p rows).state m ↔
      FitsFull p.state m ∧ ∀ r ∈ rows, r.Means m := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun r hr => h.2 r (List.mem_append_left rows hr)⟩,
      fun r hr => h.2 r (List.mem_append_right p.state.retained hr)⟩
  · rintro ⟨old,current⟩
    exact ⟨old.1,fun r hr => (List.mem_append.mp hr).elim (old.2 r) (current r)⟩

private def moveSelectedEvent509 {p : FullProblem} {q : I72.Request}
    {e : Event p.old.state q} (rows : List (RetainedEquation p.state.base)) (choice : SelectedEvent508 (p := p) e) :
    SelectedEvent508 (p := appendExactRows509 p rows) e :=
  ⟨choice.tape,choice.picked,choice.origin,choice.ordinal,choice.head,choice.node,choice.safeRaw⟩

mutual
def moveSelectedTree509 {p q d} (rows : List (RetainedEquation p.state.base)) :
    OriginalSelectedTree508 p q d → OriginalSelectedTree508 (appendExactRows509 p rows) q d
  | .node e choice kids => OriginalSelectedTree508.node (p := appendExactRows509 p rows) e (moveSelectedEvent509 rows choice) (moveSelectedForest509 rows kids)

def moveSelectedForest509 {p qs ds} (rows : List (RetainedEquation p.state.base)) :
    OriginalSelectedForest508 p qs ds → OriginalSelectedForest508 (appendExactRows509 p rows) qs ds
  | .nil => .nil
  | .cons hd tl => .cons (moveSelectedTree509 rows hd) (moveSelectedForest509 rows tl)
end

mutual
theorem moving_tree_preserves_original_physical_rows509 {p q d}
    (rows : List (RetainedEquation p.state.base)) (t : OriginalSelectedTree508 p q d) :
    originalTreeRows509 (moveSelectedTree509 rows t) = originalTreeRows509 t := by
  cases t with
  | node e h kids =>
    exact congrArg (fun tail => originalEventRows509 (p := p) e ++ tail)
      (moving_forest_preserves_original_physical_rows509 rows kids)

theorem moving_forest_preserves_original_physical_rows509 {p qs ds}
    (rows : List (RetainedEquation p.state.base)) (t : OriginalSelectedForest508 p qs ds) :
    originalForestRows509 (moveSelectedForest509 rows t) = originalForestRows509 t := by
  cases t with
  | nil => rfl
  | cons h r =>
    have first := congrArg
      (fun firstRows => firstRows ++ originalForestRows509 (moveSelectedForest509 rows r))
      (moving_tree_preserves_original_physical_rows509 rows h)
    have second := congrArg (fun restRows => originalTreeRows509 h ++ restRows)
      (moving_forest_preserves_original_physical_rows509 rows r)
    exact first.trans second
end

theorem moved_tree_reports_the_very_same_ordered_writes509 {p q d}
    (rows : List (RetainedEquation p.state.base)) (t : OriginalSelectedTree508 p q d) :
    exactTreeWrites508 (moveSelectedTree509 rows t) = exactTreeWrites508 t := by
  exact (physical_tree_rows_reencode_the_exact_preorder_writes509 (moveSelectedTree509 rows t)).symm.trans
    ((congrArg (List.map decodeRowWrite509) (moving_tree_preserves_original_physical_rows509 rows t)).trans
      (physical_tree_rows_reencode_the_exact_preorder_writes509 t))

mutual
theorem every_inserted_actual_tree_row_provides_its_same_target509 {p q d}
    (t : OriginalSelectedTree508 p q d)
    (present : ∀ r ∈ originalTreeRows509 t, r ∈ p.state.retained) : ActualFixedRowsTree508 t := by
  cases t with
  | node e h kids =>
    refine ⟨.inl (fun i => present _ ?_),every_inserted_actual_forest_row_provides_its_same_target509 kids ?_⟩
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro r rowAt
      exact present r (List.mem_append_right _ rowAt)

theorem every_inserted_actual_forest_row_provides_its_same_target509 {p qs ds}
    (t : OriginalSelectedForest508 p qs ds)
    (present : ∀ r ∈ originalForestRows509 t, r ∈ p.state.retained) : ActualFixedRowsForest508 t := by
  cases t with
  | nil => trivial
  | cons h r =>
    exact ⟨every_inserted_actual_tree_row_provides_its_same_target509 h
      (fun row hr => present row (List.mem_append_left _ hr)),
      every_inserted_actual_forest_row_provides_its_same_target509 r
      (fun row hr => present row (List.mem_append_right _ hr))⟩
end

/-- After the original typed rows of this exact tree have been appended,
each fit of the new state carries the original dictionary for this tree.
The construction says nothing about the existence of a fit. -/
theorem original_tree_with_its_own_materialized_rows_is_sound509 {p q d}
    (t : OriginalSelectedTree508 p q d) (m : I72.Model)
    (fit : FitsFull (appendExactRows509 p (originalTreeRows509 t)).state m) :
    DictionaryEvidence p.old.state m q d := by
  let rows := originalTreeRows509 t
  let moved := moveSelectedTree509 rows t
  have actual : ActualFixedRowsTree508 moved := by
    apply every_inserted_actual_tree_row_provides_its_same_target509
    intro eq h
    change eq ∈ p.state.retained ++ rows
    apply List.mem_append_right
    rw [moving_tree_preserves_original_physical_rows509 rows t] at h
    exact h
  exact original_residual_selection_tree_has_same_model_dictionary_when_retained508 moved actual m fit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
