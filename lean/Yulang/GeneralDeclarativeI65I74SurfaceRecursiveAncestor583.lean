import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583

/-! Shape control for the existing quotient-aware recurrence flag.
Changing only the labelled item constructor leaves successor identities
unchanged. That alone must not make an ancestor equal to its cyclic
descendant. This is a graph regression, not a new surface program. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedView583

open CommonRoleRegularGraph CommonRoleGraphBisimulation

def changedItemLabel (a : ValueComponent) (other : Nat) : Graph 3 :=
  fun n => if n = itemNode then .structural other [retNode] else graphOf (fromKnownCache a) n

theorem changing_only_item_label_keeps_exactly_the_successor_ids
    (a : ValueComponent) (other : Nat) (n : Fin 3) :
    successors (changedItemLabel a other) n = [retNode] := by
  by_cases same : n = itemNode
  · simp [successors,changedItemLabel,same]
  · simp [successors,changedItemLabel,same,all_actual_solved_nodes_read_the_same_written_field]

private theorem changed_graph_cycle_can_only_be_return
    (a : ValueComponent) (other : Nat) (n : Fin 3)
    (cycle : StructuralCycleAt (changedItemLabel a other) n) :
    n = retNode := by
  obtain ⟨tag,xs,head,c,member,path⟩ := cycle
  have membership : c ∈ successors (changedItemLabel a other) n := by
    simpa [successors,head] using member
  have hc : c = retNode := by
    simpa only [changing_only_item_label_keeps_exactly_the_successor_ids,List.mem_singleton]
      using membership
  have keep : ∀ {u v : Fin 3}, FiniteWorklist.Path (successors (changedItemLabel a other)) u v →
      u = retNode → v = retNode := by
    intro u v p
    induction p with
    | nil _ => exact id
    | cons edge _ ih =>
      intro _
      apply ih
      simpa only [changing_only_item_label_keeps_exactly_the_successor_ids,List.mem_singleton]
        using edge
  exact keep path hc

theorem unequal_ancestor_of_the_same_cycle_is_not_classified_recursive
    (a : ValueComponent) (other : Nat) (ne : other ≠ a.nextLabel) :
    regularAt (changedItemLabel a other) itemNode = false := by
  have no : ¬ RegularAt (changedItemLabel a other) itemNode := by
    rintro (raw | ⟨_, n, cyc, eqv⟩)
    · exact (show itemNode ≠ retNode by decide) (changed_graph_cycle_can_only_be_return _ _ _ raw)
    · have r := changed_graph_cycle_can_only_be_return _ _ _ cyc
      subst n
      have eq := bisimilar_observations (changedItemLabel a other) itemNode retNode ((bisimilar_exact ..).mpr eqv) 1
      have discr : retNode ≠ itemNode := by decide
      simp [observe,changedItemLabel,discr,all_actual_solved_nodes_read_the_same_written_field] at eq
      exact ne eq
  cases h : regularAt (changedItemLabel a other) itemNode
  · rfl
  · exact False.elim (no ((regular_at_exact ..).mp h))

end SolvedView583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
