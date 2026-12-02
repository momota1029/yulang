import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveCoalesced583
import Yulang.CommonRoleGraphBisimulation

/-! The graph is read from actual inferred outer layers. This small
decoder covers only direct singleton records and the precise coalesced
singleton shape for this component. It does not classify arbitrary
unions, nominal names, demand scoping, or candidate selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedView583

open RegularValueTypes
open CommonRoleRegularGraph

abbrev SolvedLayer := Layer Unit (Fin 3 ⊕ Unit)

def singletonField : SolvedLayer → Option (Nat × Fin 3)
  | .record name (.inl child) .emptyRecord => some (name,child)
  | .union (.union (.record name (.inl child) .emptyRecord)
          (.union (.record name' (.inl child') .emptyRecord) .bottom))
      (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom)) =>
      if name = name' ∧ child = child' then some (name,child) else none
  | _ => none

def graphOf (s : Scheme) : Graph 3 := fun n =>
  match singletonField (bottomInstantiation s (.inl n)) with
  | some (nm,c) => .structural nm [c]
  | none => .unresolved

theorem singleton_rejects_a_changed_duplicate_target (label : Nat) :
    singletonField
        (.union (.union (.record label (.inl retNode) .emptyRecord)
          (.union (.record label (.inl rhsNode) .emptyRecord) .bottom))
          (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom))) =
      none := by
  simp [singletonField, show retNode ≠ rhsNode by decide]

theorem singleton_rejects_a_changed_duplicate_label {first second : Nat} (ne : first ≠ second) :
    singletonField
        (.union (.union (.record first (.inl retNode) .emptyRecord)
          (.union (.record second (.inl retNode) .emptyRecord) .bottom))
          (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom))) =
      none := by
  simp [singletonField,ne]

theorem all_actual_solved_nodes_read_the_same_written_field (a : ValueComponent) (n : Fin 3) :
    graphOf (fromKnownCache a) n = .structural a.nextLabel [retNode] := by
  have h : n = retNode ∨ n = rhsNode ∨ n = itemNode := by
    have bound := n.isLt
    have h : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
    exact h.imp Fin.ext (fun x => x.imp Fin.ext Fin.ext)
  rcases h with rfl | rfl | rfl
  · simp [graphOf,known_cache_return_layer,layerOfReturn,labelLayer,singletonField]
  · simp [graphOf,known_cache_rhs_layer,labelLayer,singletonField]
  · simp [graphOf,known_cache_item_layer,layerOfReturn,labelLayer,singletonField]

theorem all_actual_solved_edges_keep_the_written_target (a : ValueComponent) (n : Fin 3) :
    successors (graphOf (fromKnownCache a)) n = [retNode] := by
  simp [successors,all_actual_solved_nodes_read_the_same_written_field]

theorem written_return_has_a_nonempty_actual_cycle (a : ValueComponent) :
    StructuralCycleAt (graphOf (fromKnownCache a)) retNode :=
  ⟨a.nextLabel,[retNode],all_actual_solved_nodes_read_the_same_written_field a retNode,
    retNode,List.mem_cons_self,.nil _⟩

private theorem paths_from_written_return_do_not_change_physical_node (a : ValueComponent)
    {n m : Fin 3} (path : FiniteWorklist.Path (successors (graphOf (fromKnownCache a))) n m)
    (start : n = retNode) : m = retNode := by
  induction path with
  | nil _ => exact start
  | cons edge _ ih =>
    apply ih
    simpa only [all_actual_solved_edges_keep_the_written_target,List.mem_singleton] using edge

theorem physical_item_has_no_direct_cycle (a : ValueComponent) :
    ¬ StructuralCycleAt (graphOf (fromKnownCache a)) itemNode := by
  rintro ⟨k,cs,root,child,member,path⟩
  have raw := all_actual_solved_nodes_read_the_same_written_field a itemNode
  have csEq := (Node.structural.inj (root.symm.trans raw)).2
  subst cs
  have same : child = retNode := List.mem_singleton.mp member
  exact (show itemNode ≠ retNode by decide)
    (paths_from_written_return_do_not_change_physical_node a path same)

theorem item_is_the_same_regular_observation_as_the_cyclic_return (a : ValueComponent) :
    CommonRoleGraphBisimulation.ObservationallyEqual (graphOf (fromKnownCache a)) itemNode retNode := by
  intro depth
  cases depth with
  | zero => rfl
  | succ d =>
    simp only [CommonRoleGraphBisimulation.observe,all_actual_solved_nodes_read_the_same_written_field]

theorem existing_regular_graph_checker_reads_the_item_as_recursive (a : ValueComponent) :
    CommonRoleGraphBisimulation.regularAt (graphOf (fromKnownCache a)) itemNode = true := by
  let g := graphOf (fromKnownCache a)
  apply (CommonRoleGraphBisimulation.regular_at_exact g itemNode).mpr
  right
  refine ⟨⟨a.nextLabel,[retNode],all_actual_solved_nodes_read_the_same_written_field a itemNode⟩,
    retNode,written_return_has_a_nonempty_actual_cycle a,?_⟩
  exact CommonRoleGraphBisimulation.observations_bisimilar g
    (fun n h => by simp [g,all_actual_solved_nodes_read_the_same_written_field] at h) itemNode retNode
    (item_is_the_same_regular_observation_as_the_cyclic_return a)

end SolvedView583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
