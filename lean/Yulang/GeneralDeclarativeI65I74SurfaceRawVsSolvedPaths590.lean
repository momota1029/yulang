import Yulang.GeneralDeclarativeI65I74SurfaceSolvedReceiverGraph584
import Yulang.GeneralDeclarativeI65I74SurfaceJointGreatest590

/-! Physical paths in the directed raw bounds and in the decoded
regular value graph are different relations on the same payload slots.
K2 reads the latter, and can reach a return cycle from the item without
claiming a direct cycle on the item's own physical slot. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open CommonRoleRegularGraph
open SolvedReceiver584

def rawNext (n : Fin 3) : List (Fin 3) :=
  originalEdges.filterMap (fun (src,dst) => if src = n then some dst else none)

def Returns {A : Type} (next : A → List A) (n : A) : Prop :=
  ∃ m ∈ next n, FiniteWorklist.Path next m n

theorem raw_alias_bounds_return_to_each_other :
    FiniteWorklist.Path rawNext retNode itemNode ∧ FiniteWorklist.Path rawNext itemNode retNode :=
  ⟨.cons (by decide) (.nil _),.cons (by decide) (.nil _)⟩

theorem raw_alias_slots_have_nonempty_returns :
    Returns rawNext retNode ∧ Returns rawNext itemNode :=
  ⟨⟨itemNode,by decide,raw_alias_bounds_return_to_each_other.2⟩,
    ⟨retNode,by decide,raw_alias_bounds_return_to_each_other.1⟩⟩

private theorem raw_no_step_targets_rhs (n : Fin 3) : rhsNode ∉ rawNext n := by
  intro membership
  obtain ⟨⟨u,v⟩,edge,m⟩ := List.mem_filterMap.mp membership
  change (if u = n then some v else none) = some rhsNode at m
  by_cases e : u = n
  · have same : v = rhsNode := Option.some.inj (by simpa [e] using m)
    subst v
    simp [originalEdges,show rhsNode ≠ retNode by decide,show rhsNode ≠ itemNode by decide] at edge
  · simp [e] at m

theorem raw_reach_of_rhs_starts_only_at_rhs {n : Fin 3}
    (p : FiniteWorklist.Path rawNext n rhsNode) : n = rhsNode := by
  have general {x y : Fin 3} (p : FiniteWorklist.Path rawNext x y) :
      y = rhsNode → x = rhsNode := by
    induction p with
    | nil => exact id
    | cons step _ ih =>
      intro eq
      rw [ih eq] at step
      exact False.elim (raw_no_step_targets_rhs _ step)
  exact general p rfl

theorem no_raw_slot_returns_through_the_written_rhs :
    ¬ Returns rawNext rhsNode := by
  rintro ⟨m,step,p⟩
  rw [raw_reach_of_rhs_starts_only_at_rhs p] at step
  exact raw_no_step_targets_rhs _ step

theorem any_nonempty_payload_path_in_the_solved_view_ends_at_return
    (a : ValueComponent) {n m : Fin 3}
    (path : FiniteWorklist.Path (successors (SolvedView583.graphOf (fromKnownCache a))) n m) :
    m = n ∨ m = retNode := by
  induction path with
  | nil => exact .inl rfl
  | @cons source middle target step _ ih =>
    have atReturn : middle = retNode := by
      simpa only [SolvedView583.all_actual_solved_edges_keep_the_written_target,
        List.mem_singleton] using step
    exact .inr (ih.elim (·.trans atReturn) id)

theorem solved_payload_returns_exactly_at_the_physical_return
    (a : ValueComponent) (n : Fin 3) :
    Returns (successors (SolvedView583.graphOf (fromKnownCache a))) n ↔ n = retNode := by
  constructor
  · rintro ⟨m,step,back⟩
    have atReturn : m = retNode := by
      simpa only [SolvedView583.all_actual_solved_edges_keep_the_written_target,
        List.mem_singleton] using step
    exact (any_nonempty_payload_path_in_the_solved_view_ends_at_return a back).elim
      (·.trans atReturn) id
  · rintro rfl
    exact ⟨retNode,by simp [SolvedView583.all_actual_solved_edges_keep_the_written_target],.nil _⟩

theorem solved_item_visits_return_but_never_returns_to_its_own_slot (a : ValueComponent) :
    FiniteWorklist.Path (successors (SolvedView583.graphOf (fromKnownCache a))) itemNode retNode ∧
    ¬ Returns (successors (SolvedView583.graphOf (fromKnownCache a))) itemNode ∧
    CommonRoleGraphBisimulation.regularAt (SolvedView583.graphOf (fromKnownCache a)) itemNode = true :=
  ⟨.cons (by simp [SolvedView583.all_actual_solved_edges_keep_the_written_target]) (.nil _),
    fun h => (show itemNode ≠ retNode by decide) ((solved_payload_returns_exactly_at_the_physical_return a _).mp h),
    SolvedView583.existing_regular_graph_checker_reads_the_item_as_recursive a⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
