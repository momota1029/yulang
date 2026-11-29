import Yulang.GeneralDeclarativeI65I74G07TypedDeepStructuralControl514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation)
open OpenTail414 (rawShapeChildren496 rawStructuralPool496)
open OpenTail414.FiniteClosure496 (Graph)

def groupedShapeRows514 (equations : List Equation) (label : Nat → Nat) : List (Nat × Nat) :=
  equations.flatMap fun row => (rawShapeChildren496 row).map fun child => (label row.left,child)

private theorem filter_prepared_child_rows514 (xs : List Nat) (x a : Nat) :
    ((xs.map fun v => (x,v)).filterMap fun (u,v) => if u = a then some v else none) =
      if x = a then xs else [] := by
  induction xs with
  | nil => simp
  | cons y rest ih =>
    by_cases hit : x = a
    · simp only [List.map_cons,List.filterMap_cons,hit, ↓reduceIte] at ih ⊢
      rw [ih]
    · simp only [List.map_cons,List.filterMap_cons,hit, ↓reduceIte] at ih ⊢
      exact ih

theorem indexed_original_child_order_is_exact_for_every_label_and_actual_equation_list514
    (equations : List Equation) (labels : Nat → Nat) (a : Nat) :
    (collectLiteralNeighbors514 (groupedShapeRows514 equations labels)).getD (labels a) [] =
      equations.flatMap fun e => if labels a = labels e.left then rawShapeChildren496 e else [] := by
  rw [an_indexed_adjacency_row_equals_the_written_outgoing_edge_list514]
  induction equations with
  | nil => rfl
  | cons row tail ih =>
    simp only [groupedShapeRows514,List.flatMap_cons,outgoingLiteral514,List.filterMap_append,
      filter_prepared_child_rows514] at ih ⊢
    rw [ih]
    by_cases h : labels a = labels row.left
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

def shapeOwnerAdjacency514 (s : Raw511) (labels : Nat → Nat) : DirectedAdjacencyIndex514 :=
  collectLiteralNeighbors514 (groupedShapeRows514 s.equations labels)

def rootIndexedShapeChildren514 (index : DirectedAdjacencyIndex514) (labels : Nat → Nat) (a : Nat) : List Nat :=
  index.getD (labels a) []

theorem the_owner_index_keeps_every_ordered_literal_child_list514
    (s : Raw511) (labels : Nat → Nat) :
    rootIndexedShapeChildren514 (shapeOwnerAdjacency514 s labels) labels =
      literalShapeSuccessors514 s (fun a b => labels a == labels b) := by
  funext a
  unfold rootIndexedShapeChildren514 shapeOwnerAdjacency514 literalShapeSuccessors514
  rw [indexed_original_child_order_is_exact_for_every_label_and_actual_equation_list514]
  have child : (fun (e : Equation) => if labels a = labels e.left then rawShapeChildren496 e else []) =
      (fun (e : Equation) => if (labels a == labels e.left) = true then rawShapeChildren496 e else []) := by
    funext e
    simp only [beq_iff_eq]
  rw [child]

def rawSiteWithIndexedShapes514 (s : Raw511) (labels : Nat → Nat) (adj : DirectedAdjacencyIndex514) (site : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let keys := indexReachedTargets514 pool
  let next := fun x => if (keys[x]?).isSome then rootIndexedShapeChildren514 adj labels x else []
  let visited := strictSuccessorReach514 pool next site
  pool.any fun last => visited.contains (some last) && labels last == labels site

theorem indexing_shapes_and_the_guard_keeps_the_entire_original_raw_site_bit514
    (s : Raw511) (labels : Nat → Nat) (site : Nat) :
    rawSiteWithIndexedShapes514 s labels (shapeOwnerAdjacency514 s labels) site =
      originalRawStructuralWorklistBit514 s (fun a b => labels a == labels b) site := by
  let pool := rawStructuralPool496 s site
  have next : (fun x => if ((indexReachedTargets514 pool)[x]?).isSome then
      rootIndexedShapeChildren514 (shapeOwnerAdjacency514 s labels) labels x else []) =
      guardedRawLiteralShapeSuccessors514 s (fun a b => labels a == labels b) site := by
    funext x
    simp only [an_indexed_target_is_present_exactly_when_it_was_actually_listed514,
      the_owner_index_keeps_every_ordered_literal_child_list514,guardedRawLiteralShapeSuccessors514,pool]
  unfold rawSiteWithIndexedShapes514 originalRawStructuralWorklistBit514
  dsimp only
  change pool.any (fun last => (strictSuccessorReach514 pool
    (fun x => if ((indexReachedTargets514 pool)[x]?).isSome then
      rootIndexedShapeChildren514 (shapeOwnerAdjacency514 s labels) labels x else []) site).contains (some last) &&
      labels last == labels site) = _
  rw [next]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
