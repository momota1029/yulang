import Yulang.GeneralDeclarativeI65I74SourceSupplyPairedTransitions503
import Yulang.GeneralDeclarativeWitnessLiteral349

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open FiniteWorklist (Path reachable reachable_exact)

local instance : DecidableEq Expr := fun a b =>
  decidable_of_iff (eqExpr a b = true) (eq_expr a b)

def pairedOriginForest503 (rows : List Equation) (start : Expr × Expr) : List (Expr × Expr) :=
  (sourceSubexpressions503 start.1).flatMap fun written =>
    (sourceSubexpressions503 start.2 ++ rows.flatMap (fun row => sourceSubexpressions503 row.right)).map
      fun physical => (written,physical)

theorem every_reached_pair_stays_in_the_independently_bounded_expression_forest503
    {rows : List Equation} {start finish : Expr × Expr}
    (reached : Path (pairedOriginNext503 rows) start finish) :
    finish ∈ pairedOriginForest503 rows start := by
  obtain ⟨_,source,actual⟩ := any_paired_graph_path_has_a_shared_exact_written_and_physical_probe503 reached
  refine List.mem_flatMap.mpr ⟨finish.1,a_pure_written_probe_only_reaches_subexpressions_of_its_own_code503 source,?_⟩
  apply List.mem_map.mpr
  refine ⟨finish.2,?_,rfl⟩
  rcases a_finite_rigid_probe_cannot_create_a_leaf_outside_the_original_forest503 actual with present | ⟨row,old,leaf⟩
  · exact List.mem_append_left _ present
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨row,old,leaf⟩)

abbrev PairedOriginNode503 (rows : List Equation) (start : Expr × Expr) :=
  {n : Expr × Expr // n ∈ pairedOriginForest503 rows start}

def trimPairedOriginNext503 (rows : List Equation) (start : Expr × Expr)
    (x : PairedOriginNode503 rows start) : List (PairedOriginNode503 rows start) :=
  (pairedOriginNext503 rows x.val).filterMap fun n =>
    if h : n ∈ pairedOriginForest503 rows start then some ⟨n,h⟩ else none

theorem checked_forest_nodes_keep_exactly_the_original_edges_between_them503
    {rows : List Equation} {start : Expr × Expr}
    (x y : PairedOriginNode503 rows start) :
    y ∈ trimPairedOriginNext503 rows start x ↔ y.val ∈ pairedOriginNext503 rows x.val := by
  constructor
  · intro there
    obtain ⟨n,next,put⟩ := List.mem_filterMap.mp there
    by_cases inside : n ∈ pairedOriginForest503 rows start
    · simp only [dite_eq_left inside,Option.some.injEq] at put
      exact congrArg Subtype.val put ▸ next
    · simp [inside] at put
  · intro edge
    exact List.mem_filterMap.mpr ⟨y.val,edge,by simp [y.property]⟩

def packedReachablePair503 {rows : List Equation} {start finish : Expr × Expr}
    (p : Path (pairedOriginNext503 rows) start finish) : PairedOriginNode503 rows start :=
  ⟨finish,every_reached_pair_stays_in_the_independently_bounded_expression_forest503 p⟩

theorem any_raw_paired_path_lifts_to_the_finite_forest_graph503
    {rows : List Equation} {start originNode to : Expr × Expr}
    (prefixPath : Path (pairedOriginNext503 rows) start originNode)
    (later : Path (pairedOriginNext503 rows) originNode to) :
    Path (trimPairedOriginNext503 rows start) (packedReachablePair503 prefixPath)
      (packedReachablePair503 (prefixPath.append later)) := by
  induction later with
  | nil => exact .nil _
  | cons edge rest ih =>
    have advanced :=
      prefixPath.append (.cons edge (.nil _))
    exact .cons ((checked_forest_nodes_keep_exactly_the_original_edges_between_them503
      (packedReachablePair503 prefixPath) (packedReachablePair503 advanced)).mpr edge) (ih advanced)

theorem trimmed_paired_paths_are_still_original_paths503
    {rows : List Equation} {start : Expr × Expr} {originNode to : PairedOriginNode503 rows start}
    (p : Path (trimPairedOriginNext503 rows start) originNode to) :
    Path (pairedOriginNext503 rows) originNode.val to.val := by
  induction p with
  | nil => exact .nil _
  | cons first _ rest =>
    exact .cons ((checked_forest_nodes_keep_exactly_the_original_edges_between_them503 _ _).mp first) rest

def pairedOriginSearch503 (rows : List Equation) (start : Expr × Expr) : List (Expr × Expr) :=
  (reachable (trimPairedOriginNext503 rows start) (pairedOriginForest503 rows start).length
    (packedReachablePair503 (.nil start))).map Subtype.val

theorem exact_finite_worklist_search_for_all_shared_original_probe_paths503
    (rows : List Equation) (start finish : Expr × Expr) :
    finish ∈ pairedOriginSearch503 rows start ↔
      ∃ path, OriginProbe502 [] start.1 path finish.1 ∧ OriginProbe502 rows start.2 path finish.2 := by
  let vertices := (pairedOriginForest503 rows start).attach
  let initial : PairedOriginNode503 rows start := packedReachablePair503 (.nil start)
  have all (v : PairedOriginNode503 rows start) : v ∈ vertices := List.mem_attach _ _
  have enough : vertices.length ≤ (pairedOriginForest503 rows start).length := by simp [vertices]
  have exactSearch (v : PairedOriginNode503 rows start) :
      v ∈ reachable (trimPairedOriginNext503 rows start) (pairedOriginForest503 rows start).length initial ↔
      Path (trimPairedOriginNext503 rows start) initial v :=
    reachable_exact _ _ vertices all enough initial v
  constructor
  · intro there
    obtain ⟨node,found,rfl⟩ := List.mem_map.mp there
    exact any_paired_graph_path_has_a_shared_exact_written_and_physical_probe503
      (trimmed_paired_paths_are_still_original_paths503 ((exactSearch node).mp found))
  · rintro ⟨path,written,physical⟩
    have raw := any_two_original_probes_with_same_actions_yield_a_paired_graph_path503 written physical
    have found := any_raw_paired_path_lifts_to_the_finite_forest_graph503 (.nil start) raw
    exact List.mem_map.mpr ⟨_,(exactSearch _).mpr found,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
