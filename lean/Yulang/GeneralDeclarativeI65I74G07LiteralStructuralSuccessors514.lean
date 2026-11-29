import Yulang.GeneralDeclarativeI65I74G07StrictSuccessorWorklist514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414 (rawStructuralPool496 rawShapeChildren496 rawAliasGraph496 checkRawSiteCycle496
  initialRawStructuralGraph496 raw_structural_graph_contained496)
open OpenTail414.FiniteClosure496 (Graph Contained run)
open GeneralDeclarativeGraphRows321 (shapeOf)

def literalShapeSuccessors514 (s : Raw511) (alias : Graph) (a : Nat) : List Nat :=
  s.equations.flatMap (fun row => if alias a row.left then rawShapeChildren496 row else [])

theorem literal_shape_successors_are_exactly_the_real_owned_children514
    (s : Raw511) (alias : Graph) (a b : Nat) :
    b ∈ literalShapeSuccessors514 s alias a ↔
      s.equations.any (fun row => alias a row.left && (rawShapeChildren496 row).contains b) = true := by
  simp only [literalShapeSuccessors514,List.mem_flatMap,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨row,found,child⟩
    cases owned : alias a row.left with
    | false => simp [owned] at child
    | true => exact ⟨row,found,owned,by simpa only [owned, ↓reduceIte] using child⟩
  · rintro ⟨row,found,owned,child⟩
    exact ⟨row,found,by simpa only [owned, ↓reduceIte] using child⟩

def guardedRawLiteralShapeSuccessors514 (s : Raw511) (alias : Graph) (site a : Nat) : List Nat :=
  if (rawStructuralPool496 s site).contains a then literalShapeSuccessors514 s alias a else []

theorem the_raw_callback_lists_exactly_children_of_the_original_raw_shape_graph514
    (s : Raw511) (alias : Graph) (agree : alias = rawAliasGraph496 s) (site a b : Nat) :
    b ∈ guardedRawLiteralShapeSuccessors514 s alias site a ↔ initialRawStructuralGraph496 s site a b = true := by
  subst alias
  unfold guardedRawLiteralShapeSuccessors514 initialRawStructuralGraph496
  cases guard : (rawStructuralPool496 s site).contains a <;>
    simp [literal_shape_successors_are_exactly_the_real_owned_children514]

def originalRawStructuralWorklistBit514 (s : Raw511) (alias : Graph) (site : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let seen := strictSuccessorReach514 pool (guardedRawLiteralShapeSuccessors514 s alias site) site
  pool.any fun last => seen.contains (some last) && alias last site

theorem raw_structural_worklist_keeps_exactly_the_original_raw_site_cycle_bit514
    (s : Raw511) (alias : Graph) (agree : alias = rawAliasGraph496 s) (site : Nat) :
    originalRawStructuralWorklistBit514 s alias site = checkRawSiteCycle496 s site := by
  have read (a b : Nat) :
      (strictSuccessorReach514 (rawStructuralPool496 s site)
        (guardedRawLiteralShapeSuccessors514 s alias site) a).contains (some b) =
        run (rawStructuralPool496 s site) (initialRawStructuralGraph496 s site) a b := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    exact for_any_exact_outgoing_callback_the_strict_worklist_reads_the_old_graph514 _ _ _
      (raw_structural_graph_contained496 s site)
      (the_raw_callback_lists_exactly_children_of_the_original_raw_shape_graph514 s alias agree site) a b
  simp only [originalRawStructuralWorklistBit514,checkRawSiteCycle496,read site]
  rw [agree]

theorem the_mixed_structure_callback_reads_the_historical_child_edges514
    (s : Raw511) (d : Graph) (a b : Nat) :
    b ∈ literalShapeSuccessors514 s (cachedAliasOn512 d) a ↔ cachedMixedStructuralOn512 s d a b = true := by
  rw [literal_shape_successors_are_exactly_the_real_owned_children514]
  unfold cachedMixedStructuralOn512
  have each (row : GeneralDeclarativeHead320.Equation) :
      (rawShapeChildren496 row).contains b =
        ((shapeOf row.right).map fun head => head.children.contains b).getD false := by
    cases obs : shapeOf row.right <;> simp [rawShapeChildren496,obs]
  simp only [each]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
