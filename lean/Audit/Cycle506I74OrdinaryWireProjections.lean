import Yulang.GeneralDeclarativeI65I74OrdinaryFixedWireFootprint506

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWhere319 (Capture)

private def malformed506 : G06EquationWire499 := .structural (.app 0 .nil)
private def binder506 : Expr := .variable 14

theorem whole_variable_and_malformed_structural_wire_read_different_footprints506 :
    equationLookups506 .lower binder506 (.particular 0) = [(14,.lower)] ∧
      equationLookups506 .lower binder506 malformed506 = [] := by
  exact ⟨rfl,rfl⟩

theorem nominal_lookup_is_actual_without_an_old_frozen_lookup506 :
    logicalLookups506 .upper (.nominal 9 [binder506]) = [(14,.actual)] ∧
      frozenLookups506 (.nominal 9 [binder506]) = [] := by
  exact ⟨rfl,rfl⟩

theorem matching_structural_nominal_reads_center_using_its_actual_children506 :
    structuralLookups506 .upper (.nominal 9 [binder506])
      (.app 0 (.cons 7 (.capture (.refl 1) (.refl 1)) .nil)) = [(14,.actual)] := rfl

#print axioms capture_agree_parts506
#print axioms original_logical_syntax_depends_on_projected_lookups506
#print axioms original_logical_list_depends_on_projected_lookups506
#print axioms original_structural_check_depends_on_fixed_wire_projection506
#print axioms original_structural_forest_check_depends_on_fixed_wire_projection506
#print axioms original_equation_check_depends_on_fixed_wire_projection506
#print axioms original_frozen_checker_depends_on_three_projections506
#print axioms original_ordinary_head_bool_is_fixed_by_its_projected_lookups506
#print axioms whole_variable_and_malformed_structural_wire_read_different_footprints506
#print axioms nominal_lookup_is_actual_without_an_old_frozen_lookup506
#print axioms matching_structural_nominal_reads_center_using_its_actual_children506

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
