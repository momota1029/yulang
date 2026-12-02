import Yulang.GeneralDeclarativeI65I74SurfaceJointLeast590

/-! The legal lossy model is pointwise greatest in this specific
component. Its RHS is the one-field record of any, not any itself. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes
open Yulang.RigidValueLayers (rigidLayer)

theorem legal_lossy_valuation_is_greatest_at_all_three_slots
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges g v) (n : Fin 3) :
    Across g (v n) (anyReturnGraph a.nextLabel) (anyReturnVal n) := by
  intro d
  by_cases nIsRhs : n = rhsNode
  · subst n
    have rig : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
    have direction := (fit.1 rhsNode rig).1 d
    have shape : StructuralBase.Subtype rowLe ((g (v rhsNode)).eval (observe g d))
        (.record a.nextLabel (observe g d (v retNode)) .emptyRecord) :=
      by simpa [At,ValueComponent.graph,rigidLayer,Layer.map,Layer.eval,NestedValueSolver.recordType] using direction
    have bound : StructuralBase.Subtype rowLe (observe g d (v retNode))
        (observe (anyReturnGraph a.nextLabel) d false) := by
      cases d with
      | zero => exact .refl _
      | succ k => exact .top _
    refine .trans shape ?_
    exact one_field_monotone _ bound
  · have pos : anyReturnVal n = false := by simp [anyReturnVal,nIsRhs]
    rw [pos]
    exact .top _

theorem computed_principal_and_legal_lossy_solutions_are_strictly_distinct (a : ValueComponent) :
    (∀ n, Across (bottomInstantiation (fromKnownCache a)) (.inl n)
      (anyReturnGraph a.nextLabel) (anyReturnVal n)) ∧
    ¬ Across (anyReturnGraph a.nextLabel) (anyReturnVal itemNode)
      (bottomInstantiation (fromKnownCache a)) (.inl itemNode) := by
  refine ⟨fun n => legal_lossy_valuation_is_greatest_at_all_three_slots a _ _
    (actual_solver_gives_the_regular_principal_solution a).sound n,?_⟩
  intro h
  apply lossy_any_is_not_below_the_valid_recursive_item a
  intro d
  exact .trans (h d) ((all_bottom_slots_observe_the_identical_recursive_value a itemNode).1 d)

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
