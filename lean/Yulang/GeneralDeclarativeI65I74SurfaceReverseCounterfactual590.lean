import Yulang.GeneralDeclarativeI65I74SurfaceJointInstances590

/-! A negative control, not a solver change. Adding a return→RHS
raw bound to the original one-way input would preserve the least
value but collapse the whole observational model family to it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes
open Yulang.RigidValueLayers (rigidLayer)

def counterfactualEdges : List (NestedValueSolver.Edge 3) :=
  (retNode,rhsNode) :: originalEdges

private theorem field_is_rigid_only_at_rhs (a : ValueComponent) {i : Fin 3}
    (nonvar : a.graph i ≠ .var) : i = rhsNode := by
  by_cases h : i = rhsNode
  · exact h
  · exact False.elim (nonvar (by simp [ValueComponent.graph,h]))

private theorem finite_observed_return_is_below_its_written_record
    (a : ValueComponent) {A : Type} {g : Graph Unit A} {v : Fin 3 → A}
    (bad : RegularNestedModels.Models rowLe a.graph counterfactualEdges g v) (d : Nat) :
    StructuralBase.Subtype rowLe ((g (v retNode)).eval (observe g d))
      (.record a.nextLabel (observe g d (v retNode)) .emptyRecord) := by
  have rig : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
  have rhs := (bad.1 rhsNode rig).1 d
  have reverse := bad.2 (retNode,rhsNode) List.mem_cons_self d
  exact .trans reverse rhs

private theorem counterfactual_return_is_below_the_independent_loop
    (a : ValueComponent) {A : Type} {g : Graph Unit A} {v : Fin 3 → A}
    (bad : RegularNestedModels.Models rowLe a.graph counterfactualEdges g v) :
    Across g (v retNode) (explicitLoop a.nextLabel) () := by
  intro d
  induction d with
  | zero => exact finite_observed_return_is_below_its_written_record a bad 0
  | succ k ih =>
    exact .trans (finite_observed_return_is_below_its_written_record a bad (k+1))
      (one_field_monotone _ ih)

theorem reverse_edge_collapses_all_slots_to_the_independent_type
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A) :
    RegularNestedModels.Models rowLe a.graph counterfactualEdges g v ↔
    ∀ n, Across g (v n) (explicitLoop a.nextLabel) () ∧
      Across (explicitLoop a.nextLabel) () g (v n) := by
  constructor
  · intro augmented
    have orig : RegularNestedModels.Models rowLe a.graph originalEdges g v :=
      ⟨augmented.1,fun e h => augmented.2 e (List.mem_cons_of_mem _ h)⟩
    intro n
    refine ⟨?_,explicit_loop_is_below_the_entire_original_valuation a g v orig n⟩
    have bound := n.isLt
    have casesN : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
    rcases casesN with ret|rhs|item
    · have eq : n = retNode := Fin.ext ret
      subst n
      exact counterfactual_return_is_below_the_independent_loop a augmented
    · have eq : n = rhsNode := Fin.ext rhs
      subst n
      intro d
      have rig : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
      have shape := (augmented.1 rhsNode rig).1 d
      have lower : StructuralBase.Subtype rowLe (observe g d (v retNode))
          (observe (explicitLoop a.nextLabel) d ()) := by
        cases d with
        | zero => exact .refl _
        | succ k => exact counterfactual_return_is_below_the_independent_loop a augmented k
      exact .trans shape (one_field_monotone _ lower)
    · have eq : n = itemNode := Fin.ext item
      subst n
      intro d
      exact .trans (orig.2 (itemNode,retNode) (by simp [originalEdges]) d)
        (counterfactual_return_is_below_the_independent_loop a augmented d)
  · intro every
    constructor
    · intro n rigid
      have eq := field_is_rigid_only_at_rhs a rigid
      subst n
      constructor <;> intro d
      · have lower : StructuralBase.Subtype rowLe (observe (explicitLoop a.nextLabel) d ())
            (observe g d (v retNode)) := by
          cases d with
          | zero => exact .refl _
          | succ k => exact (every retNode).2 k
        exact .trans ((every rhsNode).1 d) (one_field_monotone _ lower)
      · have lower : StructuralBase.Subtype rowLe (observe g d (v retNode))
            (observe (explicitLoop a.nextLabel) d ()) := by
          cases d with
          | zero => exact .refl _
          | succ k => exact (every retNode).1 k
        exact .trans (one_field_monotone _ lower) ((every rhsNode).2 d)
    · intro edge _ d
      exact .trans ((every edge.1).1 d) ((every edge.2).2 d)

theorem unchanged_bottom_satisfies_both_distinct_raw_model_families (a : ValueComponent) :
    JointLeast a (bottomInstantiation (fromKnownCache a)) Sum.inl ∧
    RegularNestedModels.Models rowLe a.graph counterfactualEdges
      (bottomInstantiation (fromKnownCache a)) Sum.inl ∧
    RegularNestedModels.Models rowLe a.graph originalEdges (anyReturnGraph a.nextLabel) anyReturnVal ∧
    ¬ RegularNestedModels.Models rowLe a.graph counterfactualEdges (anyReturnGraph a.nextLabel) anyReturnVal := by
  obtain ⟨fit,no⟩ := installing_a_raw_reverse_rhs_edge_would_change_the_model_set a
  exact ⟨actual_bottom_is_least_at_all_three_slots_together a,
    (reverse_edge_collapses_all_slots_to_the_independent_type a _ _).mpr
      (all_bottom_slots_observe_the_identical_recursive_value a),fit,no⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
