import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveAllInstances583

/-! I-114 audit: the existing bottom scheme is a pointwise least
simultaneous valuation on the represented three-node component. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes
open Yulang.RigidValueLayers (rigidLayer)

private theorem physical_node_trichotomy (n : Fin 3) :
    n = retNode ∨ n = rhsNode ∨ n = itemNode := by
  have fit := n.isLt
  have h : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
  rcases h with h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

theorem one_field_monotone (label : Nat) {x y : StructuralBase.Ty Unit}
    (h : StructuralBase.Subtype rowLe x y) :
    StructuralBase.Subtype rowLe (.record label x .emptyRecord) (.record label y .emptyRecord) := by
  apply StructuralBase.Subtype.record (.field .empty) (.field .empty)
  · intro k v atK
    by_cases e : k = label
    · exact ⟨x,by simp [StructuralBase.Ty.lookup,e]⟩
    · simp [StructuralBase.Ty.lookup,e] at atK
  · intro k a b atA atB
    by_cases e : k = label
    · simp [StructuralBase.Ty.lookup,e] at atA atB
      simpa [← atA, ← atB] using h
    · simp [StructuralBase.Ty.lookup,e] at atA

theorem explicit_loop_is_below_the_entire_original_valuation
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges g v) :
    ∀ n, Across (explicitLoop a.nextLabel) () g (v n) := by
  intro n
  rcases physical_node_trichotomy n with rfl|rfl|rfl
  · exact explicit_loop_is_below_every_admissible_return a g v fit
  · intro depth
    have rig : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
    have original := (fit.1 rhsNode rig).2 depth
    have shaped : StructuralBase.Subtype rowLe
        (.record a.nextLabel (observe g depth (v retNode)) .emptyRecord)
        ((g (v rhsNode)).eval (observe g depth)) :=
      by simpa [At,ValueComponent.graph,rigidLayer,Layer.map,Layer.eval,NestedValueSolver.recordType] using original
    have returns : StructuralBase.Subtype rowLe
        (observe (explicitLoop a.nextLabel) depth ()) (observe g depth (v retNode)) := by
      cases depth with
      | zero => exact .refl _
      | succ d => exact explicit_loop_is_below_every_admissible_return a g v fit d
    exact .trans (one_field_monotone _ returns) shaped
  · exact explicit_loop_is_below_every_admissible_item a g v fit

theorem all_bottom_slots_observe_the_identical_recursive_value
    (a : ValueComponent) (n : Fin 3) :
    Across (bottomInstantiation (fromKnownCache a)) (.inl n) (explicitLoop a.nextLabel) () ∧
    Across (explicitLoop a.nextLabel) () (bottomInstantiation (fromKnownCache a)) (.inl n) := by
  rcases physical_node_trichotomy n with rfl|rfl|rfl
  · exact ⟨fun d => (coalesced_return_and_loop_agree_at_all_depths a (d+1)).1,
      fun d => (coalesced_return_and_loop_agree_at_all_depths a (d+1)).2⟩
  · constructor <;> intro d <;> rw [known_cache_rhs_layer]
    · exact one_field_monotone _ (coalesced_return_and_loop_agree_at_all_depths a d).1
    · exact one_field_monotone _ (coalesced_return_and_loop_agree_at_all_depths a d).2
  · exact coalesced_item_observes_exactly_the_independent_loop a

def JointLeast (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A) : Prop :=
  RegularNestedModels.Models rowLe a.graph originalEdges g v ∧
  ∀ (B : Type) (parameter : Graph Unit B) (rhs : Fin 3 → B),
    RegularNestedModels.Models rowLe a.graph originalEdges parameter rhs →
    ∀ n, Across g (v n) parameter (rhs n)

theorem actual_bottom_is_least_at_all_three_slots_together (a : ValueComponent) :
    JointLeast a (bottomInstantiation (fromKnownCache a)) Sum.inl := by
  refine ⟨(actual_solver_gives_the_regular_principal_solution a).sound,?_⟩
  intro A g v fit n depth
  exact .trans ((all_bottom_slots_observe_the_identical_recursive_value a n).1 depth)
    (explicit_loop_is_below_the_entire_original_valuation a g v fit n depth)

theorem any_joint_least_solution_agrees_with_the_actual_bottom_everywhere
    (a : ValueComponent) {A : Type} {g : Graph Unit A} {v : Fin 3 → A}
    (least : JointLeast a g v) (n : Fin 3) :
    Across g (v n) (bottomInstantiation (fromKnownCache a)) (.inl n) ∧
    Across (bottomInstantiation (fromKnownCache a)) (.inl n) g (v n) := by
  have run := actual_bottom_is_least_at_all_three_slots_together a
  exact ⟨least.2 _ _ _ run.1 n,run.2 _ _ _ least.1 n⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
