import Yulang.GeneralDeclarativeI65I74SurfaceOneAnchor590
import Yulang.GeneralDeclarativeI65I74SurfaceJointGreatest590

/-! Two genuine regular models between the actual least solution and the
legal lossy ceiling are incomparable. The raw component does not ask
for a preferred model, a new language rule, or solely singleton records. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes

def mixedReturn (label : Nat) (scalar : Inference.Base) : Graph Unit Unit :=
  fun _ => .union (.base scalar) (.record label () .emptyRecord)

def mixedGraph (a : ValueComponent) (scalar : Inference.Base) : Graph Unit (Unit ⊕ Unit) :=
  anchoredGraph a.nextLabel (mixedReturn a.nextLabel scalar) ()

theorem mixed_scalar_record_is_a_real_raw_model (a : ValueComponent) (scalar : Inference.Base) :
    RegularNestedModels.Models rowLe a.graph originalEdges
      (mixedGraph a scalar) (anchoredPlacement ()) := by
  apply (one_anchor_yields_a_raw_model_iff_it_absorbs_the_written_record a _ _).mpr
  intro d
  exact .unionRight _ _

theorem different_scalar_recursive_branches_cannot_be_compared
    (a : ValueComponent) {x y : Inference.Base} (ne : x ≠ y) :
    ¬ Across (mixedGraph a x) (anchoredPlacement () itemNode)
      (mixedGraph a y) (anchoredPlacement () itemNode) := by
  intro h
  have step := h 0
  have seen := StructuralBase.scalar_preserved step x (.inl rfl)
  rcases seen with eq|false
  · exact ne eq.symm
  · exact false

theorem mixed_integer_and_string_models_are_incomparable_with_a_common_lower_and_upper
    (a : ValueComponent) :
    (∀ b ∈ ([.int,.str] : List Inference.Base),
      RegularNestedModels.Models rowLe a.graph originalEdges
        (mixedGraph a b) (anchoredPlacement ()) ∧
      ∀ n, Across (bottomInstantiation (fromKnownCache a)) (.inl n)
        (mixedGraph a b) (anchoredPlacement () n) ∧
      Across (mixedGraph a b) (anchoredPlacement () n)
        (anyReturnGraph a.nextLabel) (anyReturnVal n)) ∧
    (¬ Across (mixedGraph a .int) (anchoredPlacement () itemNode)
      (mixedGraph a .str) (anchoredPlacement () itemNode)) ∧
    (¬ Across (mixedGraph a .str) (anchoredPlacement () itemNode)
      (mixedGraph a .int) (anchoredPlacement () itemNode)) := by
  refine ⟨?_,different_scalar_recursive_branches_cannot_be_compared a (by decide),
    different_scalar_recursive_branches_cannot_be_compared a (by decide)⟩
  intro b _
  have model := mixed_scalar_record_is_a_real_raw_model a b
  exact ⟨model,fun n => ⟨(actual_bottom_is_least_at_all_three_slots_together a).2 _ _ _ model n,
    legal_lossy_valuation_is_greatest_at_all_three_slots a _ _ model n⟩⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
