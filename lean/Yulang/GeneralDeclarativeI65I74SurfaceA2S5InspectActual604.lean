import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGoal604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5TwoCalls603

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1 S1.File596 S5
open Inspect
def bothLabel604 := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples.dualLabel603
def laterLabel604 := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples.secondLabel603
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def emptyRole604 : Role := {labelRole with name := "EmptyChild"}
def emptyWhere604 : Impl :=
  let root := parent (.outVar "r") (.outVar "r")
  {root with whereClause := root.whereClause.map (fun w => {w with role := emptyRole604.name})}
def emptyChild604 : File :=
  let original := rows (.outVar "r") (.outVar "r") seedCall
  fileOf (original.take 7 ++ [.impl emptyWhere604] ++ (original.drop 8).take 3 ++
    [.role emptyRole604,.call seedCall])

theorem empty_child_file_has_real_written_call_and_scope :
    SyntaxScope emptyChild604 ∧ CallAt emptyChild604 12 seedCall := by
  exact ⟨(syntaxScope_fileOf_iff_grammar _).mpr (by decide),rfl⟩

theorem original_keep_and_label_supply_fixed_goal_premises :
    (AuthoredFile keepsRec.text.toByteArray keepsRec ∧ CallAt keepsRec 11 keepCall) ∧
    (AuthoredFile inspectsRec.text.toByteArray inspectsRec ∧ CallAt inspectsRec 11 recLabelCall) :=
  ⟨⟨authored_scope_has_exact_range recursive_contrasts_stay_in_scope.1,rfl⟩,
   ⟨authored_scope_has_exact_range recursive_contrasts_stay_in_scope.2,rfl⟩⟩

theorem fixed_first_inspection_applies_to_the_actual_shape_contrast
    (fixed : ScopedS5bOriginalFirstInspection604) :
    (∃ p ss t, rosterOriginal keepsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster keepsRec.text.toByteArray keepsRec 11 keepCall p ss ∧
      runOriginal keepsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection keepsRec.text.toByteArray keepsRec 11 keepCall p ss t) ∧
    (∃ p ss t, rosterOriginal inspectsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss ∧
      runOriginal inspectsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss t) :=
  ⟨fixed _ _ _ _ original_keep_and_label_supply_fixed_goal_premises.1.1
      original_keep_and_label_supply_fixed_goal_premises.1.2,
   fixed _ _ _ _ original_keep_and_label_supply_fixed_goal_premises.2.1
      original_keep_and_label_supply_fixed_goal_premises.2.2⟩

theorem fixed_first_inspection_applies_at_both_actual_call_owners
    (fixed : ScopedS5bOriginalFirstInspection604) :
    (∃ p ss t, rosterOriginal bothLabel604.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster bothLabel604.text.toByteArray bothLabel604 11 seedCall p ss ∧
      runOriginal bothLabel604.text.toByteArray 11 = some t ∧
      ExactFirstInspection bothLabel604.text.toByteArray bothLabel604 11 seedCall p ss t) ∧
    (∃ p ss t, rosterOriginal bothLabel604.text.toByteArray 12 = some (p,ss) ∧
      ExactOriginalRoster bothLabel604.text.toByteArray bothLabel604 12 laterLabel604 p ss ∧
      runOriginal bothLabel604.text.toByteArray 12 = some t ∧
      ExactFirstInspection bothLabel604.text.toByteArray bothLabel604 12 laterLabel604 p ss t) := by
  have all := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples.dual_label_has_two_written_calls_in_scope
  have auth := authored_scope_has_exact_range all.1
  exact ⟨fixed _ _ _ _ auth all.2.1,fixed _ _ _ _ auth all.2.2⟩

theorem fixed_first_inspection_applies_to_a_written_demand_without_child_impl
    (fixed : ScopedS5bOriginalFirstInspection604) :
    ∃ p ss t, rosterOriginal emptyChild604.text.toByteArray 12 = some (p,ss) ∧
      ExactOriginalRoster emptyChild604.text.toByteArray emptyChild604 12 seedCall p ss ∧
      runOriginal emptyChild604.text.toByteArray 12 = some t ∧
      ExactFirstInspection emptyChild604.text.toByteArray emptyChild604 12 seedCall p ss t :=
  fixed _ _ _ _ (authored_scope_has_exact_range empty_child_file_has_real_written_call_and_scope.1)
    empty_child_file_has_real_written_call_and_scope.2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Examples
