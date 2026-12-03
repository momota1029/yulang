import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectComplete605
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectCall604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1 S1.File596 S5

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem completed_first_inspection_at_real_keep_and_recursive_label :
    (∃ p ss t, rosterOriginal keepsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster keepsRec.text.toByteArray keepsRec 11 keepCall p ss ∧
      runOriginal keepsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection keepsRec.text.toByteArray keepsRec 11 keepCall p ss t) ∧
    (∃ p ss t, rosterOriginal inspectsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss ∧
      runOriginal inspectsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss t) :=
  fixed_first_inspection_applies_to_the_actual_shape_contrast
    unchanged_scoped_s5b_original_first_inspection_holds

theorem completed_first_inspection_at_two_distinct_physical_calls :
    (∃ p ss t, rosterOriginal bothLabel604.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster bothLabel604.text.toByteArray bothLabel604 11 seedCall p ss ∧
      runOriginal bothLabel604.text.toByteArray 11 = some t ∧
      ExactFirstInspection bothLabel604.text.toByteArray bothLabel604 11 seedCall p ss t) ∧
    (∃ p ss t, rosterOriginal bothLabel604.text.toByteArray 12 = some (p,ss) ∧
      ExactOriginalRoster bothLabel604.text.toByteArray bothLabel604 12 laterLabel604 p ss ∧
      runOriginal bothLabel604.text.toByteArray 12 = some t ∧
      ExactFirstInspection bothLabel604.text.toByteArray bothLabel604 12 laterLabel604 p ss t) :=
  fixed_first_inspection_applies_at_both_actual_call_owners
    unchanged_scoped_s5b_original_first_inspection_holds

theorem completed_first_inspection_at_written_demand_without_implementation :
    ∃ p ss t, rosterOriginal emptyChild604.text.toByteArray 12 = some (p,ss) ∧
      ExactOriginalRoster emptyChild604.text.toByteArray emptyChild604 12 seedCall p ss ∧
      runOriginal emptyChild604.text.toByteArray 12 = some t ∧
      ExactFirstInspection emptyChild604.text.toByteArray emptyChild604 12 seedCall p ss t :=
  fixed_first_inspection_applies_to_a_written_demand_without_child_impl
    unchanged_scoped_s5b_original_first_inspection_holds

def isNoWhere605 : Option Trace → Bool
  | some (.noWrittenWhere _) => true
  | _ => false
def isNoChild605 : Option Trace → Bool
  | some (.noChildHead _) => true
  | _ => false
def isRecordRead605 : Option Trace → Bool
  | some (.inspected _ (.recordRoot _ _ _ _) as) =>
    !as.isEmpty && as.all (fun a => !a.affirmed)
  | _ => false

def runC605Controls : IO Unit := do
  if !isNoWhere605 (runOriginal keepsRec.text.toByteArray 11) then
    throw (IO.userError "Keep did not take its written no-where case")
  if !isRecordRead605 (runOriginal inspectsRec.text.toByteArray 11) then
    throw (IO.userError "Label did not read the recursive record with false ordinary marks")
  if !isNoChild605 (runOriginal emptyChild604.text.toByteArray 12) then
    throw (IO.userError "Where with no impl did not take the no-child case")
  IO.println "PASS exact existing entry on Keep, recursive Label and no-child"

#eval runC605Controls

#print axioms unchanged_scoped_s5b_original_first_inspection_holds
#print axioms accepted_original_first_trace_has_its_written_meaning
#print axioms completed_first_inspection_at_real_keep_and_recursive_label
#print axioms completed_first_inspection_at_two_distinct_physical_calls
#print axioms completed_first_inspection_at_written_demand_without_implementation

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Examples
