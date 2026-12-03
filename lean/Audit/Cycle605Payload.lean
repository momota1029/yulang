import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadReturn605
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open SurfaceA1Goal570 (itemType returned labelKey)
open Inspect.Examples

theorem fixed_continuation_applies_to_the_real_recursive_label
    (fixed : ScopedS5cOriginalPayloadContinuation605) :
    ∃ p ss t continuation,
      rosterOriginal inspectsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss ∧
      runOriginal inspectsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss t ∧
      followOriginal inspectsRec.text.toByteArray 11 = some continuation ∧
      ExactContinuation inspectsRec 11 recLabelCall t continuation :=
  fixed _ _ _ _ original_keep_and_label_supply_fixed_goal_premises.2.1
    original_keep_and_label_supply_fixed_goal_premises.2.2

theorem completed_continuation_applies_to_the_real_recursive_label :
    ∃ p ss t continuation,
      rosterOriginal inspectsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss ∧
      runOriginal inspectsRec.text.toByteArray 11 = some t ∧
      ExactFirstInspection inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss t ∧
      followOriginal inspectsRec.text.toByteArray 11 = some continuation ∧
      ExactContinuation inspectsRec 11 recLabelCall t continuation :=
  fixed_continuation_applies_to_the_real_recursive_label
    unchanged_scoped_s5c_original_payload_continuation_holds

def runPayloadControls : IO Unit := do
  if followOriginal keepsRec.text.toByteArray 11 != some none then
    throw (IO.userError "Keep traversed the captured record")
  if followOriginal bothLabel604.text.toByteArray 11 != some none then
    throw (IO.userError "named observation acquired a structural record payload")
  if followOriginal emptyChild604.text.toByteArray 12 != some none then
    throw (IO.userError "an empty child roster traversed a field")
  if (followOriginal ⟨#[255]⟩ 11).isSome then
    throw (IO.userError "invalid source became a nontraversal result")
  let target : Payload.Step := ⟨10,labelKey "next",2,itemType 12,0,returned 10⟩
  if followOriginal bothLabel604.text.toByteArray 12 != some (some target) then
    throw (IO.userError "wrong physical field payload from the authored recursive call")
  let l := labelKey "next"
  let layout := FieldLayout.aliased 10 12
  let v := (S4.bottomParams (returned 10)).1
  let clues : List OuterRead := [
    .recordRoot 9 l 2 (itemType 12),
    .recordRoot 10 (l+1) 2 (itemType 12),
    .recordRoot 10 l 0 (itemType 12),
    .recordRoot 10 l 2 (itemType 11),
    .recordRoot 10 l 2 (returned 10)]
  for wrong in clues do
    if (readAt layout l v wrong [.left,.left]).isSome then
      throw (IO.userError s!"inconsistent physical observation was read: {repr wrong}")
  let actual := OuterRead.recordRoot 10 l 2 (itemType 12)
  if readAt layout l v actual [.left,.right,.left] != some target then
    throw (IO.userError "a duplicate padded occurrence did not decode to the identical physical step")
  if (readAt layout l v actual [.right]).isSome then
    throw (IO.userError "a nonrecord administrative coordinate decoded as a field")
  IO.println "PASS real original recursive payload, Keep/named/no-child/invalid source, five mismatched coordinates, one nonrecord path, padding deduplicated"

#eval runPayloadControls

#print axioms both_padded_copies_decode_the_same_physical_payload
#print axioms exact_recursive_outer_determines_its_written_payload_coordinates
#print axioms unchanged_scoped_s5c_original_payload_continuation_holds
#print axioms actual_recursive_inspection_ports_are_distinct_but_carry_equal_solved_types
#print axioms fixed_continuation_applies_to_the_real_recursive_label
#print axioms completed_continuation_applies_to_the_real_recursive_label

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload.Examples
