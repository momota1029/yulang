import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DemandBeforeHeads605
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadComplete605

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.DemandGate.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples
open SurfaceA1Goal570 (itemType labelKey)

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def recEmptyChild605 : File :=
  fileOf (emptyChild604.rows.dropLast.map SurfaceA1Goal570.Located.value ++ [.call recLabelCall])

theorem real_recursive_input_with_empty_child_supplies_the_frozen_premises :
    AuthoredFile recEmptyChild605.text.toByteArray recEmptyChild605 ∧
      CallAt recEmptyChild605 12 recLabelCall := by
  have syntaxOk : SyntaxScope recEmptyChild605 :=
    (syntaxScope_fileOf_iff_grammar _).mpr (by decide)
  exact ⟨authored_scope_has_exact_range syntaxOk,rfl⟩

theorem completed_prehead_demand_applies_to_the_actual_empty_child :
    ∃ p ss d, rosterOriginal recEmptyChild605.text.toByteArray 12 = some (p,ss) ∧
      ExactOriginalRoster recEmptyChild605.text.toByteArray recEmptyChild605 12 recLabelCall p ss ∧
      readOriginalDemand recEmptyChild605.text.toByteArray 12 = some d ∧
      ExactBeforeHeads recEmptyChild605.text.toByteArray recEmptyChild605 12 recLabelCall p ss d :=
  unchanged_scoped_original_demand_before_heads_holds _ _ _ _
    real_recursive_input_with_empty_child_supplies_the_frozen_premises.1
    real_recursive_input_with_empty_child_supplies_the_frozen_premises.2

def demandPrecheckControls : IO Unit := do
  let b := recEmptyChild605.text.toByteArray
  let some (.noChildHead old) := runOriginal b 12
    | throw (IO.userError "the older observer did not take the genuine empty-child case")
  let some (some (before,.recordRoot i l entrance port)) := readOriginalDemandRoot b 12
    | throw (IO.userError "the reached written demand disappeared before the first root inspection")
  if old != before || i != 10 || l != labelKey "next" ||
      entrance != 2 || port != itemType 12 || before.callOwner != 12 || before.itemPort != port then
    throw (IO.userError "pre-head observation did not preserve the same original empty-child demand and root")
  if Payload.followOriginal b 12 != some none then
    throw (IO.userError "candidate-head continuation changed on the empty-child case")
  if readOriginalDemandRoot keepsRec.text.toByteArray 11 != some none then
    throw (IO.userError "Keep created a pre-head demand")
  if (readOriginalDemandRoot ⟨#[255]⟩ 12).isSome then
    throw (IO.userError "unreadable input was mistaken for a no-demand result")
  IO.println "PASS recursive empty-child retains a written demand and actual pre-head root; Keep and invalid source remain distinct"

#eval demandPrecheckControls

#print axioms unchanged_scoped_original_demand_before_heads_holds
#print axioms reached_original_demand_supplies_its_actual_prehead_root
#print axioms real_recursive_input_with_empty_child_supplies_the_frozen_premises
#print axioms completed_prehead_demand_applies_to_the_actual_empty_child

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.DemandGate.Examples
