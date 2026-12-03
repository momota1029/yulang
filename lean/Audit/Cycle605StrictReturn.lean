import Yulang.GeneralDeclarativeI65I74SurfaceA2S5StrictReturn605
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples
open Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open SurfaceA1Goal570 (itemType returned labelKey)

theorem original_label_case_supplies_the_local_return_for_its_actual_field
    (d : Demand) (i l entry port : Nat) (attempts : List Attempt)
    (observed : runOriginal inspectsRec.text.toByteArray 11 =
      some (.inspected d (.recordRoot i l entry port) attempts))
    (registry : Registry) :
    ∃ step p seats, followOriginal inspectsRec.text.toByteArray 11 = some (some step) ∧
      rosterOriginal inspectsRec.text.toByteArray 11 = some (p,seats) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p seats ∧
      DeclaredStrictReturn registry p.leastModel
        (OriginalFieldEdge inspectsRec.text.toByteArray 11) (ordinaryPort step.sourcePort) := by
  have premises := original_keep_and_label_supply_fixed_goal_premises.2
  obtain ⟨step,following,_⟩ := authored_recursive_first_read_supplies_the_followed_endpoint
    premises.1 premises.2 observed
  obtain ⟨p,seats,roster,exactRoster,returned⟩ :=
    exact_original_field_step_has_one_declared_structural_return
      premises.1 premises.2 following registry
  exact ⟨step,p,seats,following,roster,exactRoster,returned⟩

theorem original_keep_case_cannot_fake_a_local_return
    (skipped : followOriginal keepsRec.text.toByteArray 11 = some none)
    (registry : Registry) (assignment : Assignment550) (port : Nat) :
    ¬ DeclaredStrictReturn registry assignment (OriginalFieldEdge keepsRec.text.toByteArray 11)
      (ordinaryPort port) :=
  no_traversal_has_no_strict_ordinary_return_in_the_local_relation skipped registry assignment port

def twoOriginalRecursiveCalls605 : File :=
  fileOf (rows (.named "rose") (.named "rose") recLabelCall ++
    [.call {recLabelCall with binding := "later"}])

def recursiveWithoutChildImpl605 : File :=
  fileOf ((emptyChild604.rows.dropLast.map SurfaceA1Goal570.Located.value) ++ [.call recLabelCall])

def verifyCallBoundReceipts605 : IO Unit := do
  let b := twoOriginalRecursiveCalls605.text.toByteArray
  let some (some first) := followOriginal b 11
    | throw (IO.userError "first same-file recursion did not produce its published step")
  let some (some second) := followOriginal b 12
    | throw (IO.userError "second same-file recursion did not produce its published step")
  if first == second || first.sourcePort != itemType 11 || second.sourcePort != itemType 12 ||
     first.targetPort != returned 10 || second.targetPort != returned 10 ||
     first.label != labelKey "next" || second.label != first.label then
    throw (IO.userError "physical call ports collapsed or their actual return was lost")
  let originalNoChild := recursiveWithoutChildImpl605.text.toByteArray
  match runOriginal originalNoChild 12, followOriginal originalNoChild 12 with
  | some (.noChildHead _), some none => pure ()
  | _,_ => throw (IO.userError "a recursive operand alone triggered a field read with no child impl")
  IO.println "PASS same-file recursive call steps are distinct; recursive no-child is a nontraversal"

#eval verifyCallBoundReceipts605

#print axioms authored_original_continuation_supplies_its_verified_endpoint_receipt
#print axioms authored_recursive_first_read_supplies_the_followed_endpoint
#print axioms verified_endpoint_source_port_belongs_to_the_original_call
#print axioms a_payload_receipt_cannot_be_replayed_at_a_distinct_original_call
#print axioms exact_original_field_step_has_one_declared_structural_return
#print axioms original_field_edge_is_never_an_identity_cache_edge
#print axioms no_structural_edge_from_an_actual_no_traversal
#print axioms no_traversal_has_no_strict_ordinary_return_in_the_local_relation
#print axioms original_label_case_supplies_the_local_return_for_its_actual_field
#print axioms original_keep_case_cannot_fake_a_local_return

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload.Examples
