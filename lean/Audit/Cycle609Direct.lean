import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectBoundary609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectExamples609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open SurfaceA1Goal570 (key)
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

theorem actual_no_where_literal_applies_complete_direct_boundary :
    ∃ t p report, checkChildlessTicket actualDirect609.text.toByteArray 4 t = true ∧
      ExactChildlessTicket actualDirect609.text.toByteArray actualDirect609 4 recLabelCall p t ∧
      I116.ExactAuthoredReport actualDirect609 4 recLabelCall ⟨t.root,none⟩ t.after report ∧
      ExactDirectPhysicalWire actualDirect609 4 recLabelCall p t (wireOfChildlessTicket actualDirect609 recLabelCall t) := by
  let root := rootAt609 actualDirect609 2
  let a := actualAfter actualDirect609 recLabelCall
  have picked : I116.sourceHeadPick actualDirect609 recLabelCall = some ⟨root,none⟩ := by decide
  have accepted : I116.SourceAccepts actualDirect609 recLabelCall ⟨root,none⟩ a := by decide
  obtain ⟨t,p,report,checked,_,_,_,source,exact,wire⟩ :=
    (unchanged_i116_original_childless_boundary_holds _ _ _ _ _ _
      (authored_scope_has_exact_range actual_direct_file_has_original_scope)
      (show CallAt actualDirect609 4 recLabelCall from rfl) picked).mp accepted
  exact ⟨t,p,report,checked,source,exact,wire⟩

theorem actual_no_demand_keep_applies_complete_direct_boundary :
    ∃ t p, checkChildlessTicket keepsRec.text.toByteArray 11 t = true ∧
      ExactChildlessTicket keepsRec.text.toByteArray keepsRec 11 keepCall p t := by
  let root := rootAt609 keepsRec 9
  let a := actualAfter keepsRec keepCall
  have picked : I116.sourceHeadPick keepsRec keepCall = some ⟨root,none⟩ := by decide
  have accepted : I116.SourceAccepts keepsRec keepCall ⟨root,none⟩ a := by decide
  obtain ⟨t,p,_,checked,_,_,_,source,_,_⟩ :=
    (unchanged_i116_original_childless_boundary_holds _ _ _ _ _ _
      (authored_scope_has_exact_range recursive_contrasts_stay_in_scope.1)
      (show CallAt keepsRec 11 keepCall from rfl) picked).mp accepted
  exact ⟨t,p,checked,source⟩

def directNoWhereControls609 : IO Unit := do
  let some zero := readChildlessTicket keepsRec.text.toByteArray 11
    | throw (IO.userError "recursive Keep has no zero-write ticket")
  let some one := readChildlessTicket actualDirect609.text.toByteArray 4
    | throw (IO.userError "direct enum has no one-write ticket")
  let .literal _ r addr val := one.post.action
    | throw (IO.userError "authored output was erased")
  if zero.post.action != .noOutput || !zero.after.writes.isEmpty || zero.after.steps.length != 1 ||
     one.after.steps.length != 2 || addr != 2 || val != key 0 || r.id != 24 ||
     one.after.writes.map WrittenOutput.chosenValue != ["azure"] ||
     zero.after.whereDone.isSome || zero.after.grant.isSome || one.after.whereDone.isSome || one.after.grant.isSome ||
     one.rawAddresses != [0,1] || !one.rawSteps.isEmpty ||
     (readChildlessTicket inspectsRec.text.toByteArray 11).isSome ||
     (readChildlessTicket Inspect.Examples.emptyChild604.text.toByteArray 12).isSome ||
     (readChildlessTicket ambiguous.text.toByteArray 12).isSome ||
     (readChildlessTicket releaseStone.text.toByteArray 11).isSome then
    throw (IO.userError "no-child branch altered an exact effect or accepted a genuine child demand")
  let twin := fileOf (actualDirect609.rows.map (·.value) ++ [.call {recLabelCall with binding := "later"}])
  let b := twin.text.toByteArray
  let some first := readChildlessTicket b 4 | throw (IO.userError "first sourced direct call did not read")
  let some second := readChildlessTicket b 5 | throw (IO.userError "second sourced direct call did not read")
  if !checkChildlessTicket b 4 first || !checkChildlessTicket b 5 second ||
      checkChildlessTicket b 5 first || checkChildlessTicket b 4 second then
    throw (IO.userError "same direct output declaration forged a second call's ticket")
  IO.println "PASS exact zero/one actual direct writes, no settlement/release, and same-declaration cross-call rejection"

#eval directNoWhereControls609
#print axioms unchanged_original_direct_output_holds
#print axioms a_successful_direct_result_certifies_its_actual_original_output
#print axioms checking_childless_ticket_recomputes_original_effect
#print axioms a_checked_childless_ticket_has_its_exact_original_effect
#print axioms a_childless_ticket_is_specific_to_its_original_call
#print axioms i116_accepted_no_child_has_its_fitted_direct_ticket
#print axioms checked_childless_ticket_has_exact_i116_wire_and_fitted_writes
#print axioms checked_childless_original_call_supplies_its_report_and_fitted_wire
#print axioms unchanged_i116_original_childless_boundary_holds
#print axioms actual_no_where_literal_applies_complete_direct_boundary
#print axioms actual_no_demand_keep_applies_complete_direct_boundary

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless.Examples
