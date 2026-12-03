import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseBoundary608

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.ReleaseExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596
open SurfaceA1Goal570 (key)
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000

def parentEntry608 (f : File) : Entry :=
  (I116.authoredEntryAt f 7).getD ⟨0,0,⟨0,0⟩,seedImpl⟩

def leafEntry608 (f : File) (i : Nat) : Entry :=
  (I116.authoredEntryAt f i).getD ⟨0,0,⟨0,0⟩,seedImpl⟩

theorem actual_captured_source_applies_the_complete_ground_release_boundary :
    ∃ t p r, checkReleaseTicket releaseStone.text.toByteArray 11 t = true ∧
      t.after = actualAfter releaseStone stoneCall ∧
      ExactReleaseTicket releaseStone.text.toByteArray releaseStone 11 stoneCall p t ∧
      I116.ExactAuthoredReport releaseStone 11 stoneCall t.pick t.after r ∧
      TicketPhysicalWire releaseStone 11 stoneCall p t (wireFromTicket releaseStone stoneCall t) := by
  let root := parentEntry608 releaseStone
  let leaf := leafEntry608 releaseStone 6
  have pick : I116.sourceHeadPick releaseStone stoneCall = some ⟨root,some leaf⟩ := by decide
  have accepted : I116.SourceAccepts releaseStone stoneCall ⟨root,some leaf⟩
      (actualAfter releaseStone stoneCall) := by decide
  obtain ⟨t,p,_,r,check,_,a,_,fit,origin,wire⟩ :=
    (unchanged_i116_original_ground_release_boundary_holds _ _ _ _ _ _ _
      (authored_scope_has_exact_range release_actual_canonical_grammar) release_call_at_11 pick).mp accepted
  exact ⟨t,p,r,check,a,fit,origin,wire⟩

def twinGroundCalls608 : File :=
  fileOf (rows (.named "rose") (.named "rose") seedCall ++
    [.call {seedCall with binding := "later"}])

def releaseControls608 : IO Unit := do
  let b := twinGroundCalls608.text.toByteArray
  let some first := readReleaseTicket b 11 | throw (IO.userError "missing first release")
  let some later := readReleaseTicket b 12 | throw (IO.userError "missing second release")
  if !checkReleaseTicket b 11 first || !checkReleaseTicket b 12 later ||
      checkReleaseTicket b 12 first || checkReleaseTicket b 11 later ||
      first.post.parentSlot != later.post.parentSlot then
    throw (IO.userError "identical physical writer allowed call replay")
  let controls : List ReleaseTicket :=
    [{first with rawAddresses := first.rawAddresses.reverse},
     {first with rawSteps := first.after.steps.take 1},
     {first with after := {first.after with steps := first.after.steps.reverse}},
     {first with after := {first.after with whereDone := none}},
     {first with after := {first.after with grant := none}},
     {first with after := {first.after with writes := first.after.writes.reverse}},
     {first with post := {first.post with parentSlot := first.post.plan.child.input.whereSite.id}},
     {first with post := {first.post with parentAfter := first.post.parentAfter+1}},
     {first with post := {first.post with parentAddress := first.post.parentAddress+1}}]
  for altered in controls do
    if checkReleaseTicket b 11 altered then
      throw (IO.userError "rewritten release wire claimed original effects")
  let some captured := readReleaseTicket releaseStone.text.toByteArray 11
    | throw (IO.userError "original capture did not reach a verified release")
  if captured.after.steps.length != 6 || captured.post.parentAfter != key 3 ||
     captured.after.writes.map WrittenOutput.chosenValue != ["azure","azure"] ||
     !captured.after.grant.isSome || captured.rawAddresses != [0,1,2] ||
     !captured.rawSteps.isEmpty ||
     (readReleaseTicket wrongAzure.text.toByteArray 11).isSome ||
     (readReleaseTicket keepsRec.text.toByteArray 11).isSome ||
     (readReleaseTicket inspectsRec.text.toByteArray 11).isSome ||
     (readReleaseTicket ambiguous.text.toByteArray 12).isSome then
    throw (IO.userError "positive or unchanged excluded controls moved")
  IO.println "PASS original capture and exact six events, nine altered tickets, and two source-call replay directions"

#eval releaseControls608

#print axioms release_ticket_recomputes_from_the_original_file
#print axioms a_checked_release_has_exact_original_trace_and_fitted_post_writes
#print axioms the_actual_closed_mismatch_has_no_release_ticket
#print axioms a_release_ticket_cannot_replay_at_a_second_original_call
#print axioms independent_original_agreement_reaches_its_own_where_and_parent_post_write
#print axioms all_i116_accepted_single_child_picks_reach_both_fitted_writes
#print axioms i116_ground_selection_reads_exact_parent_and_child_spans
#print axioms a_checked_release_supplies_the_exact_wire_and_original_encoded_rows
#print axioms a_checked_release_has_a_report_from_the_original_call_anchor
#print axioms all_i116_accepted_two_write_calls_reach_the_exact_release_ticket
#print axioms unchanged_i116_original_ground_release_boundary_holds
#print axioms actual_captured_source_applies_the_complete_ground_release_boundary
#print axioms an_independent_source_without_a_positive_trace_has_no_release_ticket

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput.ReleaseExamples
