import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PacketPositive609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PhysicalGap609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectExamples609

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S4 S5
open Childless Childless.Examples PostOutput
open SurfaceA1Goal570 (Located key)
open InputCoordinates475 (rawAt)
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

theorem actual_direct_packet_distinguishes_original_24_from_fresh_unwritten_30 :
    ∃ (packet : Packet) (t : ChildlessTicket) (r : S2.Reservation)
      (w : I116.FileWire) (report : Report) (out : WrittenOutput),
      lowerOriginalPacket actualDirect609.text.toByteArray 4 = some packet ∧
      checkChildlessTicket actualDirect609.text.toByteArray 4 t = true ∧
      r.id = 24 ∧
      (wireOfChildlessTicket actualDirect609 recLabelCall t).core.writePlaces = [(24,out)] ∧
      w.core.writePlaces = [(30,out)] ∧
      I116.ExactFileEvidence actualDirect609 4 recLabelCall packet report w ∧
      w.core.writePlaces ≠ (wireOfChildlessTicket actualDirect609 recLabelCall t).core.writePlaces ∧
      ¬ OriginalPhysicalWire actualDirect609.text.toByteArray actualDirect609 4 recLabelCall w := by
  let root := rootAt609 actualDirect609 2
  let after := actualAfter actualDirect609 recLabelCall
  have auth := authored_scope_has_exact_range actual_direct_file_has_original_scope
  have call : CallAt actualDirect609 4 recLabelCall := rfl
  have picked : I116.sourceHeadPick actualDirect609 recLabelCall = some ⟨root,none⟩ := by decide
  have accepted : I116.SourceAccepts actualDirect609 recLabelCall ⟨root,none⟩ after := by decide
  obtain ⟨t,p,checked,rootEq,_,roster,ctx⟩ :=
    i116_accepted_no_child_has_its_fitted_direct_ticket auth call picked accepted
  obtain ⟨p',report,roster',_,rpt,_⟩ :=
    checked_childless_original_call_supplies_its_report_and_fitted_wire auth call checked
  have pEq := (Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))).1
  subst p'
  obtain ⟨packet,source,rawEq⟩ := positive_i116_and_actual_singleton_roster_share_the_original_packet
    call picked roster ctx.result.exactRoot.pre.exactRoster
  have sameOwner : t.post.root.seat.implOwner = 2 := by
    rw [←ctx.effect.1,rootEq]
    rfl
  obtain ⟨d,loc,_,effect⟩ := ctx.result.exactEffect
  rw [sameOwner] at loc
  have actual : atStmt actualDirect609 2 = some (.impl d) := by simp [atStmt,loc]
  have known : atStmt actualDirect609 2 = some (.impl directImpl609) := rfl
  have same := Stmt.impl.inj (Option.some.inj (actual.symm.trans known))
  subst d
  cases h : t.post.action with
  | noOutput =>
    rw [h,ExactDirectAction] at effect
    have bad : (some ⟨"out",.named "azure"⟩ : Option Output) = none := effect.1
    contradiction
  | literal eq r addr val =>
    obtain ⟨w,out,writes,whereSlots,_,evidence,different⟩ :=
      fixed_i116_evidence_does_not_force_a_direct_write_to_its_source_slot call ctx h source rawEq rpt
    rw [h,ExactDirectAction] at effect
    obtain ⟨_,_,_,_,_,_,_,_,_,_,reserve,_,_,_,_,_,_,_,_,_⟩ := effect
    have atRes := List.mem_of_find?_eq_some reserve
    have prefixExact := ctx.result.exactRoot.pre.exactRoster.prepared.scheme.prefixExact
    rw [prefixExact.2.2.2.2.2.2.2.2.1] at atRes
    have id := (S2.reference_reservation_has_real_origin_and_exact_number atRes).2.2.2.2.1
    have keys := List.find?_some reserve
    have ofKeys : r.source = t.post.root.seat.implOwner ∧ r.kind = .implResult :=
      of_decide_eq_true keys
    have exactNumber : r.id = 24 := by rw [id,ofKeys.1,ofKeys.2,sameOwner]; rfl
    refine ⟨_,t,r,w,report,out,packet,checked,exactNumber,?_,whereSlots,evidence,different,
      a_different_childless_wire_cannot_be_original_physical_evidence auth call checked different⟩
    simp [wireOfChildlessTicket,h,writes,exactNumber]

theorem original_captured_two_write_release_also_reaches_a_real_prepared_packet :
    ∃ packet report wire, lowerOriginalPacket releaseStone.text.toByteArray 11 = some packet ∧
      I116.ExactFileEvidence releaseStone 11 stoneCall packet report wire := by
  let root := rootAt609 releaseStone 7
  let leaf := rootAt609 releaseStone 6
  have accepted : I116.SourceAccepts releaseStone stoneCall ⟨root,some leaf⟩
      (actualAfter releaseStone stoneCall) := by decide
  obtain ⟨p,r,w,run,proof,_,_,_,_⟩ :=
    every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence
      (authored_scope_has_exact_range release_actual_canonical_grammar) release_call_at_11 accepted
  exact ⟨p,r,w,run,proof⟩

def checkPacketControls609 : IO Unit := do
  let some p := lowerOriginalPacket actualDirect609.text.toByteArray 4
    | throw (IO.userError "original direct packet did not lower")
  let some keep := lowerOriginalPacket keepsRec.text.toByteArray 11
    | throw (IO.userError "original no-demand packet did not lower")
  let some capture := lowerOriginalPacket releaseStone.text.toByteArray 11
    | throw (IO.userError "original child-positive packet did not lower")
  let some late := lowerOriginalPacket wrongAzure.text.toByteArray 11
    | throw (IO.userError "prepared packet improperly demanded positive output")
  if p.problem.root.occurrence != [4] || p.problem.root.demand.role != key 1 ||
     (rawAt p.problem).equations.length != 2 ||
     keep.problem.root.demand.role != key 8 ||
     capture.problem.root.demand.role != key 4 ||
     (rawAt capture.problem).equations.length != 3 ||
     (rawAt late.problem).equations.length != 3 ||
     !(lowerOriginalPacket ambiguous.text.toByteArray 12).isSome ||
     (readReleaseTicket ambiguous.text.toByteArray 12).isSome ||
     (lowerOriginalPacket I116.Examples.rightHead.text.toByteArray 13).isSome then
    throw (IO.userError "original raw prefix/role moved, or root ambiguity was conflated with a later child ambiguity")
  IO.println "PASS exact original Packet for Keep, direct, capture and late mismatch; no arbitrary ambiguous root"
#eval checkPacketControls609

#print axioms actual_prepared_context_assembles_its_own_source_packet
#print axioms successful_original_packet_has_the_exact_live_prewrite_context
#print axioms a_positive_original_pick_supplies_the_packet_role_without_output_data
#print axioms positive_i116_and_actual_singleton_roster_share_the_original_packet
#print axioms fixed_i116_evidence_does_not_force_a_direct_write_to_its_source_slot
#print axioms the_original_ground_and_childless_checks_cannot_both_accept_one_call
#print axioms a_different_childless_wire_cannot_be_original_physical_evidence
#print axioms every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence
#print axioms actual_direct_packet_distinguishes_original_24_from_fresh_unwritten_30
#print axioms original_captured_two_write_release_also_reaches_a_real_prepared_packet

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609.Examples
