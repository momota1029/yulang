import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOperand579
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereRecursive579

set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive Third575

theorem seed_enum_is_physically_available_in_actual_tape :
    (Lower576.lower (Emit574.emittedTape seedFile 10)).bind readEnumOperand =
      some ⟨0,43,1,key 0⟩ := by
  change (Lower576.lower Seed577.tape).bind readEnumOperand = _
  rw [Seed577.seed_uses_actual_S1_and_S2.2.2.1]
  have source := (Seed577.seed_uses_actual_S1_and_S2.2.2.2).exactOccurrence.itemOrigin
  exact written_enum_operand_is_read_from_original_lowering seed_scope source

theorem third_does_not_relabel_its_recursive_origin_as_enum :
    ∃ p s, Lower576.lower (Emit574.emittedTape thirdFile 10) = some p ∧
      Lower578.lower (Emit574.emittedTape thirdFile 10) = some s ∧
      atStages p s = some [seedReceipt] ∧ readEnumOperand p = none := by
  have sc := third_has_actual_syntax_and_call.1
  have hc := third_has_actual_syntax_and_call.2
  have t := Emit574.executable_tape_has_every_original_field sc hc
  have selected : Items576.itemOrigin thirdFile 10 thirdCall = some (.earlierReturn 9 "loop" "n" 0) := by
    decide +kernel
  obtain ⟨p,s,lp,_,ls,_⟩ := Lower578.exact_lower_of_source sc hc t
  have typed : Lower576.lower (Emit574.emittedTape thirdFile 10) = some thirdTypedPrefix := by
    rw [Coherence576.lower_exact_tape_read_formula t,selected]
    rfl
  have same := Option.some.inj (lp.symm.trans typed)
  subst p
  have rings := three_original_sources_erase_no_pending_where.2.2
  refine ⟨thirdTypedPrefix,s,lp,ls,?_,rfl⟩
  simpa [read,lp,ls] using rings

theorem enum_receipt_rejects_a_swapped_original_record :
    let p := {Seed577.typedPrefix with equations :=
      [RootRow 10,RecRhsRow 9 Positive575.writtenLoop,NamedItemRow 10 0]}
    readEnumOperand p = none := rfl

theorem seed_uses_the_same_physical_slot_on_both_sides :
    ∃ t p s r, Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      atStages p s = some [seedReceipt] ∧ readEnumOperand p = some r ∧
      seedReceipt.pointSlot = r.slot ∧ r.slot = 43 ∧
      seedReceipt.receiverOrdinal = 0 ∧ r.rawOrdinal = 1 := by
  let t := Emit574.emittedTape seedFile 10
  have ht := Emit574.executable_tape_has_every_original_field seed_scope seed_call
  obtain ⟨p,s,lp,_,ls,_⟩ := Lower578.exact_lower_of_source seed_scope seed_call ht
  have whereAt : atStages p s = some [seedReceipt] := by
    simpa [read,lp,ls] using seed_read_has_the_actual_nominal_receipt
  have valueAt : readEnumOperand p = some ⟨0,43,1,key 0⟩ := by
    simpa [lp] using seed_enum_is_physically_available_in_actual_tape
  refine ⟨t,p,s,_,rfl,ht,lp,ls,whereAt,valueAt,?_⟩
  exact lowered_where_and_enum_read_share_the_original_slot ht lp whereAt List.mem_cons_self valueAt

theorem seed_provisional_request_agrees_with_original_child_frame :
    provisionalChildRequest seedReceipt = SeedInput578.actualChild ∧
      SourceSupport502.OriginalRequest502 SeedChild578.seedProblem.old.state
        SeedChild578.seedProblem.old.root (provisionalChildRequest seedReceipt) := by
  exact ⟨rfl,SeedInput578.child_is_original_request⟩

theorem equal_child_requests_do_not_identify_rival_parent_sources :
    provisionalChildRequest firstRival = provisionalChildRequest secondRival ∧
      firstRival.parent.registryOrdinal ≠ secondRival.parent.registryOrdinal ∧
      firstRival.parent.clauseSpan ≠ secondRival.parent.clauseSpan := by
  exact ⟨rfl,by decide,by decide⟩

#print axioms readEnumOperand
#print axioms written_enum_has_first_original_item_row
#print axioms written_enum_operand_is_read_from_original_lowering
#print axioms recursive_origin_is_not_enum_authority
#print axioms enum_receipt_replays
#print axioms lowered_enum_receipt_traces_original
#print axioms enum_receipt_exposes_ordinary_expression
#print axioms physical_argument_supplies_the_existing_nominal_origin_probe
#print axioms lowered_where_and_enum_read_share_the_original_slot
#print axioms seed_enum_is_physically_available_in_actual_tape
#print axioms third_does_not_relabel_its_recursive_origin_as_enum
#print axioms enum_receipt_rejects_a_swapped_original_record
#print axioms seed_uses_the_same_physical_slot_on_both_sides
#print axioms seed_provisional_request_agrees_with_original_child_frame
#print axioms equal_child_requests_do_not_identify_rival_parent_sources

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
