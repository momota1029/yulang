import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ParentSound608

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596
open SurfaceA1Goal570 (key)
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000

def bothWriteControls608 : IO Unit := do
  let some a := readParentAfterWrite checkRose.text.toByteArray 11
    | throw (IO.userError "original closed parent output not written")
  let some b := readParentAfterWrite releaseStone.text.toByteArray 11
    | throw (IO.userError "original captured parent output not written")
  for (row,ctor) in [(a,key 2),(b,key 3)] do
    let c := row.plan.child
    if row.parentAddress != c.rawAddress+1 || c.postCtor != ctor || row.childAfter != ctor ||
        row.parentAfter != ctor || row.parentSlot = c.outputSlot || row.parentSlot = c.input.whereSite.id ||
        row.plan.source.source != c.input.child.demand.parent.implOwner then
      throw (IO.userError "a later original write failed to preserve or distinguish the two rows")
  if (readParentAfterWrite wrongAzure.text.toByteArray 11).isSome then
    throw (IO.userError "a mismatching child allowed a parent output")
  IO.println "PASS two actual consecutive original writes, distinct reservations and shared fitted readbacks"

#eval bothWriteControls608
#print axioms the_second_fresh_literal_preserves_the_first_and_fits_the_complete_graph
#print axioms two_real_literals_are_read_at_their_consecutive_original_addresses
#print axioms the_second_literal_read_is_from_the_same_model_as_the_first
#print axioms the_actual_parent_rhs_uses_its_own_settled_clause_and_original_reservation
#print axioms actual_original_parent_write_has_a_fitted_two_row_readback
#print axioms the_actual_closed_mismatch_can_never_write_a_parent_output
#print axioms successful_original_settlement_recovers_fitted_context
#print axioms successful_original_parent_rhs_certifies_written_source
#print axioms successful_original_parent_post_write_certifies_the_two_rows

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
