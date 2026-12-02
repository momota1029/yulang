import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereActualFrames580

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive

/-- Use the theorem of the unchanged frozen type, without supplying
a notional table, a chosen role or any model. -/
theorem actually_apply_the_closed_goal_to_the_written_positive_seed :
    ∃ t xs, Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      read t = some xs ∧ seedReceipt ∈ xs ∧ Original seedFile 10 seedCall seedReceipt := by
  obtain ⟨t,xs,em,ht,yes,exact_⟩ :=
    Complete580.every_actual_source_has_exact_position_readback seedFile 10 seedCall seed_scope seed_call
  exact ⟨t,xs,em,ht,yes,(exact_ _).mpr seed_receipt_is_written,seed_receipt_is_written⟩

theorem the_previously_checked_entire_application_accepts_the_closed_goal :
    ∃ (lower : Tape → Option (List Receipt)) (t : Tape) (xs : List Receipt),
      (∀ f q c, SyntaxScope f → CallAt f q c →
        ∃ t' ys, Emit574.emit f q = some t' ∧ ExactTape f q c t' ∧ lower t' = some ys ∧
          ∀ x, x ∈ ys ↔ Original f q c x) ∧
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      lower t = some xs ∧ seedReceipt ∈ xs :=
  seed_applies_the_entire_fixed_goal Complete580.frozen_nominal_where_goal_holds

#print axioms Complete580.declaration_matches_iff_written_method
#print axioms Complete580.first_receiver_of_actual_prefix
#print axioms Complete580.receipt_sound
#print axioms Complete580.every_original_receipt_is_read
#print axioms Complete580.every_actual_source_has_exact_position_readback
#print axioms Complete580.frozen_nominal_where_goal_holds
#print axioms actually_apply_the_closed_goal_to_the_written_positive_seed
#print axioms the_previously_checked_entire_application_accepts_the_closed_goal
#print axioms Frame580.exact_registry_shape_of_receipt
#print axioms Frame580.exactly_one_provisional_child_of_frame
#print axioms Frame580.original_receipt_has_an_actual_frame
#print axioms ActualFrames580.same_tape_has_all_original_pending_frames
#print axioms ActualFrames580.two_actual_rival_parents_have_distinct_frames_for_the_same_child

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
