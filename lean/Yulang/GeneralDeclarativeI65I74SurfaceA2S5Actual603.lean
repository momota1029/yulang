import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Compose603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OriginalActual602

/-! The already-authored controls consume the now-proved fixed
proposition. These witnesses are about candidate eligibility, not
a downstream chosen dictionary or where result. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
open SurfaceA2Goal594.Actual
open S4 S5 S1.File596
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem actual_spare_positive_source_has_complete_verified_roster :
    ∃ p seats, rosterOriginal spareAbsent602.text.toByteArray 12 = some (p,seats) ∧
      ExactOriginalRoster spareAbsent602.text.toByteArray spareAbsent602 12 seedCall p seats ∧
      mainSeat ∈ seats :=
  fixed_roster_goal_applies_to_authored_spare unchanged_scoped_s5_original_list_roster_holds

theorem actual_spare_matching_role_is_present_in_a_complete_verified_roster :
    ∃ p seats, rosterOriginal spareList602.text.toByteArray 13 = some (p,seats) ∧
      ExactOriginalRoster spareList602.text.toByteArray spareList602 13 seedCall p seats ∧
      spareSeat ∈ seats :=
  fixed_roster_goal_applies_to_actual_competing_methods unchanged_scoped_s5_original_list_roster_holds

theorem entire_actual_same_role_roster_has_both_written_seats_and_order :
    (∀ s, s ∈ [mainSeat,otherLabelSeat] ↔ WrittenListSeat sameRole seedCall s) ∧
    [mainSeat,otherLabelSeat].Pairwise (fun a b => a.ordinal < b.ordinal) :=
  (original_file_roster_checker_iff_authored_membership_and_order
    (authored_scope_has_exact_range same_role_and_no_list_are_authored.1)
    (show CallAt sameRole 12 seedCall from rfl)
    [mainSeat,otherLabelSeat]).mp original_same_role_rivals_cannot_be_shortened_to_one_seat.1

theorem actual_known_list_with_no_matching_impl_has_no_written_candidate :
    ∀ s, ¬ WrittenListSeat missingList seedCall s := by
  have h := (original_file_roster_checker_iff_authored_membership_and_order
    (authored_scope_has_exact_range same_role_and_no_list_are_authored.2)
    (show CallAt missingList 10 seedCall from rfl) []).mp
    original_empty_roster_differs_from_an_invalid_call_position.1
  intro s witness
  have bad := (h.1 s).mpr witness
  simp at bad

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
