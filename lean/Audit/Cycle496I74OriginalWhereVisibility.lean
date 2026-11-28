import Yulang.GeneralDeclarativeI65I74OriginalWhereVisibility496
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeWitnessOrigins350 (Table support)

theorem release_preserves_all_old_rows_in_actual_where496 :
    GeneralDeclarativeWitnessOrigins350.visible (tripletReportTable496 []) ⊆ GeneralDeclarativeWitnessOrigins350.visible (tripletReportTable496 [77]) := by
  intro row h
  exact List.mem_append_left [lowerViaOutputAlias495] h

theorem the_old_unknown_and_new_readiness_have_the_gained_alias_cause496 :
    (∃ tag, ProjectedConstructorChange496 (old := tripletReportTable496 [])
      (tripletReportAttached496 [77]) 2 tag) ∧
    (∀ row : Equation, row ∈ GeneralDeclarativeWitnessOrigins350.visible (tripletReportTable496 [77]) →
      row ∉ GeneralDeclarativeWitnessOrigins350.visible (tripletReportTable496 []) → row = lowerViaOutputAlias495) ∧
    GeneralDeclarativeLowerKnown321.Alias (restriction (support (tripletReportAttached496 [77]))) 2 9 ∧
    ¬ GeneralDeclarativeLowerKnown321.Alias (restriction (support (tripletReportAttached496 []))) 2 9 := by
  have both := same_fitting_original_problem_is_pending_until_the_actual_alias_is_backed496
  have move :=
    an_original_delayed_report_can_only_delay_or_read_at_the_same_site_after_release496
      (tripletReportAttached496 []) (tripletReportAttached496 [77])
      release_preserves_all_old_rows_in_actual_where496 _
      (original_three_named_masks_have_a_fitting_model495 99) both.1
  refine ⟨?_,?_,?_,?_⟩
  · rcases move with cannot|became
    · rw [both.2.2.1] at cannot
      cases cannot
    · exact became.2
  · intro row h no
    change row ∈ GeneralDeclarativeWitnessOrigins350.visible (tripletReportTable496 []) ++ [lowerViaOutputAlias495] at h
    exact (List.mem_append.mp h).elim (fun before => False.elim (no before))
      List.mem_singleton.mp
  · exact (projected_alias_graph_exact496 (tripletReportAttached496 [77]) 2 9).mp (by decide +kernel)
  · intro h
    have bad := (projected_alias_graph_exact496 (tripletReportAttached496 []) 2 9).mpr h
    have no : projectedAliasGraph496 (tripletAliasFull495 99).old.state.core.current.ordinary
      (tripletReportTable496 []) 2 9 = false := by decide +kernel
    rw [no] at bad
    cases bad

def tripletAuthorAliasTable496 : Table :=
  let t := tripletReportTable496 []
  {t with authored := t.authored ++ [lowerViaOutputAlias495], released := [891,891]}

def tripletAuthorAliasAttached496 :
    GeneralDeclarativeWitnessOrigins350.Attached
      (tripletAliasFull495 99).old.state.core.current.ordinary tripletAuthorAliasTable496 := by
  let old := tripletReportAttached496 []
  refine ⟨?_,old.produced⟩
  intro row gone
  cases List.mem_append.mp gone with
  | inl present => exact old.authored present
  | inr only => cases List.mem_singleton.mp only; decide +kernel

theorem original_input_cannot_depend_on_release_encoding_when_the_same_alias_is_authored496 :
    originalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletReportTable496 [77]) =
    originalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      tripletAuthorAliasTable496 := by
  apply original_where_report_ignores_visibility_encoding496 spanClaim494 spanMenuClaim494
    (tripletReportAttached496 [77]) tripletAuthorAliasAttached496
  intro row
  rfl

#print axioms a_projected_alias_is_old_or_has_a_new_actual_step496
#print axioms gained_constructor_has_an_actual_new_route_reason496
#print axioms a_false_to_true_lower_read_has_a_new_constructor_or_alias496
#print axioms fitting_original_int_field_excludes_every_projected_scalar_mismatch496
#print axioms adding_visible_rows_transports_original_preparation496
#print axioms an_original_ready_report_is_stable_under_extra_visible_rows496
#print axioms an_original_delayed_report_can_only_delay_or_read_at_the_same_site_after_release496
#print axioms original_where_report_ignores_visibility_encoding496
#print axioms release_preserves_all_old_rows_in_actual_where496
#print axioms the_old_unknown_and_new_readiness_have_the_gained_alias_cause496
#print axioms original_input_cannot_depend_on_release_encoding_when_the_same_alias_is_authored496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
