import Yulang.GeneralDeclarativeI65I74SurfaceRunnerDomain588
import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWireActual588
import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWireActual586

/-! Use the identical combined runner on the actual two positive
sources, the separate K2-side control, and a genuinely ambiguous method. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Runner588

open SurfaceA1Goal570.Positive Positive575 Third575 MethodRivals573
open NominalWhere579.Snapshot581.EnumRoster586

theorem actual_independent_dictionary_gets_a_checked_original_file
    {f : File} {q : Nat} {c : Call} {d : CommonRoleOutermostResolver.Dictionary}
    (sc : SyntaxScope f) (ca : CallAt f q c) (ig : SelectsDictionary f c d) :
    ∃ p r w, surfaceRunner588.lower f q = some p ∧ r.dictionary = d ∧
      checkOriginalFile588 f q (.source r) (.source w) = true := by
  obtain ⟨p,r,w,low,ids,gate⟩ := authored_file_gate_has_every_independent_positive_dictionary sc ca ig
  obtain ⟨_,same⟩ := common_lowered_packet_has_original_root_and_context sc ca low
  have runnerEq : surfaceRunner588.lower f q = some p := low
  refine ⟨p,r,w,runnerEq,ids,?_⟩
  unfold checkOriginalFile588
  rw [runnerEq]
  simpa [check,surfaceRunner588,same.1,same.2.1] using gate

theorem actual_seed_complete_in_combined_surface_runner :
    ∃ p r w, surfaceRunner588.lower seedFile 10 = some p ∧ r.dictionary = seedDictionary ∧
      checkOriginalFile588 seedFile 10 (.source r) (.source w) = true :=
  actual_independent_dictionary_gets_a_checked_original_file seed_scope seed_call seed_same_dictionary

theorem actual_recursive_keep_complete_in_combined_surface_runner :
    ∃ p r w, surfaceRunner588.lower captureFile 10 = some p ∧ r.dictionary = captureDictionary ∧
      checkOriginalFile588 captureFile 10 (.source r) (.source w) = true :=
  actual_independent_dictionary_gets_a_checked_original_file capture_scope capture_call capture_same_dictionary

theorem recursive_showPack_lowers_but_has_no_checked_positive_report :
    (∃ p, surfaceRunner588.lower thirdFile 10 = some p) ∧
      ∀ r w, checkOriginalFile588 thirdFile 10 (.source r) (.source w) = false := by
  obtain ⟨sc,ca⟩ := third_has_actual_syntax_and_call
  refine ⟨(common_lowering_has_packet_iff_unique_written_method sc ca).mpr ⟨5,"ShowPack",rfl⟩,?_⟩
  exact no_independent_selection_rules_out_accepted_file_arm sc ca
    the_same_S2_prefix_needs_no_positive_source_selection

theorem duplicate_child_lowers_but_does_not_gain_an_accepted_report :
    (∃ p, surfaceRunner588.lower Boundary577.duplicateFile 11 = some p) ∧
      ∀ r w, checkOriginalFile588 Boundary577.duplicateFile 11 (.source r) (.source w) = false := by
  obtain ⟨sc,ca,rt,_,_⟩ := duplicate_full_enum_input
  exact ⟨(common_lowering_has_packet_iff_unique_written_method sc ca).mpr ⟨5,"ShowPack",rt⟩,
    no_independent_selection_rules_out_accepted_file_arm sc ca
      duplicate_original_child_prevents_a_positive_source_election⟩

theorem two_written_methods_do_not_get_guessed_root :
    surfaceRunner588.lower fileWithTwoMethodRoles 11 = none := by
  obtain ⟨sc,ca,no⟩ := both_written_roles_are_in_scope_before_selection
  cases h : surfaceRunner588.lower fileWithTwoMethodRoles 11 with
  | none => rfl
  | some p =>
    obtain ⟨root,rn,rt⟩ := (common_lowering_has_packet_iff_unique_written_method sc ca).mp ⟨p,h⟩
    -- Two original declarations really have the same method spelling.
    unfold RootRole at rt
    rw [no] at rt
    have lengths : 2 = 1 := congrArg List.length rt
    omega

end Runner588
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
