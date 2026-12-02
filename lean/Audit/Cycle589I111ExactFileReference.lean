import Yulang.GeneralDeclarativeI65I74SurfacePacketBoundary589

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S3 S3.Runner588 S3.Acceptance589 Positive Positive575 Third575 MethodRivals573
open S3.NominalWhere579.Snapshot581.EnumRoster586
open S2.RecursivePrincipal582.RootRouting584

#print axioms positive_source_determines_one_role_item_and_election
#print axioms lookup_impl_agrees
#print axioms body_origin_is_determined
#print axioms independent_reports_are_equal
#print axioms independent_root_mark_sequences_agree
#print axioms independent_child_mark_sequences_agree
#print axioms independent_wire_coordinates_agree
#print axioms exact_reference_pair_is_unique
#print axioms accepted_file_has_exact_independent_reference
#print axioms exact_independent_reference_is_accepted_by_file
#print axioms file_gate_true_iff_exact_independent_reference
#print axioms reference_input_has_unique_receiver_row
#print axioms literal_lower_keeps_raw_equations_in_exact_order
#print axioms reading_actual_receiver_forces_ordinal_zero
#print axioms emitted_tape_lookup_is_exact_even_outside_the_statement_list
#print axioms file_lower_success_proves_scope_and_actual_call
#print axioms file_gate_exact_without_caller_premises
#print axioms legacy_file_gate_forwards_only_the_lowered_problem
#print axioms file_gate_mixed_tags_always_false
#print axioms actual_seed_satisfies_exact_reference_and_is_accepted
#print axioms actual_recursive_keep_satisfies_exact_reference_and_is_accepted
#print axioms deleting_raw_window_alone_preserves_old_readback
#print axioms actual_seed_has_two_independent_missing_wire_checks
#print axioms check_source_tag_uses_original_and_occurrence_but_not_supplied_problem
#print axioms accepted_bare_packet_can_have_wrong_physical_occurrence
#print axioms actual_seed_separates_the_file_gate_from_an_external_packet_claim
#print axioms file_has_a_positive_pair_iff_independent_election

#eval show Option (List Bool) from do
  let (p,rs,ws) ← makeEnumPositiveWire588 seedFile 10
  let (_,rk,wk) ← makeRecursivePositiveWire captureFile 10
  let bare := {p with problem := {p.problem with root := {p.problem.root with occurrence := []}}}
  let checkFile f q r w := checkOriginalFile588 f q (.source r) (.source w)
  pure [
    checkFile seedFile 10 rs ws,
    checkFile captureFile 10 rk wk,
    check surfaceRunner588 bare (.source rs) (.source ws),
    checkFile seedFile 10 rs {ws with rawAddresses := []},
    checkFile seedFile 10 rs {ws with rawAddresses := ws.rawAddresses.reverse},
    checkFile seedFile 10 rs {ws with rawAddresses := ws.rawAddresses ++ [0]},
    checkFile seedFile 10 rs {ws with steps := [(0,0)]},
    checkFile seedFile 10 rs {ws with receiverRowOrdinal := 1},
    checkFile seedFile 10 rs {ws with childMarks := ws.childMarks.reverse},
    checkFile seedFile 9 rs ws,
    checkFile seedFile 20 rs ws,
    checkFile captureFile 10 rs ws,
    checkFile seedFile 10 rk wk,
    checkFile {seedFile with text := " " ++ seedFile.text} 10 rs ws]

#eval [ (surfaceRunner588.lower seedFile 10).isSome,
  (surfaceRunner588.lower captureFile 10).isSome,
  (surfaceRunner588.lower seedFile 9).isNone,
  (surfaceRunner588.lower seedFile 20).isNone,
  (surfaceRunner588.lower {seedFile with text := " " ++ seedFile.text} 10).isNone ]
