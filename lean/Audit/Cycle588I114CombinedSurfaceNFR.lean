import Yulang.GeneralDeclarativeI65I74SurfaceRunnerCanonicalBoundary588
import Yulang.GeneralDeclarativeI65I74SurfaceRunnerRawAddresses588
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingActual584

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S3 Positive Positive575 Third575 MethodRivals573 RecursivePrincipal582 RootRouting584
open S3.Runner588 S3.NominalWhere579.Snapshot581.EnumRoster586

#print axioms independent_selection_has_one_written_method588
#print axioms enum_packet_is_the_common_lowered_packet
#print axioms recursive_packet_is_the_common_lowered_packet
#print axioms common_lowered_packet_has_original_root_and_context
#print axioms authored_file_gate_is_independent_source_sound
#print axioms authored_file_gate_has_every_independent_positive_dictionary
#print axioms actual_surface_runner_source_sound
#print axioms unchanged_surface_no_false_rejection_A_holds
#print axioms legacy_arm_is_the_same_flat_checker
#print axioms mixed_arms_still_return_false
#print axioms common_lowering_has_packet_iff_unique_written_method
#print axioms no_independent_selection_rules_out_accepted_file_arm
#print axioms different_original_report_or_wire_is_not_accepted_by_common_runner
#print axioms checked_original_file_uses_its_exact_lowered_problem
#print axioms file_outside_the_written_scope_never_reaches_the_runner
#print axioms actual_seed_complete_in_combined_surface_runner
#print axioms actual_recursive_keep_complete_in_combined_surface_runner
#print axioms recursive_showPack_lowers_but_has_no_checked_positive_report
#print axioms duplicate_child_lowers_but_does_not_gain_an_accepted_report
#print axioms two_written_methods_do_not_get_guessed_root
#print axioms adding_a_step_preserves_reference_reads_but_fails_the_file_gate
#print axioms actual_seed_separates_reference_reads_from_canonical_checking
#print axioms accepted_authored_file_report_and_wire_are_unique
#print axioms accepted_original_file_wire_reads_every_raw_address_in_order

#check seed_uses_exact_fixed_target unchanged_surface_no_false_rejection_A_holds
#check capture_uses_exact_fixed_target unchanged_surface_no_false_rejection_A_holds

#eval show Option (List Bool) from do
  let (_,seedRep,seedWire) ← makeEnumPositiveWire588 seedFile 10
  let (_,keepRep,keepWire) ← makeRecursivePositiveWire captureFile 10
  let (_,enumKeepRep,enumKeepWire) ← makeEnumPositiveWire588 keepEnumFile587 10
  let fCheck f q r w := checkOriginalFile588 f q (.source r) (.source w)
  pure [
    fCheck seedFile 10 seedRep seedWire,
    fCheck captureFile 10 keepRep keepWire,
    fCheck keepEnumFile587 10 enumKeepRep enumKeepWire,
    fCheck keepEnumFile587 10 keepRep keepWire,
    fCheck seedFile 10 keepRep keepWire,
    fCheck captureFile 10 seedRep seedWire,
    fCheck Boundary577.duplicateFile 11 seedRep seedWire,
    fCheck NominalWhere579.twiceWhereFile 11 seedRep seedWire,
    fCheck thirdFile 10 seedRep seedWire,
    fCheck thirdFile 10 keepRep keepWire,
    fCheck fileWithTwoMethodRoles 11 seedRep seedWire,
    fCheck seedFile 9 seedRep seedWire,
    fCheck seedFile 10 seedRep {seedWire with childMarks := seedWire.childMarks.reverse},
    fCheck captureFile 10 {keepRep with writes := [(99,⟨1,2⟩)]} keepWire]

#eval [ (surfaceRunner588.lower seedFile 10).isSome,
  (surfaceRunner588.lower captureFile 10).isSome,
  (surfaceRunner588.lower Boundary577.duplicateFile 11).isSome,
  (surfaceRunner588.lower NominalWhere579.twiceWhereFile 11).isSome,
  (surfaceRunner588.lower thirdFile 10).isSome,
  (surfaceRunner588.lower fileWithTwoMethodRoles 11).isNone ]

#eval (routeWrittenSolvedRoot (Emit574.emittedTape thirdFile 10)).map (fun o =>
  match o.outcome with
  | .reachedK2 nodes => nodes.length
  | _ => 0)
