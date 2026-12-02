import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWireActual586
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveWireDomain586

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 Positive Positive575 Third575 Keep575 RecursivePrincipal582 RootRouting584

#print axioms recursive_wire_checker_reads_all_and_only_made_fields
#print axioms same_tape_positive_make_equation
#print axioms made_recursive_positive_packet_reads_its_original_source
#print axioms every_independent_positive_recursive_dictionary_is_made_and_checked
#print axioms unchanged_scoped_recursive_positive_wire_goal_holds
#print axioms no_independent_recursive_selection_means_no_made_positive_wire
#print axioms kept_body_and_wire_are_made_and_checked_by_the_actual_composition
#print axioms actual_recursive_showPack_cannot_make_or_check_a_positive_wire
#print axioms changed_full_recursive_report_or_wire_fails_same_source_gate
#print axioms actual_keep_mutations_apply_the_now_closed_frozen_contract

#print axioms enum_source_is_left_for_its_separate_positive_lane
#print axioms absent_unique_written_method_cannot_make_a_positive_recursive_packet

#eval show Option (Nat × Nat × String × List Nat × Nat × Option Nat × List Bool) from do
  let (_,rep,wire) ← makeRecursivePositiveWire captureFile 10
  let gate := checkRecursivePositiveWire captureFile 10
  let body := rep.rootBody
  let replacement := {body.rhs with span := {body.rhs.span with startByte := body.rhs.span.startByte + 1}}
  let mutatedDictionary := match rep.dictionary with
    | .node k _ => .node k [.node k []]
  pure (body.sourceDecl,body.registryOrdinal,body.rhs.value,wire.rawAddresses,
    wire.receiverRowOrdinal,wire.childOrdinal,[
    gate rep wire,
    gate {rep with rootBody := {body with rhs := replacement}} wire,
    gate {rep with rootBody := {body with registryOrdinal := body.registryOrdinal + 1}} wire,
    gate {rep with writes := [(99,⟨1,2⟩)]} wire,
    gate {rep with child := some (0,body.rhs.span,body)} wire,
    gate {rep with dictionary := mutatedDictionary} wire,
    gate rep {wire with rawAddresses := wire.rawAddresses.tail},
    gate rep {wire with receiverRowOrdinal := wire.receiverRowOrdinal + 1},
    gate rep {wire with rootMarks := [(wire.rootOrdinal,.mismatch)]},
    gate rep {wire with steps := [(0,0)]},
    checkRecursivePositiveWire captureFile 9 rep wire,
    checkRecursivePositiveWire thirdFile 10 rep wire])

#eval (makeRecursivePositiveWire thirdFile 10).isNone
#eval (makeRecursivePositiveWire seedFile 10).isNone
