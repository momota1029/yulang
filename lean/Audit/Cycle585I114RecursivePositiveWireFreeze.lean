import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWirePremise585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootWireSupport585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootWireRead585
import Yulang.GeneralDeclarativeI65I74SurfaceExactFiniteWireFields585

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582.RootRouting584

#print axioms original_addresses_project_to_all_visible_source_ordinals
#print axioms independent_offer_at_one_ordinal_is_functional
#print axioms positive_rows_satisfy_the_independent_root_mark_meaning
#print axioms physical_raw_addresses_of_original_equation_seeds_are_valid
#print axioms actual_keep_supplies_the_entire_new_positive_wire_premise
#print axioms actual_keep_applies_the_whole_frozen_body_wire_contract
#print axioms a_source_guard_cannot_accept_a_different_report_on_the_same_made_source
#print axioms actual_keep_frozen_gate_refuses_a_spurious_write_or_trace_step
#print axioms actual_showPack_cannot_receive_any_positive_made_packet
#print axioms the_actual_selected_receipt_reads_the_same_stage_and_root
#print axioms report_fields_equal_iff_same_report
#print axioms wire_fields_equal_iff_same_wire
#print axioms finite_wire_field_compare_iff

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 Positive Positive575 Keep575 RecursivePrincipal582 RootRouting584

-- The finite equality helper on the real inputs is not the (unproved)
-- frozen whole checker. Each adversarial value changes just one field.
#eval show Option (List Bool) from do
  let t := Emit574.emittedTape captureFile 10
  let p ← Lower576.lower t
  let st ← S3.Lower578.lower t
  let out ← routeWrittenSolvedRoot t
  match out.outcome with
  | .uniqueWhereFree j =>
    let rep ← positiveReportAt p st j
    let wire := readPositiveWire st out j
    let body := rep.rootBody
    let replacement := {body.rhs with span := {body.rhs.span with startByte := body.rhs.span.startByte + 1}}
    let mutatedDictionary := match rep.dictionary with
      | .node k _ => .node k [.node k []]
    pure [compareFiniteWireFields rep rep wire wire,
      compareFiniteWireFields rep {rep with rootBody := {body with rhs := replacement}} wire wire,
      compareFiniteWireFields rep {rep with writes := [(99,⟨1,2⟩)]} wire wire,
      compareFiniteWireFields rep {rep with dictionary := mutatedDictionary} wire wire,
      compareFiniteWireFields rep rep wire {wire with rawAddresses := wire.rawAddresses.tail},
      compareFiniteWireFields rep rep wire {wire with steps := [(0,0)]}]
  | _ => none
