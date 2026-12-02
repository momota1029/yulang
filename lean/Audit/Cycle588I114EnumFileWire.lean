import Yulang.GeneralDeclarativeI65I74SurfaceEnumPositiveWireActual588

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S3 Positive
open S3.NominalWhere579.Snapshot581.EnumRoster586

#print axioms enum_wire_gate_exact_all_finite_fields
#print axioms made_enum_wire_reads_original_selected_problem
#print axioms every_independent_enum_dictionary_is_made_and_checked
#print axioms unchanged_scoped_enum_positive_wire_goal_holds
#print axioms changed_enum_report_or_wire_fails_exact_source_gate
#print axioms actual_seed_enum_packet_is_made_and_checked

#eval show Option (BodyOrigin × (Nat × Span × BodyOrigin) × List Nat ×
    List (Nat × CandidateMark) × List Bool) from do
  let (_,r,w) ← makeEnumPositiveWire588 seedFile 10
  let (slot,pos,child) ← r.child
  let gate := checkEnumPositiveWire588 seedFile 10
  let replaceLeaf := match r.dictionary with
    | .node k _ => .node k [.node k []]
  pure (r.rootBody,(slot,pos,child),w.rawAddresses,w.childMarks,[
    gate r w,
    gate {r with child := none} w,
    gate {r with child := some (slot+1,pos,child)} w,
    gate {r with child := some (slot,{pos with startByte := pos.startByte+1},child)} w,
    gate {r with child := some (slot,pos,{child with sourceDecl := child.sourceDecl+1})} w,
    gate {r with child := some (slot,pos,{child with rhs := {child.rhs with value := "other"}})} w,
    gate {r with dictionary := replaceLeaf} w,
    gate {r with writes := [(99,⟨1,2⟩)]} w,
    gate r {w with childOrdinal := none},
    gate r {w with childMarks := w.childMarks.reverse},
    gate r {w with childMarks := [(0,.mismatch),(1,.mismatch)]},
    gate r {w with receiverRowOrdinal := 1},
    gate r {w with rawAddresses := w.rawAddresses.tail},
    gate r {w with steps := [(0,0)]},
    checkEnumPositiveWire588 seedFile 9 r w,
    checkEnumPositiveWire588 Boundary577.duplicateFile 11 r w])

#eval (makeEnumPositiveWire588 keepEnumFile587 10).map fun (_,r,w) =>
  (r.rootBody,r.child,w.rawAddresses,w.childMarks,checkEnumPositiveWire588 keepEnumFile587 10 r w)
#eval (makeEnumPositiveWire588 Boundary577.duplicateFile 11).isNone
#eval (makeEnumPositiveWire588 NominalWhere579.twiceWhereFile 11).isNone
#eval (makeEnumPositiveWire588 captureFile 10).isNone
