import Yulang.I144ComposedGateC691

namespace Yulang.I144.C691.ComposedValidation
open C690.Fragment (Program)
open C691.ComposedControls (prog req branchInput branchProg)
open C691.Composed (Packet compile)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open BaseUnionCode (Mask mask)

def boolMask : Fin 1 → Mask := fun _ => mask [.bool]
def intMask : Fin 1 → Mask := fun _ => mask [.int]

theorem field_at_bool_checked :
    (ComposedGate.validate (req 7) boolMask (Composed.candidate (prog 7))).label = "checked" := rfl

theorem field_at_int_empty :
    (ComposedGate.validate (req 7) intMask (Composed.candidate (prog 7))).label = "empty here" := rfl

theorem missing_field_empty :
    (ComposedGate.validate (req 8) boolMask (Composed.candidate (prog 8))).label = "empty here" := rfl

theorem nonliteral_guard_checked :
    (ComposedGate.validate (branchInput false) boolMask (Composed.candidate (branchProg false))).label = "checked" := rfl

theorem wrong_guard_empty :
    (ComposedGate.validate (branchInput true) boolMask (Composed.candidate (branchProg true))).label = "empty here" := rfl

def projectedGuard : Resolved 1 :=
  .field 9 (.record 9 (.lit .bool) (.record 7 C690.ValuationObstruction.applied .emptyRecord))
def unsupported : SymbolicEntry.Input 1 :=
  ⟨C690.Controls.send.table,.branch projectedGuard (.lit .int) (.lit .unit)⟩
def unsupportedProg : Program 1 1 := .family unsupported

def unsettled : Packet unsupported.table unsupported.ast :=
  (compile unsupported.table unsupported.ast).get (by rfl)

theorem projected_guard_actual :
    Composed.candidate unsupportedProg = .plan unsupported unsettled := rfl

theorem projected_guard_retained :
    ComposedGate.validate unsupported boolMask (Composed.candidate unsupportedProg) = .pending unsettled := rfl

theorem projected_guard_has_no_test : ComposedGate.test boolMask unsettled.code = none := rfl

end Yulang.I144.C691.ComposedValidation
