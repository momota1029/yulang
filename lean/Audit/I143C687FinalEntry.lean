import Yulang.I143FinalCheckedEntry687
import Audit.I143C687ProductDependent

namespace Yulang.I143.C687.FinalCheckedAudit
open FinalCheckedEntry
open C683.LayoutAudit (actual)
open Yulang.I142.C677 (Declarative)

#guard checked EchoApply.input && (run EchoApply.input).alternatives.length == 1
#guard checked EchoApply.missingFunction && (run EchoApply.missingFunction).alternatives.isEmpty &&
  !(run EchoApply.missingFunction).residual.isSome
#guard [ProductAudit.nested,ProductDependentAudit.shared,ProductDependentAudit.nested].all
  (fun r => checked (actual r) && (run (actual r)).alternatives.length == 1)
#guard [ProductDependentAudit.contrary,ProductDependentAudit.unsupported,ProductDependentAudit.extraMixed].all
  (fun r => !(checked (actual r)) && (run (actual r)).residual.isSome && (run (actual r)).alternatives.isEmpty)

theorem checked_both : checked CapturedBoth.input = true := by
  simp only [checked,CycleEntryAudit.checked_captures,Bool.true_or]

theorem keeps_both (cap : Common.Row) :
    PipelineImage.Image (run CapturedBoth.input) (CapturedBoth.witnessed cap) :=
  readback _ CapturedReadback.admissible checked_both _ (CapturedBoth.two_uses cap)

theorem open_control : Declarative (actual ProductDependentAudit.unsupported) (.top,Common.rowEmpty) :=
  ProductDependentAudit.control_typed

end Yulang.I143.C687.FinalCheckedAudit

#print axioms Yulang.I143.C687.FinalCheckedEntry.lift
#print axioms Yulang.I143.C687.FinalCheckedEntry.readback
#print axioms Yulang.I143.C687.FinalCheckedEntry.sound
#print axioms Yulang.I143.C687.FinalCheckedEntry.exact
#print axioms Yulang.I143.C687.FinalCheckedEntry.pending
#print axioms Yulang.I143.C687.FinalCheckedEntry.no_alternative
#print axioms Yulang.I143.C687.FinalCheckedAudit.checked_both
#print axioms Yulang.I143.C687.FinalCheckedAudit.keeps_both
#print axioms Yulang.I143.C687.FinalCheckedAudit.open_control
