import Yulang.I143CycleEntry687
import Audit.I143C687Product
import Audit.I143C687ScopedPrincipality

namespace Yulang.I143.C687.CycleEntryAudit
open CycleEntry
open C683.LayoutAudit (actual declarative_top)
open Yulang.I142.C677 (Declarative)

#guard checked EchoApply.input && (run EchoApply.input).alternatives.length == 1
#guard checked EchoApply.missingFunction && (run EchoApply.missingFunction).alternatives.isEmpty &&
  !(run EchoApply.missingFunction).residual.isSome
#guard checked (actual ProductAudit.nested) && (run (actual ProductAudit.nested)).alternatives.length == 1
#guard !(checked (actual ProductAudit.hidden)) && (run (actual ProductAudit.hidden)).residual.isSome &&
  (run (actual ProductAudit.hidden)).alternatives.isEmpty

theorem unchecked_control_has_a_declarative_model :
    Declarative (actual ProductAudit.hidden) (.top,Common.rowEmpty) := declarative_top _

theorem checked_captures : checked CapturedBoth.input = true := by
  have h := CapturedReadbackAudit.check
  simp only [checked,CheckedImage.covered,h,Bool.true_or]

theorem exact_capture (cap : Common.Row) :
    PipelineImage.Image (run CapturedBoth.input) (CapturedBoth.witnessed cap) :=
  readback _ CapturedReadback.admissible checked_captures _ (CapturedBoth.two_uses cap)

theorem echo_principal : ScopedPrincipality.Principal EchoApply.input (run EchoApply.input) := by
  have h : CheckedImage.covered EchoApply.input = true := by
    simp only [CheckedImage.covered,EchoAudit.verified_check,Bool.or_true]
  rw [inherits_early _ h]
  exact ScopedPrincipalityAudit.echo_principal

theorem one_principal : ScopedPrincipality.Principal OneWeakening.input (run OneWeakening.input) := by
  have h : CheckedImage.covered OneWeakening.input = true := by
    simp only [CheckedImage.covered,StripAndOneAudit.one_checked,Bool.true_or]
  rw [inherits_early _ h]
  exact ScopedPrincipalityAudit.pure_arrow_principal

end Yulang.I143.C687.CycleEntryAudit

#print axioms Yulang.I143.C687.CycleEntry.later_readback
#print axioms Yulang.I143.C687.CycleEntry.readback
#print axioms Yulang.I143.C687.CycleEntry.sound
#print axioms Yulang.I143.C687.CycleEntry.exact
#print axioms Yulang.I143.C687.CycleEntry.unchecked_fallback
#print axioms Yulang.I143.C687.CycleEntry.principal_criterion
#print axioms Yulang.I143.C687.CycleEntry.retains_pending
#print axioms Yulang.I143.C687.CycleEntryAudit.unchecked_control_has_a_declarative_model
#print axioms Yulang.I143.C687.CycleEntryAudit.checked_captures
#print axioms Yulang.I143.C687.CycleEntryAudit.exact_capture
#print axioms Yulang.I143.C687.CycleEntryAudit.echo_principal
#print axioms Yulang.I143.C687.CycleEntryAudit.one_principal
