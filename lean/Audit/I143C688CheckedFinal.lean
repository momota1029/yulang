import Yulang.I143CheckedFinal688
import Audit.I143C688CheckedResolved
import Audit.I143C688Diagonal

namespace Yulang.I143.C688.CheckedFinalAudit
open Yulang.I143.C687
open CheckedFinal
open C683.LayoutAudit (actual declarative_top)
open Yulang.I142.C677 (Declarative)

#guard [VariantAudit.hidden,VariantAudit.cross,AdaptiveMeetAudit.nestedDomain,
    PolarAudit.negativeInter,PolarAudit.negativeUnion,FactoredAudit.sameVariant,
    FactoredAudit.samePair,FactoredAudit.bothArrows].all (fun t =>
  covered (actual t) && (run (actual t)).alternatives.length == 1 && !(run (actual t)).residual.isSome)
#guard !(covered (actual FactoredAudit.sameTagUnion)) &&
  (run (actual FactoredAudit.sameTagUnion)).alternatives.isEmpty &&
  (run (actual FactoredAudit.sameTagUnion)).residual.isSome
#guard covered EchoApply.input && (run EchoApply.input).alternatives.length == 1
#guard covered EchoApply.missingFunction && (run EchoApply.missingFunction).alternatives.isEmpty &&
   !(run EchoApply.missingFunction).residual.isSome

theorem track_actual_control : Declarative (actual FactoredAudit.sameTagUnion) (.top,Common.rowEmpty) :=
  declarative_top _

theorem captures_checked (cap : Common.Row) :
    PipelineImage.Image (run CapturedBoth.input) (CapturedBoth.witnessed cap) :=
  readback _ CapturedReadback.admissible
    (by simp only [covered,CheckedResolved.checked,CheckedImage.covered,CapturedReadbackAudit.check,Bool.true_or])
    _ (CapturedBoth.two_uses cap)

end Yulang.I143.C688.CheckedFinalAudit

#print axioms Yulang.I143.C688.CheckedFinal.lifts
#print axioms Yulang.I143.C688.CheckedFinal.readback
#print axioms Yulang.I143.C688.CheckedFinal.sound
#print axioms Yulang.I143.C688.CheckedFinal.exact
#print axioms Yulang.I143.C688.CheckedFinal.retains_pending
#print axioms Yulang.I143.C688.CheckedFinal.principal_criterion
#print axioms Yulang.I143.C688.CheckedFinalAudit.track_actual_control
#print axioms Yulang.I143.C688.CheckedFinalAudit.captures_checked
