import Yulang.I143CheckedResolved688
import Audit.I143C688Factored
import Audit.I143C688SymbolicOffer

namespace Yulang.I143.C688.CheckedResolvedAudit
open Yulang.I143.C687
open CheckedResolved
open C683.LayoutAudit (actual declarative_top)
open Yulang.I142.C677 (Declarative)

#guard [VariantAudit.hidden,VariantAudit.cross,AdaptiveMeetAudit.nestedDomain,
    PolarAudit.negativeInter,PolarAudit.negativeUnion,FactoredAudit.sameVariant,
    FactoredAudit.samePair].all (fun t =>
  checked (actual t) && (run (actual t)).alternatives.length == 1 && !(run (actual t)).residual.isSome)
#guard [FactoredAudit.bothArrows,FactoredAudit.sameTagUnion].all (fun t =>
  !(checked (actual t)) && (run (actual t)).alternatives.isEmpty && (run (actual t)).residual.isSome)
#guard checked EchoApply.input && (run EchoApply.input).alternatives.length == 1
#guard checked EchoApply.missingFunction && (run EchoApply.missingFunction).alternatives.isEmpty &&
   !(run EchoApply.missingFunction).residual.isSome

theorem tracked_control_typable : Declarative (actual FactoredAudit.bothArrows) (.top,Common.rowEmpty) :=
  declarative_top _

theorem exact_readback_both (cap : Common.Row) :
    PipelineImage.Image (run CapturedBoth.input) (CapturedBoth.witnessed cap) :=
  readback _ CapturedReadback.admissible (by simp only [checked,CheckedImage.covered,CapturedReadbackAudit.check,Bool.true_or])
    _ (CapturedBoth.two_uses cap)

end Yulang.I143.C688.CheckedResolvedAudit

#print axioms Yulang.I143.C688.CheckedResolved.from_headed
#print axioms Yulang.I143.C688.CheckedResolved.from_strong
#print axioms Yulang.I143.C688.CheckedResolved.later_readback
#print axioms Yulang.I143.C688.CheckedResolved.readback
#print axioms Yulang.I143.C688.CheckedResolved.sound
#print axioms Yulang.I143.C688.CheckedResolved.exact
#print axioms Yulang.I143.C688.CheckedResolved.retains_pending
#print axioms Yulang.I143.C688.CheckedResolved.single_scheme
#print axioms Yulang.I143.C688.CheckedResolvedAudit.tracked_control_typable
#print axioms Yulang.I143.C688.CheckedResolvedAudit.exact_readback_both
