import Yulang.I143PipelineImage687
import Audit.I143C687CapturedReadback
import Audit.I143C687NegativeTemplate

namespace Yulang.I143.C687.PipelineImageAudit
open PipelineImage
open C686.SplitParserAudit (unsigned)
open C683.LayoutAudit (actual)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option cbv.maxSteps 2400000

#guard (run EchoApply.input).alternatives.length == 1
#guard (run EchoApply.missingFunction).alternatives.isEmpty && !(run EchoApply.missingFunction).residual.isSome
#guard (run (actual unsigned)).alternatives.length == 1
#guard (run (actual NegativeAudit.compoundDomain)).residual.isSome
#guard covered (actual unsigned)
#guard !(covered (actual NegativeAudit.compoundDomain))

theorem captures_covered : covered CapturedBoth.input = true := by
  have h := CapturedReadbackAudit.check
  simp only [covered,CheckedImage.covered,h,Bool.true_or]

theorem echo_covered : covered EchoApply.input = true := by
  have h := EchoAudit.verified_check
  simp only [covered,CheckedImage.covered,h,Bool.or_true,Bool.true_or]



theorem captures_still_returned (cap : Common.Row) : Image (run CapturedBoth.input) (CapturedBoth.witnessed cap) :=
  (complete_checked CapturedBoth.input CapturedReadback.admissible captures_covered _).mp (CapturedBoth.two_uses cap)

end Yulang.I143.C687.PipelineImageAudit

#print axioms Yulang.I143.C687.PipelineImage.lift
#print axioms Yulang.I143.C687.PipelineImage.readback
#print axioms Yulang.I143.C687.PipelineImage.exact
#print axioms Yulang.I143.C687.PipelineImage.complete_checked
#print axioms Yulang.I143.C687.PipelineImage.sound_unchecked
#print axioms Yulang.I143.C687.PipelineImage.untouched_outside_check
#print axioms Yulang.I143.C687.PipelineImage.no_results_only_if_untypable_on_check
#print axioms Yulang.I143.C687.PipelineImageAudit.captures_covered
#print axioms Yulang.I143.C687.PipelineImageAudit.echo_covered
#print axioms Yulang.I143.C687.PipelineImageAudit.captures_still_returned
