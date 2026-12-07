import Yulang.I143CapturedReadback687
import Audit.I143C687CapturedBothAudit

namespace Yulang.I143.C687.CapturedReadbackAudit
open CapturedBoth (input)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative infer)
open Yulang.CommonEffectClauseNormalisation (normalise)
set_option maxHeartbeats 0
set_option maxRecDepth 260000
set_option cbv.maxSteps 2400000

def shape := (normalise (DirectReceipt.initial input)).map
  (fun cs => cs.map (fun c => (c.locals,c.atoms.length,Yulang.I143.C678.DirectRecovery.clauseCheck c)))

#guard shape == some [(51,74,true),(32,46,true)]

theorem check : DirectReceipt.checked input = true := by cbv

theorem exact_return (out : Computation) : Declarative input out ↔
    ∃ a ∈ (infer input).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Common.CompEquivalent (a.instantiate rr vv) out :=
  CapturedReadback.exact_out check out

theorem retained_capture (cap : Common.Row) :
    ∃ a ∈ (infer input).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Common.CompEquivalent (a.instantiate rr vv) (CapturedBoth.witnessed cap) :=
  CapturedReadback.all_captures_returned check cap

end Yulang.I143.C687.CapturedReadbackAudit

#print axioms Yulang.I143.C687.CapturedReadback.sub_result
#print axioms Yulang.I143.C687.CapturedReadback.exact_out
#print axioms Yulang.I143.C687.CapturedReadback.all_captures_returned
#print axioms Yulang.I143.C687.CapturedReadbackAudit.check
#print axioms Yulang.I143.C687.CapturedReadbackAudit.exact_return
#print axioms Yulang.I143.C687.CapturedReadbackAudit.retained_capture
