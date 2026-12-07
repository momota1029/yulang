import Yulang.I143LatticeResume683
import Audit.I143C683Layouts

namespace Yulang.I143.C683.LatticeAudit

open Yulang.I143.C682
open LayoutAudit
open Yulang.I143.C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)

def closedMismatch : Actual.Response :=
  .recordDefault 8 (.inter closed (.record 2 b .exactEmpty)) a
def openBoth : Actual.Response :=
  .recordDefault 8 (.union (.required 1 a) (.required 2 b)) a
def mixedMeet : Actual.Response :=
  .recordDefault 8 (.inter closed openRecord) a
def arrowMeet : Actual.Response :=
  .recordDefault 8 (.inter arrowLeft arrowRight) a

#guard [crossing,differentLabels,openBoth,mixedMeet,arrowMeet].all (fun code =>
  (LayoutResume.resume (actual code)).residual.isSome &&
  LatticeResume.check (actual code) &&
  (LatticeResume.resume (actual code)).alternatives.length == 1 &&
  !(LatticeResume.resume (actual code)).residual.isSome)
#guard [closedMismatch,mixedFrames].all (fun code =>
  (LatticeResume.resume (actual code)).residual.isSome &&
  (LatticeResume.resume (actual code)).alternatives.isEmpty)

theorem admissible_closedMismatch : (actual closedMismatch).Admissible :=
  ⟨rfl,by simp [actual,Actual.input,closedMismatch,nest,Actual.decl]⟩

end Yulang.I143.C683.LatticeAudit

#print axioms Yulang.I143.C683.OpenOverlap.mask_join
#print axioms Yulang.I143.C683.OpenOverlap.concrete_join
#print axioms Yulang.I143.C683.WidthInterView.mask_meet
#print axioms Yulang.I143.C683.WidthInterView.concrete_meet
#print axioms Yulang.I143.C683.InterFrame.merge
#print axioms Yulang.I143.C683.OverlapMerge.merge
#print axioms Yulang.I143.C683.MeetMerge.merge
#print axioms Yulang.I143.C683.LatticeAudit.admissible_closedMismatch
