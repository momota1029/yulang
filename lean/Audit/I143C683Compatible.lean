import Yulang.I143CompatibleResume683
import Audit.I143C683Lattice
import Yulang.I143ClosedOverlapBarrier683

namespace Yulang.I143.C683.CompatibleAudit

open Yulang.I143.C682
open LayoutAudit LatticeAudit

def oneSidedOpen : Actual.Response :=
  .recordDefault 8 (.inter closed (.required 2 a)) a
def bothOpen : Actual.Response :=
  .recordDefault 8 (.inter (.required 1 a) (.required 2 b)) a
def defaultPresent : Actual.Response :=
  .recordDefault 1 (.inter closed (.required 2 a)) b
def reverse : Actual.Response :=
  .recordDefault 8 (.inter (.required 2 a) closed) b

#guard [oneSidedOpen,bothOpen,defaultPresent,reverse].all (fun code =>
  (LatticeResume.resume (actual code)).residual.isSome &&
  CompatibleResume.check (actual code) &&
  (CompatibleResume.resume (actual code)).alternatives.length == 1 &&
  !(CompatibleResume.resume (actual code)).residual.isSome)
#guard [closedMismatch,mixedFrames].all (fun code =>
  (CompatibleResume.resume (actual code)).residual.isSome &&
  (CompatibleResume.resume (actual code)).alternatives.isEmpty)

end Yulang.I143.C683.CompatibleAudit

#print axioms Yulang.I143.C683.OpenMeet.mask_meet
#print axioms Yulang.I143.C683.OpenMeet.concrete_meet
#print axioms Yulang.I143.C683.OpenMeetMerge.merge
#print axioms Yulang.I143.C683.ClosedOverlapBarrier.union_no_flat
#print axioms Yulang.I143.C683.ClosedOverlapBarrier.inter_no_flat
