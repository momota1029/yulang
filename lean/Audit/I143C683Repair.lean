import Yulang.I143RepairResume683
import Audit.I143C683Endpoints

namespace Yulang.I143.C683.RepairAudit
open C682 LayoutAudit LatticeAudit
def leftOnly : Actual.Response := .recordDefault 1 (.union (.record 1 a .exactEmpty) .exactEmpty) b
def leftExtra : Actual.Response := .recordDefault 1 (.union closed (.record 2 a .exactEmpty)) b
def rightExtra : Actual.Response := .recordDefault 1 (.union (.record 2 a .exactEmpty) closed) b
def closedUnaffected : Actual.Response := .recordDefault 9 (.union (.record 1 a .exactEmpty) .exactEmpty) b

#guard [leftOnly,leftExtra,rightExtra].all (fun code =>
  (EndpointPipeline.run (actual code)).residual.isSome &&
  RepairResume.check (actual code) &&
  (RepairResume.run (actual code)).alternatives.length == 1 &&
  !(RepairResume.run (actual code)).residual.isSome)

#guard [closedUnaffected,closedMismatch,mixedFrames].all (fun code =>
  (RepairResume.run (actual code)).residual.isSome &&
  (RepairResume.run (actual code)).alternatives.isEmpty)

theorem boundary_admissible : (actual closedMismatch).Admissible := admissible_closedMismatch

end Yulang.I143.C683.RepairAudit

#print axioms Yulang.I143.C683.DefaultUnionRepair.applyUnion
#print axioms Yulang.I143.C683.RepairResume.readback
#print axioms Yulang.I143.C683.RepairAudit.boundary_admissible
