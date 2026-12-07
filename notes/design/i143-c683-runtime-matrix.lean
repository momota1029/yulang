import Audit.I143C683Repair

open Yulang.I143.C682 Yulang.I143.C683
open LayoutAudit LatticeAudit RepairAudit CompatibleAudit
def keys : List Nat := [1, 17, 31, 58]
def recovered : List Actual.Response := [leftOnly,leftExtra,rightExtra]
def unhandled : List Actual.Response := [closedUnaffected,closedMismatch,mixedFrames]
def successes := keys.flatMap fun k => recovered.map (fun p => Actual.input k (nest p))
def deferred := keys.flatMap fun k => unhandled.map (fun p => Actual.input k (nest p))

#guard successes.all (fun i =>
  (EndpointPipeline.run i).alternatives.isEmpty &&
  (EndpointPipeline.run i).residual.isSome &&
  RepairResume.check i &&
  (RepairResume.run i).alternatives.length == 1 &&
  !(RepairResume.run i).residual.isSome)

#guard deferred.all (fun i =>
  (RepairResume.run i).alternatives.isEmpty &&
  (RepairResume.run i).residual.isSome)

def retained := keys.flatMap fun k =>
  [switchWidth,crossing,oneSidedOpen].map (fun p => Actual.input k (nest p))

#guard retained.all (fun i =>
  (EndpointPipeline.run i).alternatives.length == 1 &&
  !(EndpointPipeline.run i).residual.isSome &&
  !(RepairResume.check i) &&
  (RepairResume.run i).alternatives.length == 1 &&
  !(RepairResume.run i).residual.isSome)

#eval (successes.length,deferred.length,retained.length)
