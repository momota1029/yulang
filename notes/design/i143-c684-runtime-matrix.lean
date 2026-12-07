import Audit.I143C684Directional

namespace Yulang.I143.C684.Runtime
open Yulang.I143.C682 Yulang.I143.C683
open LayoutAudit
def keys : List Nat := [1,17,31,58]
def positive : List Actual.Response := [
  LatticeAudit.closedMismatch,RepairAudit.closedUnaffected,mixedFrames,
  DualAudit.unrelated,LazyAudit.ignored,MixedAudit.missing,OpenAudit.absent,DirectionalAudit.domainUse]
def negative : List Actual.Response := [
  DirectionalAudit.conflicted,UniversalAudit.unstable,OpenAudit.observed,LazyAudit.needed]
def prior : List Actual.Response := [switchWidth,crossing,RepairAudit.leftExtra]

def atKeys (forms : List Actual.Response) :=
  keys.flatMap fun k => forms.map (fun p => Actual.input k (nest p))

#guard (atKeys positive).all (fun i =>
  (RepairResume.run i).residual.isSome &&
  (DirectionalResume.run i).alternatives.length == 1 &&
  !(DirectionalResume.run i).residual.isSome)

#guard (atKeys negative).all (fun i =>
  (DirectionalResume.run i).residual.isSome &&
  (DirectionalResume.run i).alternatives.isEmpty)

#guard (atKeys prior).all (fun i =>
  (RepairResume.run i).alternatives.length == 1 &&
  !(RepairResume.run i).residual.isSome &&
  (DirectionalResume.run i).alternatives.length == 1 &&
  !(DirectionalResume.run i).residual.isSome)

#eval ((atKeys positive).length,(atKeys negative).length,(atKeys prior).length)

end Yulang.I143.C684.Runtime
