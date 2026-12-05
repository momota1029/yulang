import CycleWhere660
import CycleMethod660

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C660
set_option maxRecDepth 30000
set_option maxHeartbeats 45000000
set_option cbv.maxSteps 11000000
attribute [local cbv_eval] String.contains_char_eq

theorem candidate_read : readOneWhereCandidate cycleRoot roleInventory actualArgument childMethod =
    some cycleCandidate := by
  have hit : unique (matchingOriginalRow (staticChildSites cycleRoot) childMethod) =
      some (cyclicFile,cyclicBlock) := by
    apply (unique_exact _ _).mpr
    simp only [child_sites,matchingOriginalRow,List.filter_cons,List.filter_nil,raw_rows]
    simp
  have role : (unique (rolesNamed roleInventory actualHead.head.role)).any
      (fun r => r.arity == 2 && r.declaration.method == actualArgument.call.method) = true := by cbv
  have scope : checkWhereScope roleInventory actualHead whereClause.clause = true := by cbv
  have same : actualHead.head.nominal = actualArgument.nominal := by decide
  have fresh : FreshHead actualHead := by decide
  simp [readOneWhereCandidate,hit,child_where,cycleCandidate,role,scope,same,fresh]

#print axioms candidate_read

end C660
