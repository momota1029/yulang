import NegativeHeads

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657
set_option maxRecDepth 46000
set_option maxHeartbeats 16000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

/-- The entry is shared byte for byte; changing only the directly loaded
child roster does not change this earlier producer. All changed loaded
rows still pass the original freshness guard. -/
theorem variant_prelude (s : Side) : runPrelude (files s) q = runPrelude bundle q := by
  have st : readReleaseStub (variantRoot s) = readReleaseStub root := by
    have shared : readReleaseStub (variantRoot s) = some stub := stub_read
    exact shared.trans stub_read.symm
  have prefixEq : prefixBeforeRelease (variantRoot s) = prefixBeforeRelease root := rfl
  have argument : (inp s).argument = input.argument := rfl
  simp only [runPrelude,Option.bind_eq_bind,variant_read,C656OrdinaryLoader.exact_root,Option.bind_some,
    exact_guarded,guarded_read,st,prefixEq,argument]

#print axioms variant_prelude
end C657
