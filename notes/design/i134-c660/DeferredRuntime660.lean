import AttachmentLedger660

open C659 C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def entry := include_str "../i134-c652/fixtures/entry.yu"
private def typed := include_str "../i134-c654/fixtures/where-hit.yu"
private def deferred := include_str "../i134-c654/fixtures/where-no-output.yu"
private def q : OriginalOccurrence := ⟨"entry.yu",(entry.splitOn "\n\n").length⟩
private def files (c : String) : List OriginalFile := [⟨"entry.yu",entry.toUTF8⟩,⟨"rowgood.yu",c.toUTF8⟩]
private def kept : OriginalElection → Bool
  | .kept _ => true
  | _ => false
private def release (j : FinalView655) : Option ReleaseTokens654 := do
  let .prior p := j.ruling | none
  let .role r := p.retained.priority | none
  r.release

def main : IO Unit := do
  let a := files typed
  let b := files deferred
  let some ra := runJoint a q | throw (IO.userError "no original ready result")
  let some rb := runJoint b q | throw (IO.userError "no original deferred result")
  let some pa := ordinaryTyped ra.decision | throw (IO.userError "not a typed original decision")
  let some pb := ordinaryTyped rb.decision | throw (IO.userError "not a typed original deferred decision")
  unless kept pa.decision && pa.decision == pb.decision &&
    ra.rows.isSome && ra.rows == rb.rows && (release ra.decision).isSome &&
    release ra.decision == release rb.decision &&
    (readyOn ra.decision).isSome && (readyOn rb.decision).isNone &&
    checkJoint a q ra && checkJoint b q rb &&
    !checkJoint b q ra && !checkJoint a q rb do
      throw (IO.userError "deferred fixture changed more than dictionary readiness, or a stale report was reused")
  IO.println "PASS original missing associated output preserves kept head, raw row graph and release but blocks borrowed ready dictionary"
