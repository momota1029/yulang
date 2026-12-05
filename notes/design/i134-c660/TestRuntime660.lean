import K2Join659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def originalEntry := include_str "../i134-c656/fixtures/ordinary-kept.yu"
private def baselineChild := include_str "../i134-c656/fixtures/ingress-public.yu"
private def cyclicChild := include_str "fixtures/ordinary-k2-child.yu"
private def originals (child : String) : List OriginalFile := [⟨"e.yu",originalEntry.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
private def site : OriginalOccurrence := ⟨"e.yu",15⟩

private def view (v : FinalView655) : Option OriginalObservation654 :=
  match v.ruling with
  | .prior p => match p.retained.priority with
    | .role o => some o
    | .upper _ => none
  | .delayed _ => none

private def require (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError label)

def main : IO Unit := do
  let files := originals cyclicChild
  let some k2 := runJoint files site | throw (IO.userError "no K2 joint result")
  let some o := view k2.decision | throw (IO.userError "not ordinary K2")
  let .elected e := o.result.judgment | throw (IO.userError "not typed")
  require "unchanged archived producer, original where capture, K2, retained release and physical graph"
    (e.decision == .rejectedK2 && o.result.ready.isNone && o.release.isSome &&
      k2.rows.isSome && checkJoint files site k2)
  let plain := originals baselineChild
  let some before := runJoint plain site | throw (IO.userError "no ready joint result after deletion")
  let some old := view before.decision | throw (IO.userError "not ordinary baseline")
  require "deleting exactly the where line restores the original ready outcome without changing the row graph"
    (cyclicChild.replace "    where L('a, a = e)\n" "" == baselineChild &&
      old.result.ready.isSome && old.release == o.release && before.rows == k2.rows &&
      checkJoint plain site before)
  require "unchanged physical row graph is not authority for a borrowed non-K2 decision or dictionary"
    (!checkJoint files site before && !checkJoint plain site k2)
  let privateFiles := originals (cyclicChild.replace "our impl" "my impl")
  let some hidden := runJoint privateFiles site | throw (IO.userError "no hidden joint result")
  let some hiddenView := view hidden.decision | throw (IO.userError "not ordinary hidden")
  let .elected hiddenElection := hiddenView.result.judgment | throw (IO.userError "not typed hidden")
  require "privacy alone hides the where candidate but does not delete its loaded physical row"
    (hiddenElection.decision == .noMatch && hiddenView.result.ready.isNone &&
      hidden.rows.any (fun x => x.receipts.length == 1) && checkJoint privateFiles site hidden)
  let renamedEntry := originalEntry.replace "({n: j a}).v" "({m: j a}).v"
  let renamedFiles : List OriginalFile := [⟨"e.yu",renamedEntry.toUTF8⟩,⟨"h.yu",cyclicChild.toUTF8⟩]
  let some mismatch := runJoint renamedFiles site | throw (IO.userError "no mismatched-record joint result")
  let some mv := view mismatch.decision | throw (IO.userError "not ordinary mismatch")
  let .elected me := mv.result.judgment | throw (IO.userError "not typed mismatch")
  require "changing only the outer record field prevents capture and K2 without removing the loaded row"
    (me.decision == .noMatch && mismatch.rows.any (fun x => x.receipts.length == 1) &&
      checkJoint renamedFiles site mismatch && !checkJoint renamedFiles site k2)
  let kindFiles := originals (cyclicChild.replace "where L('a, a = e)" "where L('r, a = e)")
  require "an ordinary where input cannot borrow the distinct effect-row binder"
    ((runJoint kindFiles site).isNone && !checkJoint kindFiles site k2 &&
      runGraph kindFiles site == k2.rows)
  let pureEntry := include_str "../i134-c657/fixtures/pure-entry.yu"
  let pureFiles : List OriginalFile := [⟨"e.yu",pureEntry.toUTF8⟩,⟨"h.yu",cyclicChild.toUTF8⟩]
  let some pure := runJoint pureFiles site | throw (IO.userError "no pure K2 joint result")
  let some pv := view pure.decision | throw (IO.userError "not ordinary pure K2")
  let .elected pe := pv.result.judgment | throw (IO.userError "not typed pure K2")
  require "making the callback pure removes the lower effect but cannot erase first-position K2"
    (pe.decision == .rejectedK2 && pv.release.isSome && pv.result.ready.isNone &&
      checkJoint pureFiles site pure &&
      pure.rows.any (fun g => g.receipts.any (fun r => r.argument.body.lower.isEmpty)) &&
      !checkJoint pureFiles site k2)
  let privateFault := originals ((cyclicChild.replace "our impl" "my impl").replace "our x.v" "our x.z")
  let some faultResult := runJoint privateFault site | throw (IO.userError "no private static diagnostic")
  let some diag := view faultResult.decision | throw (IO.userError "not a scoped original diagnostic")
  let .staticRejected info := diag.result.judgment | throw (IO.userError "private stale method bypassed static validation")
  require "a loaded private wrong method is diagnosed before election even though raw rows remain readable"
    (!info.faults.isEmpty && faultResult.rows.isNone && (runGraph privateFault site).isSome &&
      checkJoint privateFault site faultResult)
