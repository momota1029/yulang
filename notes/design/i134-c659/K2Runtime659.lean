import DecisionJoin659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def entry := include_str "../i134-c652/fixtures/entry.yu"
private def both := include_str "../i134-c652/fixtures/entry-both.yu"
private def reverse := include_str "../i134-c652/fixtures/entry-both-reversed.yu"
private def hit := include_str "../i134-c654/fixtures/where-hit.yu"
private def cycle := include_str "../i134-c654/fixtures/where-k2.yu"

private def original (path src : String) : OriginalFile := ⟨path,src.toUTF8⟩
private def occurrence (src : String) : OriginalOccurrence := ⟨"entry.yu",(src.splitOn "\n\n").length⟩
private def input (src : String) (children : List OriginalFile) : List OriginalFile :=
  original "entry.yu" src :: children

private def observation (v : FinalView655) : Option OriginalObservation654 :=
  match v.ruling with
  | .prior x => match x.retained.priority with
    | .role obs => some obs
    | .upper _ => none
  | .delayed _ => none

private def flags (r : JointReport) : Option (OriginalElection × Bool × Bool) := do
  let obs ← observation r.decision
  let .elected w := obs.result.judgment | none
  some (w.decision,obs.result.ready.isSome,obs.release.isSome)

private def checkCase (src : String) (children : List OriginalFile) (want : OriginalElection) (n : Nat) : Bool :=
  let files := input src children
  let q := occurrence src
  (runJoint files q).any fun r =>
    flags r == some (want,false,true) &&
    r.rows.any (fun g => g.receipts.length == n && g.common.length == 3 &&
      g.flows.length == 3 + 3*n && checkGraph files q g) &&
    checkJoint files q r

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let receiver := original "rowgood.yu" cycle
  let safer := original "rowgood.yu" hit
  let second := original "rowsecond.yu" cycle
  let secondSafe := original "rowsecond.yu" hit
  require "the authored cyclic where demand keeps K2 and earlier release but no dictionary, with exact row graph"
    (checkCase entry [receiver] .rejectedK2 1)
  require "only changing privacy keeps the row attested but removes its visible K2"
    (checkCase entry [original "rowgood.yu" (cycle.replace "our impl" "my impl")] .noMatch 1)
  require "both genuine module orders preserve K2 precedence and report the two original covariant heads"
    ([both,reverse].all fun src => checkCase src [safer,second] .rejectedK2 2)
  require "both genuine module orders preserve ambiguity without changing the row graph's arity"
    ([both,reverse].all fun src => checkCase src [safer,secondSafe] .ambiguous 2)
  let guestK2 := original "rowsecond.yu" (cycle.replace "impl Visit" "impl Guest")
  let guestSafe := original "rowsecond.yu" (hit.replace "impl Visit" "impl Guest")
  require "K2 across distinct eligible role names still precedes a safe Visit head in both orders"
    ([both,reverse].all fun src => checkCase src [safer,guestK2] .rejectedK2 2)
  require "two applicable safe heads from different role names still give ambiguity in both orders"
    ([both,reverse].all fun src => checkCase src [safer,guestSafe] .ambiguous 2)
  let src := input both [safer,secondSafe]
  let q := occurrence both
  let some r := runJoint src q | throw (IO.userError "missing typed positive ambiguity")
  let some g := r.rows | throw (IO.userError "missing ambiguity row graph")
  require "reversing the submitted physical receipt order alone cannot attest the same original"
    (!checkJoint src q {r with rows := some {g with receipts := g.receipts.reverse}})
