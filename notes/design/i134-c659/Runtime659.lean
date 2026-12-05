import DecisionJoin659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def raw := include_str "../i134-c656/fixtures/ordinary-kept.yu"
private def child := include_str "../i134-c656/fixtures/ingress-public.yu"
private def priv := include_str "../i134-c656/fixtures/ingress-private.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def files (x y : String) : List OriginalFile := [⟨"e.yu",x.toUTF8⟩,⟨"h.yu",y.toUTF8⟩]
private def obs (v : FinalView655) : Option OriginalObservation654 :=
  match v.ruling with
  | .prior p => match p.retained.priority with
    | .role r => some r
    | .upper _ => none
  | .delayed _ => none
private def seen (j : JointReport) : Option OriginalElection := do
  let o ← obs j.decision
  let .elected e := o.result.judgment | none
  some e.decision

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let good := files raw child
  let some a := runJoint good q | throw (IO.userError "missing valid original ordinary result")
  let some g := a.rows | throw (IO.userError "missing valid graph")
  let [r] := g.receipts | throw (IO.userError "wrong singleton receipt")
  let some e := r.edges[5]? | throw (IO.userError "missing sixth edge")
  require "ordinary result keeps the original ready dictionary and original release"
    (seen a == some (.kept r.head) && (obs a.decision).any (fun p => p.release.isSome && p.result.ready.isSome) &&
      checkJoint good q a)
  require "covariant endpoint is the original header; the binder remains a distinct equality witness"
    (e.low == .argument && e.high == .head &&
      e.fromSite == ⟨"e.yu",15,564,565⟩ && e.intoSite == ⟨"h.yu",0,0,28⟩ &&
      r.head.binderSite == ⟨"h.yu",0,24,26⟩)
  require "old receipt still runs as before, but cannot pass as the normalized physical report"
    (checkReceipt good q (makeReceipt r.argument r.head) &&
      !checkGraph good q {g with receipts := [makeReceipt r.argument r.head]})
  let rev := {e with low := .head,high := .argument,fromSite := e.intoSite,intoSite := e.fromSite}
  require "the reversed inclusion, omitted inclusion, wrong kind and wrong polarity are rejected"
    (!checkGraph good q {g with receipts := [{r with edges := r.edges.take 5 ++ [rev]}]} &&
      !checkGraph good q {g with receipts := [{r with edges := r.edges.take 5}]} &&
      !checkGraph good q {g with receipts := [{r with kind := .value}]} &&
      !checkGraph good q {g with receipts := [{r with polarity := .negative}]})
  let pure := files (raw.replace "my f () = E::o()" "my f () = true") child
  let some b := runJoint pure q | throw (IO.userError "missing pure contrast")
  let some pg := b.rows | throw (IO.userError "missing pure graph")
  require "changing source callback to pure closes the lower seed; source windows prohibit borrowed report"
    ((pg.receipts.head?).any (fun p => p.argument.body.lower == [] && p.head == r.head) &&
      r.argument.body.lower == ["E"] && checkJoint pure q b &&
      !checkJoint pure q {b with rows := some g} && !checkJoint good q {a with rows := some pg})
  require "an accepted ordinary decision cannot omit its physical report"
    (!checkJoint good q {a with rows := none})
  let hidden := files raw priv
  let some c := runJoint hidden q | throw (IO.userError "missing hidden contrast")
  require "private child is checked as a loaded row without becoming a visible candidate"
    (seen c == some .noMatch && c.rows.any (fun x => x.receipts.length == 1) && checkJoint hidden q c)
  let twice := files raw (child ++ "\n" ++ child)
  let some d := runJoint twice q | throw (IO.userError "missing ambiguity contrast")
  require "distinct admissible physical windows survive a genuine ambiguity without a dictionary"
    (seen d == some .ambiguous && d.rows.any (fun x => match x.receipts with
      | [j,k] => j.head.headerSite != k.head.headerSite && j.head.binderSite != k.head.binderSite
      | _ => false) && (obs d.decision).any (fun o => o.result.ready.isNone) && checkJoint twice q d)
  let empty := files raw "enum z = t\n"
  let some eg := runGraph empty q | throw (IO.userError "empty row roster did not admit source")
  require "an empty candidate roster retains the three physical edges at the actual source"
    (eg.receipts.isEmpty && eg.common.length == 3 && eg.flows == eg.common && checkGraph empty q eg)
  let bad := files raw (child.replace "our x.v" "our x.z")
  let some x := runJoint bad q | throw (IO.userError "missing static fault")
  require "static faults take priority over any speculative row attachment"
    ((obs x.decision).any (fun o => match o.result.judgment with
      | .staticRejected v => !v.faults.isEmpty
      | _ => false) &&
      x.rows.isNone && checkJoint bad q x && !checkJoint bad q {x with rows := some g})
  require "a wrong terminal occurrence cannot reuse the genuine joint result"
    (!checkJoint good ⟨"e.yu",14⟩ a)
