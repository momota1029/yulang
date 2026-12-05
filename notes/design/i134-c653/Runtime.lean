import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Direct653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""

private def occ (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((textOf f).splitOn "\n\n").length⟩

private def edit (f : OriginalFile) (fromText toText : String) : OriginalFile :=
  { f with bytes := ((textOf f).replace fromText toText).toUTF8 }

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let read (name path : String) : IO OriginalFile :=
    return ⟨path, ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let e ← read "entry" "entry.yu"
  let pureEntry ← read "entry-pure" "entry.yu"
  let good ← read "rowgood" "rowgood.yu"
  let hidden ← read "rowgood-my" "rowgood.yu"
  let other ← read "rowsecond" "rowsecond.yu"
  let cyclic ← read "rowsecond-k2" "rowsecond.yu"
  let itwo ← read "entry-both" "entry.yu"
  let rev ← read "entry-both-reversed" "entry.yu"
  let q := occ e
  let fs := [e,good]
  let some out := runRows fs q | throw (IO.userError "whole row roster")
  require "actual input: checked receipt and scoped shape agree on one original row head"
    (out.receipts.length == 1 && checkRows fs q out &&
      (scopedShape fs q).any (·.input == out.input))
  require "actual effect and pure seeds remain distinct, no synthetically swapped verdict"
    (out.input.argument.body == .operation "flip" "coin" &&
      (runRows [pureEntry,good] (occ pureEntry)).any (fun p =>
        p.input.argument.body == .pure && !checkRows fs q p))
  let uncovered := edit good "(relay 'effect)" "(relay 'a)"
  let mixed := [e,uncovered]
  require "previous shape erasure does lose the cross-kind same-spelling distinction"
    ((readInput mixed q).isSome && runShapeProbe mixed q == runShapeProbe fs q)
  require "new authored scope rejects that alias before projection, not as no-match"
    ((guardedInput mixed q).isNone && (runRows mixed q).isNone &&
      (scopedShape mixed q).isNone && (scopedShapeOutcome mixed q).isNone &&
      !checkRows mixed q out)
  let alpha := edit good "(relay 'effect)" "(relay 'e)"
  require "different binder scopes may reuse the declaration spelling"
    ((guardedInput [e,alpha] q).any (fun p =>
      p.argument.declaredBinder == "e" && p.loaded[0]?.any (·.head.binder == "e")))
  let privateFs := [e,hidden]
  require "loaded private row is still certified but not offered in visible roster"
    ((runRows privateFs q).any (fun x =>
      x.receipts.length == 1 && x.input.visible.isEmpty && checkRows privateFs q x) &&
      (match scopedShapeOutcome privateFs q with
       | some (.resolved (.role r _ _)) => r.election.isNone
       | _ => false))
  let altered := edit hidden "(relay 'effect)" "(relay 'a)"
  require "unsupported cross-kind alias is detected also in a loaded private row"
    ((guardedInput [e,altered] q).isNone)
  require "an unloaded alias with the same bytes is inert"
    (runRows (fs ++ [{altered with path := "untouched.yu"}]) q == some out &&
      scopedShapeOutcome (fs ++ [{altered with path := "untouched.yu"}]) q == scopedShapeOutcome fs q)
  for ent in [itwo,rev] do
    let xs := [ent, good, other]
    let qq := occ ent
    require ("two heads in written load order: " ++ reprStr (qq.row))
      ((runRows xs qq).any (fun p => p.receipts.length == 2 && p.input.visible.length == 2) &&
        (match scopedShapeOutcome xs qq with
         | some (.resolved (.role r _ _)) => r.election == some .ambiguous
         | _ => false))
    require ("K2 before ambiguity: " ++ reprStr (qq.row))
      (match scopedShapeOutcome [ent,good,cyclic] qq with
       | some (.resolved (.role r _ _)) => r.election == some .rejectedK2
       | _ => false)
  require "receipt covering *all* decoded heads rejects omission"
    (!checkRows [itwo,good,other] (occ itwo)
      ((runRows [itwo,good,other] (occ itwo)).map
         (fun r => {r with receipts := r.receipts.take 1}) |>.getD out))
  require "candidate keeper still runs before any composed row-witness reward"
    (match scopedShapeOutcome fs q with
    | some (.resolved (.role r _ _)) => match r.election with | some (.kept _) => true | _ => false
    | _ => false)
  let some selection := runAnchoredSelection fs q | throw (IO.userError "reattached selected head")
  require "projected keeper joins the one original visible row, never the synthetic header"
    (out.receipts == [selection.receipt] &&
      selection.trace.selected.any (fun s => s.path == "rowgood.yu" &&
        selection.receipt.head.headerSite.lo == s.lo &&
        selection.receipt.head.headerSite.hi <= s.hi))
  require "private head cannot be returned by replaying the public selection coordinates"
    ((runRows privateFs q).any (fun x => (selectedOriginal x.input selection.trace).isNone) &&
      (runAnchoredSelection privateFs q).isNone)
  let retag := selection.trace.selected.map (fun s => {s with path := "entry.yu"})
  require "retagging the selected path is rejected"
    ((selectedOriginal out.input {selection.trace with selected := retag}).isNone)
  let shift := selection.trace.selected.map (fun s => {s with lo := s.lo+1})
  require "one-byte header shift does not rejoin the selected implementation"
    ((selectedOriginal out.input {selection.trace with selected := shift}).isNone)
  require "seating ambiguity does not fabricate a selected original row"
    ((runAnchoredSelection [itwo,good,other] (occ itwo)).isNone &&
      (runAnchoredSelection [itwo,good,cyclic] (occ itwo)).isNone)
  let marker := edit good "既定" "rowcarrierprojection"
  let bytes := ((textOf marker).trimAsciiEnd.toString ++ "\n\nmy rowcarrierprojection = true\n").toUTF8
  let changed := {marker with bytes := bytes}
  require "marker collision is distinct from source ingress and semantic election"
    ((guardedInput [e,changed] q).isSome && (scopedShape [e,changed] q).isNone)
  let some ports := runCheckedPorts fs q | throw (IO.userError "computed left port cross-read")
  require "actual ordinary receiver and head are re-read at the selected physical pair"
    (ports.selection == selection && ports.ports.demandLeft.pattern == selection.receipt.head.head.first &&
      ports.selection.trace.arguments == [receiverWindow out.input.argument,out.input.argument.argumentSite] &&
      ports.ports.right.shape == .nominal probeMarker &&
      ports.source.consumer.first == out.input.argument.call.receiver)
  require "cross-read is not a fake keeper for private, ambiguous, or K2 cases"
    ((runCheckedPorts privateFs q).isNone &&
      (runCheckedPorts [itwo,good,other] (occ itwo)).isNone &&
      (runCheckedPorts [itwo,good,cyclic] (occ itwo)).isNone)
  let some mixedWire := runMixedWire fs q | throw (IO.userError "original mixed wire")
  require "mixed output has three first-position ordinary edges and no synthetic position"
    (mixedWire.valueEdges.length == 3 &&
      mixedWire.valueEdges.all (fun x => x.position == 0) &&
      mixedWire.firstActual == receiverWindow out.input.argument &&
      mixedWire.firstDemand == headFirstWindow selection.receipt.head)
  require "mixed output keeps exact tagged original covariance and identity flows"
    (mixedWire.rowEdges == rosterFlows out.input &&
      mixedWire.rowEdges.contains
        (.argument out.input.argument.argumentSite,.head selection.receipt.head.headerSite) &&
      !mixedWire.rowEdges.contains
        (.head selection.receipt.head.headerSite,.argument out.input.argument.argumentSite) &&
      mixedWire.rowEdges.contains
        (.head selection.receipt.head.headerSite,.binder selection.receipt.head.binderSite) &&
      mixedWire.rowEdges.contains
        (.binder selection.receipt.head.binderSite,.head selection.receipt.head.headerSite))
  let keptOne := edit good "(relay 'effect)" "'generic"
  let some ordinary := scopedShapeOutcome [e,keptOne] q | throw (IO.userError "ordinary control")
  require "an ordinary second-position binder can keep the shape probe but is not an original row keeper"
    (match ordinary with
     | .resolved (.role r _ _) => (match r.election with | some (.kept _) => true | _ => false) &&
         (runRows [e,keptOne] q).any (fun old => old.receipts.isEmpty) &&
         (runMixedWire [e,keptOne] q).isNone
     | _ => false)
  require "original bytes alone elect the same fixture keeper without consulting the shape probe"
    ((runPlainElection fs q).any (fun p =>
      p.input == out.input && p.election == .kept selection.receipt.head))
  require "original pure row keeps, private row is an explicit no-match"
    ((runPlainElection [pureEntry,good] (occ pureEntry)).any (fun p =>
      p.input.argument.body == .pure && p.election == .kept selection.receipt.head) &&
      (runPlainElection privateFs q).any (fun p => p.election == .noMatch))
  require "original roster gives ambiguity and K2 before it in both original child orders"
    ([itwo,rev].all (fun ent =>
      (runPlainElection [ent,good,other] (occ ent)).any (fun p => p.election == .ambiguous) &&
      (runPlainElection [ent,good,cyclic] (occ ent)).any (fun p => p.election == .rejectedK2)))
  require "ordinary second binder is out of this original scope, not original no-match"
    ((runPlainElection [e,keptOne] q).isNone)
  let some checked := runDirect fs q | throw (IO.userError "strict direct original output")
  let some directWire := checked.wire | throw (IO.userError "direct mixed wire absent")
  require "direct original branch emits same ordinary slice and exact covariance with literal dictionary"
    (checked.scope.election == .kept selection.receipt.head &&
      directWire.head == selection.receipt.head &&
      directWire.method.body == "行・一" &&
      directWire.method.bodyWindow.path == "rowgood.yu" &&
      directWire.receipt == mixedWire.selection.receipt &&
      directWire.firstEdges == mixedWire.valueEdges && directWire.downstreamRows == mixedWire.rowEdges)
  require "no-match, ambiguous, and K2 never manufacture a direct dictionary"
    ((runDirect privateFs q).any (fun p => p.scope.election == .noMatch && p.wire.isNone) &&
      (runDirect [itwo,good,other] (occ itwo)).any (fun p => p.scope.election == .ambiguous && p.wire.isNone) &&
      (runDirect [itwo,good,cyclic] (occ itwo)).any (fun p => p.scope.election == .rejectedK2 && p.wire.isNone))
  let stepped := edit good "行・一" "行・補"
  require "literal body mutations change the direct wire without changing the visible head"
    ((runDirect [e,stepped] q).any (fun p =>
      p.scope.election == checked.scope.election &&
      p.wire.any (fun w => w.method.body == "行・補" && w.method != directWire.method)))
  let wrongName := edit good "our x.view" "our x.other"
  require "a loaded private bad method is not disguised as a no-match"
    ((runDirect [e, edit wrongName "our impl" "my impl"] q).isNone)
