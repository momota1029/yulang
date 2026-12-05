import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalValue654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence := ⟨f.path,((textOf f).splitOn "\n\n").length⟩
private def slice (f : OriginalFile) (s : FileSite) : ByteArray := f.bytes.extract s.lo s.hi

def main (args : List String) : IO Unit := do
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let (old,dir) := (args[0]!,args[1]!)
  let e ← rd old "entry" "entry.yu"
  let hit ← rd dir "where-hit" "rowgood.yu"
  let fail ← rd dir "where-no-output" "rowgood.yu"
  let fs := [e,hit]
  let some o := observeOriginal fs (q e) | throw (IO.userError "observation")
  let some (.string w) := o.result.ready | throw (IO.userError "literal dictionary")
  let d := ReadyWhereDict654.string w
  let ws := observedValueFlows o
  let [edge,copy,bind] := ws | throw (IO.userError "exact ordered first-position slots")
  require "both value endpoints survive as physical source keys"
    (checkValueWitnesses fs (q e) o ws && edge.fromKey.site.path == e.path &&
      edge.intoKey.site.path == hit.path && slice e edge.fromKey.site == "{n: loop prepared}".toUTF8 &&
        slice hit edge.intoKey.site == "({n: 'a})".toUTF8)
  require "physical identity constraints are kept separate at each source site"
    (copy.fromKey.role == .actual && copy.intoKey.role == .actualAnchor &&
      copy.fromKey.site == copy.intoKey.site && bind.fromKey.role == .demand &&
      bind.intoKey.role == .demandAnchor && bind.fromKey.site == bind.intoKey.site &&
      (ws.map (eraseValueFlow d.valuePair)) == d.valueProblem)
  let falseKey := {edge.intoKey with site := {edge.intoKey.site with path := "copied.yu"}}
  let twin := {edge with intoKey := falseKey}
  require "forged identical-looking head origin erased by old graph is rejected by witness checker"
    (eraseValueFlow d.valuePair twin == eraseValueFlow d.valuePair edge &&
      !checkValueWitnesses fs (q e) o [twin,copy,bind])
  let swapped := {edge with fromKey := edge.intoKey,intoKey := edge.fromKey}
  require "swapped roles, order, or omitted equality cannot attest the original witness"
    (!checkValueWitnesses fs (q e) o [swapped,copy,bind] &&
      !checkValueWitnesses fs (q e) o [copy,edge,bind] &&
      !checkValueWitnesses fs (q e) o [edge,bind])
  let some rejected := observeOriginal [e,fail] (q e) | throw (IO.userError "no dictionary")
  require "typed result without a ready dictionary rejects a fabricated ordinary wire"
    (rejected.result.ready.isNone && checkValueWitnesses [e,fail] (q e) rejected [] &&
      !checkValueWitnesses [e,fail] (q e) rejected ws)
  let n ← rd dir "where-nominal" "rowgood.yu"
  let ne := {e with bytes := ((textOf e).replace "role Visit 'x 'y:\n    our x.view: 'y -> str"
    "role Visit 'x 'y:\n    type out\n    our x.view: 'y -> out").toUTF8}
  let some nominal := observeOriginal [ne,n] (q ne) | throw (IO.userError "nominal observation")
  let some (.nominal nw) := nominal.result.ready | throw (IO.userError "nominal dictionary")
  require "original nominal dictionary has the same three physical value relations"
    ((observedValueFlows nominal).length == 3 &&
      checkValueWitnesses [ne,n] (q ne) nominal (observedValueFlows nominal) &&
      ((observedValueFlows nominal).map (eraseValueFlow (.mk nw.actualPort nw.demandPort))) == nw.valueEdges)
  let ce ← rd dir "compact-entry" "e.yu"
  let ch ← rd dir "compact-child" "h.yu"
  let some compact := observeOriginal [ce,ch] (q ce) | throw (IO.userError "compact fixture")
  require "short independent original bundle has a typed keeper and exact value/row witness"
    (checkValueWitnesses [ce,ch] (q ce) compact (observedValueFlows compact) && compact.release.isSome &&
      (match compact.result.judgment,compact.result.ready with
      | .elected c,some (.string b) =>
        c.inputs.source.argument.body.lower == ["E"] && b.member.value == "完" &&
          b.rowEdges.length == 6 && b.demandPort.path == ch.path
      | _,_ => false))
