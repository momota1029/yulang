import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Dictionary654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

private def require (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def textOf (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""

private def edit (f : OriginalFile) (a b : String) : OriginalFile :=
  {f with bytes := ((textOf f).replace a b).toUTF8}

private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((textOf f).splitOn "\n\n").length⟩

def main (args : List String) : IO Unit := do
  let rd (dir name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩
  let (old,dir) := (args[0]!,args[1]!)
  let e ← rd old "entry" "entry.yu"
  let hit ← rd dir "where-hit" "rowgood.yu"
  let fail ← rd dir "where-no-output" "rowgood.yu"
  let k2 ← rd dir "where-k2" "rowgood.yu"
  let fs := [e,hit]
  let some result := runCombined fs (q e) | throw (IO.userError "combined")
  let .elected election := result.report | throw (IO.userError "keep")
  let some dict := result.dictionary | throw (IO.userError "actual original where ground dictionary")
  let [child] := dict.clauses | throw (IO.userError "one original where")
  require "keeper materializes literal method and genuine original unary where dictionary"
    (checkCombined fs (q e) result && dict.member.value == "行・原本" &&
      !dict.member.fromDefault && child.request.expect == "rose" &&
      child.child.body.text == "明示左" &&
      child.typeAt.path == e.path && child.bodyAt.path == e.path &&
      e.bytes.extract child.typeAt.lo child.typeAt.hi == "rose".toUTF8 &&
      e.bytes.extract child.bodyAt.lo child.bodyAt.hi == "\"明示左\"".toUTF8)
  require "retained row capture is still positive with exact left/row positions"
    (dict.row.kind == .row && dict.row.polarity == .positive &&
      dict.row.argument.body.lower == ["flip"] && dict.valueEdges.length == 3 &&
      dict.valueEdges.all (·.position == 0) &&
      dict.actualPort.path == e.path && dict.demandPort.path == hit.path &&
      hit.bytes.extract dict.demandPort.lo dict.demandPort.hi == "({n: 'a})".toUTF8)
  require "wrong associated output leaves the election unchanged and no dictionary is fabricated"
    (match runCombined [e,fail] (q e) with
     | some r => match r.report with
       | .elected s => s.decision == election.decision && r.dictionary.isNone
       | _ => false
     | _ => false)
  require "proper K2 produces no dictionary before related output reduction"
    (match runCombined [e,k2] (q e) with
     | some r => match r.report with
       | .elected s => s.decision == .rejectedK2 && r.dictionary.isNone
       | _ => false
     | _ => false)
  let right := edit hit "LeftLabel(seed, out = rose)" "RightLabel(seed, note = azure)"
  require "unary child default body preserves its original role window"
    ((runCombined [e,right] (q e)).any (fun r =>
      r.dictionary.any (fun w => w.clauses.any (fun c =>
        c.child.body.text == "既定右" && c.child.body.origin.isDefault &&
        e.bytes.extract c.bodyAt.lo c.bodyAt.hi == "\"既定右\"".toUTF8))))
  let baseDefault := edit e "role Visit 'x 'y:\n    our x.view: 'y -> str"
    "role Visit 'x 'y:\n    our x.view: 'y -> str\n    our x.view y = \"元の既定\""
  let absent := edit hit "our x.view y = \"行・原本\"" "my view = \"子 helper\""
  require "parent default literal is from original role and helper is not the implementation"
    ((runCombined [baseDefault,absent] (q baseDefault)).any (fun r =>
      r.dictionary.any (fun w => w.member.fromDefault && w.member.value == "元の既定" &&
        w.member.bodyAt.path == baseDefault.path &&
        baseDefault.bytes.extract w.member.bodyAt.lo w.member.bodyAt.hi == "\"元の既定\"".toUTF8)))
  let wrongWindow := {dict.member with bodyAt := {dict.member.bodyAt with path := e.path}}
  require "checker rejects a forged original dictionary body window"
    (!checkCombined fs (q e) {result with dictionary := some {dict with member := wrongWindow}})
  let lostEdges := {dict with rowEdges := dict.rowEdges.take (dict.rowEdges.length-1)}
  require "checker rejects deletion of the original one-way row edge"
    (!checkCombined fs (q e) {result with dictionary := some lostEdges})
  let bad := edit hit "our x.view" "our x.other"
  require "static diagnostic packets cannot be submitted with a dictionary"
    (match runCombined [e,bad] (q e) with
     | some r => match r.report with
       | .staticRejected _ => r.dictionary.isNone &&
           !checkCombined [e,bad] (q e) {r with dictionary := some dict}
       | _ => false
     | _ => false)
