import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Strict653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

private def require (s : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ s) else throw (IO.userError s)

private def finiteModels (g : List (RowKey × RowKey)) (x : RowKey → List String) : Bool :=
  g.all (fun (a,b) => (x a).all (x b).contains)

def main (args : List String) : IO Unit := do
  let here := args.head!
  let bytes ← IO.FS.readBinFile (here ++ "/entry.yu")
  let entry : OriginalFile := ⟨"entry.yu",bytes⟩
  let child : OriginalFile := ⟨"rowgood.yu", ← IO.FS.readBinFile (here ++ "/rowgood.yu")⟩
  let blocks := (((String.fromUTF8? bytes).getD "").splitOn "\n\n").length
  let some t := runTypedPlain [entry,child] ⟨entry.path,blocks⟩ |
    throw (IO.userError "no typed selector")
  let some w := t.original.wire | throw (IO.userError "no kept wire")
  let input := t.original.scope.input
  let seed := input.argument.body.lower
  let bigger : RowKey → List String := fun
    | .head _ | .binder _ => seed ++ ["extra"]
    | _ => seed
  let edge : RowKey × RowKey := (.argument input.argument.argumentSite,.head w.head.headerSite)
  require "typed original flip row admits strict head extension but not an invented converse"
    (seed == ["flip"] && finiteModels w.downstreamRows bigger &&
      !finiteModels ((edge.2,edge.1)::w.downstreamRows) bigger)
  let missing : RowKey → List String := fun
    | .head _ | .binder _ => []
    | _ => seed
  require "deleting original comparison admits a forbidden row while all identities still hold"
    (w.downstreamRows.contains edge && !finiteModels w.downstreamRows missing &&
      finiteModels (w.downstreamRows.filter (· != edge)) missing &&
      w.firstEdges.length == 3)
