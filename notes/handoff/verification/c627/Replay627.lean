import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Controls627

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121.Fixtures

def require627 (name : String) (works : Bool) : IO Unit := do
  if !works then throw (IO.userError name)
  IO.println ("PASS " ++ name)

def main (args : List String) : IO Unit := do
  let [fileLabel,fileKeep] := args | throw (IO.userError "usage: lean --run Replay627.lean LABEL.yu KEEP.yu")
  let lb ← IO.FS.readBinFile fileLabel
  let kb ← IO.FS.readBinFile fileKeep
  require627 "exact-1138-byte-label" (lb.data == labelBytes.data && lb.size == 1138)
  require627 "exact-1137-byte-keep" (kb.data == keepBytes.data && kb.size == 1137)
  require627 "actual-label-K2" (checkOriginal lb 19 claimLabel labelWire)
  require627 "actual-keep-selected" (checkOriginal kb 19 claimKeep keepWire)
  require627 "leaf-field-site" ((lb.extract labelWire.graph.fieldSite.lo labelWire.graph.fieldSite.hi).data ==
    ("next".toUTF8).data)
  require627 "recursive-body-application-site"
    ((lb.extract labelWire.graph.recCallSite.lo labelWire.graph.recCallSite.hi).data == ("loop n".toUTF8).data)
  require627 "real-release-use-site" ((lb.extract labelWire.read.grant.useSite.lo labelWire.read.grant.useSite.hi).data ==
    ("prepared".toUTF8).data)
  require627 "raw-app-edge-and-solved-return"
    (decide (labelWire.graph.rawIntervals = [(69,68),(68,79),(79,68)] ∧
      labelWire.graph.edges = [listEdge label,returnEdge label] ∧
      labelWire.returns = [actualReturn] ∧ keepWire.returns = []))
  let mismatch := (labelText.replace "loop(n: rose)" "loop(n: azure)").toUTF8
  require627 "mismatched-annotation-still-decodes" (decodeDocument mismatch).isSome
  require627 "mismatched-annotation-cannot-release" ((decodeDocument mismatch >>= fun f => realize f 19).isNone)
  let wrongName := (labelText.replace "[loop prepared]" "[loop other]").toUTF8
  require627 "wrong-binding-still-decodes" (decodeDocument wrongName).isSome
  require627 "wrong-binding-cannot-read-release" ((decodeDocument wrongName >>= fun f => realize f 19).isNone)
  let renamed := (labelText.replace "loop" "recur" |>.replace "next:" "tail:").toUTF8
  let some (_,wire) := (decodeDocument renamed >>= fun f => realize f 19)
    | throw (IO.userError "renamed source did not lower")
  require627 "renamed-actual-field-certificate" (wire.graph.field == Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.labelKey "tail" &&
    wire.returns.length == 1 && wire.graph.field != labelWire.graph.field)
  let otherRole : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.Role :=
    ⟨"Other",none,"label","str"⟩
  let otherImpl : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.Imp :=
    ⟨"Other",.listVar "a",[],none,"label",.string "other"⟩
  let ambiguousText := ({label with decls := label.decls ++ [.role otherRole,.impl otherImpl]} : Document).emit
  let some ambiguous := decodeDocument ambiguousText.toUTF8
    | throw (IO.userError "K2-versus-ambiguity source did not decode")
  let some (ramb,wamb) := realize ambiguous ambiguous.consumerRow
    | throw (IO.userError "K2-versus-ambiguity source did not make a report")
  require627 "K2-before-candidate-ambiguity" ((Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.selected
    wamb.candidateTape).isNone && decide (ramb.outcome = .rejectedK2) && wamb.returns.length == 1)
  let mutated : List (String × Wire) :=
    [("forged-non-graph-edge",{labelWire with returns :=
        [{actualReturn with path := [{returnEdge label with target := 69}]}]}),
     ("empty-return",{labelWire with returns := [{actualReturn with path := []}]}),
     ("actual-edge-wrong-root",{labelWire with returns :=
        [{actualReturn with point := rootPoint label labelSeat labelList}]}),
     ("wrong-ordinal",{labelWire with returns :=
        [{actualReturn with point := {actualReturn.point with place := .child 1}}]}),
     ("stale-graph-return",{labelWire with returns := [{actualReturn with round := 0}]}),
     ("wrong-owner",{labelWire with returns := [{actualReturn with graphOwner := 18}]}),
     ("wrong-issuer",{labelWire with returns := [{actualReturn with issuer := ⟨18,14⟩}]}),
     ("substituted-write-address",{labelWire with read :=
        {labelWire.read with grant := {labelWire.read.grant with address := 0}}}),
     ("directed-bound",{labelWire with read :=
        {labelWire.read with equality := {labelWire.read.equality with kind := .lower}}}),
     ("stale-grant",{labelWire with read :=
        {labelWire.read with grant := {labelWire.read.grant with phase := 0}}}),
     ("forged-completion",{labelWire with release := {labelWire.release with complete := false}}),
     ("removed-fresh-graph",{labelWire with graph := {labelWire.graph with edges := []}})]
  for (name,w) in mutated do
    require627 name (!checkOriginal lb 19 claimLabel w)
  require627 "K2-forged-kept-report" (!checkOriginal lb 19
    {claimLabel with outcome := .kept 14} labelWire)
  require627 "capture-forged-inspection" (!checkOriginal kb 19 claimKeep {keepWire with returns := [actualReturn]})
  IO.println (repr (labelWire.release.writes,labelWire.read.grant,labelWire.graph.rawIntervals,labelWire.graph.edges,labelWire.returns))
