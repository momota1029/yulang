import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def acceptsFlow (seed : List String) (x : RowKey × RowKey) : Bool :=
  let active := fun k s => seed.contains s || match k with
    | RowKey.head _ | RowKey.binder _ => s == "Q"
    | _ => false
  (["E","Q"].all fun l => !active x.1 l || active x.2 l)

private def works (a h : OriginalFile) (want : List String) : Bool :=
  (runFinalView655 [a,h] (q a)).any fun v =>
    match v.ruling, v.generatedDictionary with
    | .delayed r, some d =>
      let p := r.source.inputs.source
      let flip := (RowKey.head d.tape.selected.head.headerSite,
        RowKey.argument p.argument.argumentSite)
      checkFinalView655 [a,h] (q a) v &&
        p.argument.body.lower == want &&
        p.loaded.any (fun h => h == d.tape.selected.head) &&
        d.rowEdges.all (acceptsFlow want) &&
        !(flip :: d.rowEdges).all (acceptsFlow want)
    | _, _ => false

def main (xs : List String) : IO Unit := do
  let root := xs.head?.getD "notes/design/i134-c655/fixtures"
  let a : OriginalFile := ⟨"e.yu",← IO.FS.readBinFile (root++"/delay-entry.yu")⟩
  let h : OriginalFile := ⟨"h.yu",← IO.FS.readBinFile (root++"/delay-child.yu")⟩
  let ae := {a with bytes := ((txt a).replace "act E:" "act Q:\n    our o: () -> bool\n\nact E:").toUTF8}
  require "original nonempty seed allows extra declared Q only at covariant role head"
    (works ae h ["E"])
  let ap := {ae with bytes := ((txt ae).replace "my f () = E::o()" "my f () = true").toUTF8}
  require "same original selected head stays strictly covariant for the empty seed"
    (works ap h [])
