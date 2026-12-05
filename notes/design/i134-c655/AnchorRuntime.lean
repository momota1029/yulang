import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ProducerAnchors655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def same (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == t.toUTF8
private def readAnchors (e h : OriginalFile) : Option (FinalView655 × ProducerAnchors655) := do
  let v ← runFinalView655 [e,h] (q e)
  let p ← retainedUpperOf655 v
  let a ← readProducerAnchors655 [e,h] (q e) p
  return (v,a)

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let e ← rd "field" "e.yu"
  let h ← rd "child" "h.yu"
  let some (v,a) := readAnchors e h | throw (IO.userError "missing anchors")
  require "both original producer sites have exactly the written source bytes"
    (checkFinalProducerAnchors655 [e,h] (q e) v a &&
      same e a.recursive "my j(k: e) = {n: j k}" && same e a.release "my a = [e::t].p ()")
  require "swapping release and recursive sites is rejected"
    (!checkFinalProducerAnchors655 [e,h] (q e) v ⟨a.release,a.recursive⟩)
  require "moving only the producer release to a different file is rejected"
    (!checkFinalProducerAnchors655 [e,h] (q e) v {a with release := {a.release with path := "h.yu"}})
  let insert := "role New 'x:\n    our x.noop: () -> str\n    our x.noop u = \"追加😀\"\n\n"
  let moved := {e with bytes := ((txt e).replace "impl P (list 'a):" (insert++"impl P (list 'a):")).toUTF8}
  require "both producer anchors move by the exact UTF-8 prefix width"
    ((readAnchors moved h).any fun (u,b) =>
      checkFinalProducerAnchors655 [moved,h] (q moved) u b &&
      b.recursive.lo == a.recursive.lo+insert.utf8ByteSize &&
      b.release.lo == a.release.lo+insert.utf8ByteSize)
  let col ← rd "collision" "e.yu"
  require "upper collision still uniquely has both producer source sites and no consumer wire"
    ((readAnchors col h).any fun (u,b) =>
      checkFinalProducerAnchors655 [col,h] (q col) u b &&
      same col b.recursive "my j(k: e) = {n: j k}" &&
      same col b.release "my a = [e::t].p ()" &&
      match u.ruling with | .prior out => out.retained.wire.isNone | _ => false)
