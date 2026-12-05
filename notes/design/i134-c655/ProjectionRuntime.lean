import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ProjectionWindow655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def readSite (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == t.toUTF8

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let e ← rd "field" "e.yu"
  let h ← rd "child" "h.yu"
  let fs := [e,h]
  let some out := runFinalView655 fs (q e) | throw (IO.userError "unknown upper")
  let some p := retainedUpperOf655 out | throw (IO.userError "producer")
  let some w := readProjectionWindow655 fs p | throw (IO.userError "projection")
  require "upper release points to exact original second associated RHS"
    (checkFinalProjection655 fs (q e) out w && p.projection.outputOrdinal == 1 &&
      readSite e w.rhs "list 'a::a" && w.declaration.text.startsWith "impl P (list 'a):")
  require "the earlier nominal output cannot be substituted for the retained projection ordinal"
    ((readProjectionWindow655 fs {p with projection := {p.projection with outputOrdinal := 0}}).isNone)
  require "replacing a projection's file path is not attested even when the rest of the producer is untouched"
    (!checkFinalProjection655 fs (q e) out {w with rhs := {w.rhs with path := "h.yu"}})
  let inserted := "role New 'x:\n    our x.noop: () -> str\n    our x.noop u = \"追加😀\"\n\n"
  let moved := {e with bytes := ((txt e).replace "impl P (list 'a):" (inserted ++ "impl P (list 'a):")).toUTF8}
  require "UTF-8 insertion before the declaration moves its original byte window exactly"
    ((runFinalView655 [moved,h] (q moved)).any fun v =>
      (retainedUpperOf655 v).any fun a =>
        (readProjectionWindow655 [moved,h] a).any fun x =>
          checkFinalProjection655 [moved,h] (q moved) v x &&
          x.rhs.lo == w.rhs.lo+inserted.utf8ByteSize && readSite moved x.rhs "list 'a::a")
  let col ← rd "collision" "e.yu"
  require "upper collision preserves projection evidence without needing a consumer wire"
    ((runFinalView655 [col,h] (q col)).any fun v =>
      (retainedUpperOf655 v).any fun p =>
        (readProjectionWindow655 [col,h] p).any fun a =>
          checkFinalProjection655 [col,h] (q col) v a &&
          match v.ruling with | .prior old => old.retained.wire.isNone | _ => false)
