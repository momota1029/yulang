import FallbackRoster657
import FallbackObserved

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C657Fallback

private def root := include_str "fixtures/fallback-entry.yu"
private def childBytes := include_str "fixtures/fallback-child.yu"

private def bundle (e h : String) : List OriginalFile :=
  [⟨"e.yu",e.toUTF8⟩,⟨"h.yu",h.toUTF8⟩]

private def require (tag : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ tag) else throw (IO.userError tag)

def main : IO Unit := do
  require "real absent upper field, old observer none, auxiliary selects original visible head"
    ((runFinalView655 files q).isNone &&
      runClosedLiteralFallback657 files q == some (.kept rowHead))
  require "same child with only privacy changed: real no-match, not upper syntax failure"
    (runClosedLiteralFallback657 (bundle root (childBytes.replace "our impl" "my impl")) q ==
      some .noMatch)
  let publicChild := childBytes.replace "our impl" "pub impl"
  require "two physical captures are ambiguous in both literal file orders"
    (runClosedLiteralFallback657 (bundle root (childBytes ++ "\n" ++ publicChild)) q == some .ambiguous &&
      runClosedLiteralFallback657 (bundle root (publicChild ++ "\n" ++ childBytes)) q == some .ambiguous)
  let restoredField := root.replace "{w:" "{v:"
  require "when the requested field exists the auxiliary is closed"
    ((runClosedLiteralFallback657 (bundle restoredField childBytes) q).isNone &&
      (runPriority655 (bundle restoredField childBytes) q).isSome)
  let inspect := childBytes.replace "{w: 'a}" "{w: (list 'a)}"
  require "payload inspection is unsupported, not a claimed no-match"
    ((runClosedLiteralFallback657 (bundle root inspect) q).isNone)
  require "a non-consumer original occurrence does not activate the auxiliary"
    ((runClosedLiteralFallback657 files ⟨"e.yu",6⟩).isNone)
