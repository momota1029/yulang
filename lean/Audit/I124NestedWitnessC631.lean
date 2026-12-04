import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedPremises631

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631 (file)

def main : IO Unit := do
  let original := (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8
  let written := file.emit.toUTF8
  let tests := [("authored-proof-witness-bytes-equal-original-utf8",written == original),
    ("frozen-decoder-rejects-authored-proof-witness",(decode2 written).isNone)]
  for (n,ok) in tests do
    if ok then IO.println ("PASS " ++ n) else throw (IO.userError ("FAIL " ++ n))
