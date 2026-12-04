import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiFirstFieldTrial631
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
set_option maxRecDepth 24000

def main : IO Unit := do
  let nested := Pat.record "n" (.record "m" (.var "a"))
  let flat := Pat.record "n" (.var "a")
  let bad := (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8
  let control := (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/second-distinguishes.yu").toUTF8
  let tests := [("frozen-source-lexical-nested-pattern",nested.lex),
    ("frozen-pattern-reader-rejects-nested",(parsePat nested.emit).isNone),
    ("frozen-pattern-reader-keeps-flat", parsePat flat.emit == some flat),
    ("frozen-file-reader-rejects-original-nested",(decode2 bad).isNone),
    ("frozen-file-reader-keeps-flat-original",(decode2 control).isSome),
    ("trial-pattern-reader-recovers-nested",readFirstFieldTrial nested.emit == some nested)]
  for (n,ok) in tests do
    if ok then IO.println ("PASS " ++ n) else throw (IO.userError ("FAIL " ++ n))
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

def main : IO Unit :=
  Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.main
