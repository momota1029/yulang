import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

private def preserved : List (String × ByteArray) := [
  ("cross-structural-nominal-tie.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/cross-structural-nominal-tie.yu").toUTF8),
  ("head-arity-mismatch.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/head-arity-mismatch.yu").toUTF8),
  ("other-position-mismatch-first.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/other-position-mismatch-first.yu").toUTF8),
  ("other-position-mismatch-last.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/other-position-mismatch-last.yu").toUTF8),
  ("output-is-not-input.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/output-is-not-input.yu").toUTF8),
  ("output-only-used-as-input.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/output-only-used-as-input.yu").toUTF8),
  ("paterson-count.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/paterson-count.yu").toUTF8),
  ("paterson-size.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/paterson-size.yu").toUTF8),
  ("second-distinguishes.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/second-distinguishes.yu").toUTF8),
  ("second-position-k2.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/second-position-k2.yu").toUTF8),
  ("swapped-head.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/swapped-head.yu").toUTF8),
  ("two-input-where-k2.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/two-input-where-k2.yu").toUTF8)]
private def newlyRead : ByteArray :=
  (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8

private def actual (f : Option Source2) : Option (NewReport × MultiWire) :=
  f >>= fun s => runMulti s s.consumerRow

private def requireCheck (label : String) (p : Bool) : IO Unit :=
  if p then IO.println ("PASS " ++ label) else throw (IO.userError ("FAIL " ++ label))

def main : IO Unit := do
  let recovered := decodeTrial newlyRead
  requireCheck "trial-reads-authored-nested-original-exactly" (recovered == some Nested631.file)
  requireCheck "old-run-with-trial-nested-file-keeps-row-12"
    ((actual recovered).map (·.1.outcome) == some (.kept 12))
  let w := "    where Probe(({n: ({m: 'a})}), rose)"
  requireCheck "trial-reads-nested-where-input"
    (parseWhereTrial w == some ⟨"Probe",[.record "n" (.record "m" (.var "a")),.nominal "rose"],none⟩)
  requireCheck "frozen-where-input-repeats-the-pattern-loss" (parseWhere2 w).isNone
  for (name,bytes) in preserved do
    let before := decode2 bytes
    let after := decodeTrial bytes
    requireCheck ("old-fixture-decode-and-wire-preserved " ++ name)
      ((before == after) && decide (actual before = actual after))
