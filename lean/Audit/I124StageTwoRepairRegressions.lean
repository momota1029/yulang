import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepair

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 12000

def checkResult (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError ("FAIL " ++ label))

private def oldRun (b : ByteArray) : Option (NewReport × MultiWire) :=
  decode2 b >>= fun f => runMulti f f.consumerRow
private def newRun (b : ByteArray) : Option (NewReport × MultiWire) :=
  decodeTrial b >>= fun f => runMultiStageTwoRepairI124 f f.consumerRow

def main : IO Unit := do
  let controls : List (String × ByteArray) := [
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
  ("two-input-where-k2.yu",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/two-input-where-k2.yu").toUTF8)
  ]
  for (label,b) in controls do
    checkResult ("old wire unchanged " ++ label)
      (decide (oldRun b = newRun b))
  let nested := (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8
  let some orig := decodeTrial nested | throw (IO.userError "nested lexical read failed")
  let some (c,w) := newRun nested | throw (IO.userError "nested run failed")
  checkResult "nested reads, selects original row 12, and checks complete wire"
    ((decode2 nested).isNone && c.outcome == .kept 12 &&
      checkMultiStageTwoRepairI124 nested orig.consumerRow c w)
  let members := [
    (false,"unique-projection", (include_str "../../notes/design/i124-c632/fixtures/single-member-control.yu").toUTF8),
    (false,"unique-named", (include_str "../../notes/design/i124-c632/fixtures/unique-named-member.yu").toUTF8),
    (true,"duplicate-projection", (include_str "../../notes/design/i124-c632/fixtures/duplicate-projected-member.yu").toUTF8),
    (true,"duplicate-named", (include_str "../../notes/design/i124-c632/fixtures/duplicate-named-member.yu").toUTF8)]
  for (duplicate,label,b) in members do
    let old := oldRun b
    let new := newRun b
    let some (r,w) := old | throw (IO.userError ("old run failed " ++ label))
    let some f := decodeTrial b | throw (IO.userError ("new decoder failed " ++ label))
    checkResult (label ++ " preserves the reached K2 scan and enforces the written holder")
      (r.outcome == .rejectedK2 &&
        if duplicate then new.isNone && !checkMultiStageTwoRepairI124 b f.consumerRow r w
        else decide (new = old) && checkMultiStageTwoRepairI124 b f.consumerRow r w)
