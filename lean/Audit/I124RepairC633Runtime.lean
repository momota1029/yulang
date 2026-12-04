import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepairProof633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedPremises631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairDuplicateControls633

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 14000

private def expect633 (caption : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ caption) else throw (IO.userError ("FAIL " ++ caption))

private def readAndCheck633 (bytes : ByteArray) : IO (Source2 × NewReport × MultiWire) := do
  let some src := decodeTrial bytes | throw (IO.userError "unexpected decode failure")
  let some (c,w) := runMultiStageTwoRepairI124 src src.consumerRow | throw (IO.userError "unexpected run failure")
  return (src,c,w)

def main : IO Unit := do
  let nested := (include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8
  expect633 "kernel theorem's authored nested AST emits the exact published original UTF-8"
    (decide (Nested631.file.emit.toUTF8 = nested))

  let duplicateNamed :=
    (include_str "../../notes/design/i124-c632/fixtures/duplicate-named-member.yu").toUTF8
  let duplicateProjected :=
    (include_str "../../notes/design/i124-c632/fixtures/duplicate-projected-member.yu").toUTF8
  expect633 "universal named-duplicate refutation uses the published original UTF-8"
    (decide ((MemberGap632.authored true true).emit.toUTF8 = duplicateNamed))
  expect633 "universal projected-duplicate refutation uses the published original UTF-8"
    (decide ((MemberGap632.authored true false).emit.toUTF8 = duplicateProjected))
  let cases : List (String × ByteArray × Result) := [
    ("second distinguishes",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/second-distinguishes.yu").toUTF8,.kept 12),
    ("structural/nominal tie",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/cross-structural-nominal-tie.yu").toUTF8,.ambiguous),
    ("second-position K2",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/second-position-k2.yu").toUTF8,.rejectedK2),
    ("where with two ordinary inputs K2",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/two-input-where-k2.yu").toUTF8,.rejectedK2),
    ("mismatch first row not K2",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/other-position-mismatch-first.yu").toUTF8,.kept 13),
    ("mismatch last row not K2",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/other-position-mismatch-last.yu").toUTF8,.kept 12),
    ("nested record",(include_str "../../notes/design/i124-c631/stage-two/multi-fixtures/nested-record-reader-gap.yu").toUTF8,.kept 12)]
  for (name,bytes,o) in cases do
    let (src,c,w) ← readAndCheck633 bytes
    expect633 (name ++ " makes the exact independent outcome and whole wire")
      (c.outcome == o && checkMultiStageTwoRepairI124 bytes src.consumerRow c w)
    expect633 (name ++ " rejects swapped real argument occurrences")
      (!checkMultiStageTwoRepairI124 bytes src.consumerRow c {w with inputs := w.inputs.reverse})
    expect633 (name ++ " rejects swapped ordered signed position equalities")
      (!checkMultiStageTwoRepairI124 bytes src.consumerRow c {w with positional := w.positional.reverse})
    expect633 (name ++ " rejects a different consumer occurrence")
      (!checkMultiStageTwoRepairI124 bytes (src.consumerRow + 1) c w)
    expect633 (name ++ " rejects bytes with a trailing extra space")
      (!checkMultiStageTwoRepairI124 (bytes ++ " ".toUTF8) src.consumerRow c w)
    let badVisits := w.visits.map fun s =>
      {s with visits := s.visits.map fun v => {v with position := v.position + 1}}
    expect633 (name ++ " rejects shifted visit position evidence")
      (!checkMultiStageTwoRepairI124 bytes src.consumerRow c {w with visits := badVisits})
    if o == .rejectedK2 then
      expect633 (name ++ " rejects a forged sole elected candidate")
        (!checkMultiStageTwoRepairI124 bytes src.consumerRow {c with outcome := .kept 12} w)
    if let some r := w.reserved then
      expect633 (name ++ " rejects a different written where ordinal")
        (!checkMultiStageTwoRepairI124 bytes src.consumerRow c {w with reserved := some {r with ordinal := r.ordinal+1}})
      expect633 (name ++ " rejects a different associated holder")
        (!checkMultiStageTwoRepairI124 bytes src.consumerRow c {w with reserved := some {r with holder := r.holder+1}})
