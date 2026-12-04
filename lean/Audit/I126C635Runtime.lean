import Audit.I126C635Fixtures
import Audit.I126C635DirectFixture

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 14000

private def expect635 (caption : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ caption) else throw (IO.userError ("FAIL " ++ caption))

private def replay635 (name : String) : IO (ByteArray × Source2 × Report635 × Wire635) := do
  let bytes ← IO.FS.readBinFile ("../notes/design/i126-c635/fixtures/" ++ name ++ ".yu")
  let some f := decodeTrial bytes | throw (IO.userError (name ++ " decoder rejected"))
  let some (c,w) := run635 f f.consumerRow | throw (IO.userError (name ++ " run rejected"))
  expect635 (name ++ " exact bytes/occurrence and complete report/wire")
    (decide (f.emit.toUTF8 = bytes) && check635 bytes f.consumerRow c w)
  expect635 (name ++ " refuses an altered occurrence") (!check635 bytes (f.consumerRow+1) c w)
  expect635 (name ++ " refuses reversed physical operands")
    (!check635 bytes f.consumerRow c {w with inputs := w.inputs.reverse})
  return (bytes,f,c,w)

def main : IO Unit := do
  let (nbytes,nf,nc,nw) ← replay635 "nested-original"
  expect635 "refutation fixture agrees with the proved raw written AST"
    (decide (Nested631.file.emit.toUTF8 = nbytes))
  expect635 "nested original elects row 12, preserves approved phase and report"
    (nc.election == some (.kept 12) && nw.projectionPhase == some none)
  let some nested := recoverPhysical635 nf nw 12 | throw (IO.userError "missing nested graph")
  expect635 "demand coordinates agree with actual head spans, not just a fixed order"
    (nw.visits.any fun s => s.owner == 12 && s.visits.map VisitReceipt.headSite ==
        [nested.demandLeft.bytes,nested.demandRight.bytes])
  let (sbytes,sf,sc,sw) ← replay635 "only-arguments-swapped"
  expect635 "the separate no-match authored witness emits exact file bytes"
    (decide (swappedOnly635.emit.toUTF8 = sbytes))
  expect635 "no-match is a report rather than failure, with no invented projection or graph"
    (sc.election == none && sw.projectionPhase == none &&
      (recoverPhysical635 sf sw 12).isNone && (recoverPhysical635 sf sw 13).isNone)
  expect635 "old checker does not report the no-match call"
    (runMultiStageTwoRepairI124 sf sf.consumerRow).isNone
  expect635 "no-match does not allow a forged winner or K2"
    (!check635 sbytes sf.consumerRow {sc with election := some (.kept 12)} sw &&
     !check635 sbytes sf.consumerRow {sc with election := some .rejectedK2} sw)

  let (dbytes,df,dc,dw) ← replay635 "direct-right-recursive-endpoint"
  expect635 "direct physical theorem uses exact literal candidate and rewritten recursive endpoint"
    (decide (directRight635.emit.toUTF8 = dbytes))
  let some direct := recoverPhysical635 df dw 12 | throw (IO.userError "missing direct right graph")
  expect635 "direct right endpoint is the original recursive node, ordered ahead of nominal left"
    (direct.right.actual == dw.freshGraph.actualItem && direct.right.actual < direct.left.actual &&
      (direct.slot .actual 0).val == 1 && (direct.slot .actual 1).val == 0)
  expect635 "the actual graph changes when the right written endpoint becomes the direct cycle"
    (reprStr (compileInputs (physicalEdges635 nested)) != reprStr (compileInputs (physicalEdges635 direct)))
  expect635 "direct-recursive site remains K2, not an ordinary election"
    (dc.election == some .rejectedK2)
  expect635 "regular solver incorporates the real compact physical equation layout"
    ((solveWrittenInputs (physicalEdges635 direct)).status == .inferred &&
      (allocation635 direct).length == 8)
  let badHead := dw.visits.map fun s =>
    {s with visits := s.visits.map fun v => {v with headSite := v.argSite}}
  let badEndpoint := dw.visits.map fun s =>
    {s with visits := s.visits.map fun v => {v with endpoint := v.endpoint + 1}}
  expect635 "head-span/argument-span interchange cannot recover a physical packet"
    ((recoverPhysical635 df {dw with visits := badHead} 12).isNone &&
      !check635 dbytes df.consumerRow dc {dw with visits := badHead})
  expect635 "altering actual endpoint cannot recover a physical packet"
    ((recoverPhysical635 df {dw with visits := badEndpoint} 12).isNone &&
      !check635 dbytes df.consumerRow dc {dw with visits := badEndpoint})

  let (_,_,hc,hw) ← replay635 "reached-holder"
  expect635 "actual reached two-input where preserves K2 and precise holder"
    (hc.election == some .rejectedK2 &&
      match hw.projectionPhase with
      | some (some hold) => hold.ordinal == 0 && hold.member == "out"
      | _ => false)
  let (nb,nf,nc,nw) ← replay635 "unreached-holder-with-winner"
  expect635 "unreached holder does not remove the distinct safe winner"
    (nc.election == some (.kept 14) && nw.projectionPhase == none)
  expect635 "unreached projected output cannot borrow a real committed phase"
    (!check635 nb nf.consumerRow nc {nw with projectionPhase := hw.projectionPhase})
  let (_,_,lc,lw) ← replay635 "unreached-holder-with-no-match"
  expect635 "unreached holder with no match is also reported"
    (lc.election == none && lw.projectionPhase == none)

  for f in ["second-distinguishes","cross-structural-nominal-tie","second-position-k2",
      "two-input-where-k2","other-position-mismatch-first","other-position-mismatch-last",
      "nested-record-reader-gap"] do
    let oldBytes ← IO.FS.readBinFile ("../notes/design/i124-c631/stage-two/multi-fixtures/" ++ f ++ ".yu")
    let some src := decodeTrial oldBytes | throw (IO.userError ("old decode " ++ f))
    let some (rc,rw) := runMultiStageTwoRepairI124 src src.consumerRow
      | throw (IO.userError ("old replay " ++ f))
    let some (newC,newW) := run635 src src.consumerRow | throw (IO.userError ("new replay " ++ f))
    expect635 (f ++ " preserves approved election, release, original visits, bodies and reservation")
      (newC.producer == rc.producer && newC.consumer == rc.consumer && newC.root == rc.root &&
        newC.election == some rc.outcome && newW.release == rw.release &&
        newW.argumentRead == rw.argumentRead && newW.freshGraph == rw.freshGraph &&
        newW.inputs == rw.inputs && newW.visits == rw.visits && newW.bodies == rw.bodies &&
        newW.projectionPhase == some rw.reserved)
