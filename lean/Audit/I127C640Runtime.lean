import Audit.I127C640Fixtures

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 14000

private def expect640 (caption : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ caption) else throw (IO.userError ("FAIL " ++ caption))

private def load640 (name : String) : IO (ByteArray × Source2 × Report635 × Wire635) := do
  let bytes ← IO.FS.readBinFile ("../notes/design/i126-c635/fixtures/" ++ name ++ ".yu")
  let some f := decodeTrial bytes | throw (IO.userError (name ++ " decoder rejected"))
  let some (c,w) := run635 f f.consumerRow | throw (IO.userError (name ++ " run rejected"))
  expect640 (name ++ " complete report/wire matches exact independent fixture bytes")
    (decide (f.emit.toUTF8 = bytes) && check635 bytes f.consumerRow c w)
  return (bytes,f,c,w)

def main : IO Unit := do
  let (nb,nf,nc,nw) ← load640 "nested-original"
  let (db,df,dc,dw) ← load640 "direct-right-recursive-endpoint"
  let (sb,sf,sc,sw) ← load640 "only-arguments-swapped"
  expect640 "both fixture files agree with the ASTs in the repaired-B theorems"
    (decide (Nested631.file.emit.toUTF8 = nb) && decide (directRight635.emit.toUTF8 = db))
  let some nested := recoverPhysical635 nf nw 12 | throw (IO.userError "missing nested packet")
  let some direct := recoverPhysical635 df dw 12 | throw (IO.userError "missing direct packet")
  expect640 "accepted original nested fixture still elects row 12, with original phase"
    (nc.election == some (.kept 12) && nw.projectionPhase == some none)
  expect640 "actual physical orders differ, with both demand positions still literal"
    ((nested.slot .actual 0).val == 0 && (nested.slot .actual 1).val == 1 &&
      (direct.slot .actual 0).val == 1 && (direct.slot .actual 1).val == 0 &&
      direct.demandLeft.position == 0 && direct.demandRight.position == 1)
  expect640 "original physical layouts differ in the real ordinary solver inputs"
    (reprStr (compileInputs (physicalEdges635 nested)) !=
      reprStr (compileInputs (physicalEdges635 direct)))
  expect640 "direct right K2 rejects a forged keep and a forged ambiguity"
    (dc.election == some .rejectedK2 &&
      !check635 db df.consumerRow {dc with election := some (.kept 12)} dw &&
      !check635 db df.consumerRow {dc with election := some .ambiguous} dw)
  let bogusDemand := dw.visits.map fun s => {s with visits := s.visits.map fun v =>
      {v with headSite := v.argSite}}
  let bogusEndpoint := nw.visits.map fun s => {s with visits := s.visits.map fun v =>
      {v with endpoint := v.endpoint + 1}}
  expect640 "misassigned demand span is rejected by byte checker and packet recovery"
    ((recoverPhysical635 df {dw with visits := bogusDemand} 12).isNone &&
      !check635 db df.consumerRow dc {dw with visits := bogusDemand})
  expect640 "misassigned actual endpoint is rejected by byte checker and packet recovery"
    ((recoverPhysical635 nf {nw with visits := bogusEndpoint} 12).isNone &&
      !check635 nb nf.consumerRow nc {nw with visits := bogusEndpoint})
  expect640 "cross-fixture borrowed wires reject in both directions"
    (!check635 nb nf.consumerRow nc dw && !check635 db df.consumerRow dc nw)
  expect640 "swapped-argument no-match has no graph and cannot borrow an accepted report"
    (sc.election == none && (recoverPhysical635 sf sw 12).isNone &&
      (recoverPhysical635 sf sw 13).isNone && !check635 sb sf.consumerRow nc nw)
