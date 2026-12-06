import BoundObserver662

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662

private def read (dir name path : String) : IO OriginalFile :=
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def pass (msg : String) (x : Bool) : IO Unit := do
  unless x do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

def main (args : List String) : IO Unit := do
  let [fixtures] := args | throw (IO.userError "expected exact C661 fixture directory")
  let first ← read fixtures "entry" "entry.yu"
  let winner ← read fixtures "winner" "winner.yu"
  let spare ← read fixtures "1-my-extra" "spare.yu"
  let orig (f : OriginalFile) := [f,winner,spare]
  let q : OriginalOccurrence := ⟨first.path,21⟩
  let some text := String.fromUTF8? first.bytes |
    throw (IO.userError "original archive must be UTF-8")
  let second : OriginalFile :=
    ⟨first.path,(text.replace "}).render (" "}).tender (").toUTF8⟩
  let some e := predict662 (orig first) q |
    throw (IO.userError "original did not give an independent window")
  let some (.staticRejected ds) := runSealed662 (orig first) q |
    throw (IO.userError "original did not yield the static packet")
  pass "same-sized changed method spelling produces the same three byte windows"
    (first.bytes.size == second.bytes.size && first.bytes != second.bytes &&
      decide (predict662 (orig second) q = some e))
  let vs := e.spans
  let obs : Projection662 := ⟨[⟨71,e.original.lo,
    [.branch .chain ⟨vs.recv.lo,vs.arg.hi⟩ [
      .branch .parens vs.recv [],
      .branch .field vs.field [],
      .branch .mlargument vs.arg [.branch .chain vs.arg [.branch .parens vs.arg []]]]]⟩],some []⟩
  let observe : ObserverProducer662 := fun f =>
    if f.path == first.path && f.bytes == first.bytes then some obs else none
  pass "unbound toy payload can agree with either set of coordinates"
    (combinedAudit662 (orig first) q ds obs.bindings obs.recoveries &&
     combinedAudit662 (orig second) q ds obs.bindings obs.recoveries)
  pass "bound checker requests exact original bytes, cannot borrow same-window payload"
    (boundAudit662 observe (orig first) q ds && !boundAudit662 observe (orig second) q ds)
  pass "bound checker fails closed on projection error or duplicate original path"
    (!boundAudit662 (fun _ => none) (orig first) q ds &&
      !boundAudit662 observe (orig first ++ [second]) q ds &&
      !boundAudit662 (fun _ => some { obs with recoveries := none }) (orig first) q ds)
