import BoundGuard663

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662

private def pass (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def load (d v p : String) : IO OriginalFile := do
  return ⟨p,← IO.FS.readBinFile (d ++ "/" ++ v ++ ".yu")⟩

private def node (e : Expected662) : I137Observer662.Binding :=
  let t := e.spans
  ⟨63,e.original.lo,[.branch .chain ⟨t.recv.lo,t.arg.hi⟩ [
    .branch .parens t.recv [],.branch .field t.field [],
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]⟩

-- This observer is an explicitly synthetic test boundary, not a Rust run.
def main (args : List String) : IO Unit := do
  let [older] := args | throw (IO.userError "expected fixture directory")
  let entry ← load older "entry" "entry.yu"
  let winner ← load older "winner" "winner.yu"
  let spare ← load older "1-my-extra" "spare.yu"
  let files := [entry,winner,spare]
  let q : OriginalOccurrence := ⟨entry.path,21⟩
  let some e := guardedPrediction663 files q | throw (IO.userError "no guarded prediction")
  let reader (f : OriginalFile) : Option Projection662 :=
    if f.path == entry.path && f.bytes == entry.bytes then some ⟨[node e],some []⟩ else none
  let readFailed (_ : OriginalFile) : Option Projection662 := none
  let projFailed (_ : OriginalFile) : Option Projection662 := some ⟨[node e],none⟩
  let badRecovery (_ : OriginalFile) : Option Projection662 :=
    some ⟨[node e],some [⟨none,⟨e.original.hi,e.original.hi⟩⟩]⟩
  let some (.staticRejected ds) := runGuarded663 files q | throw (IO.userError "no diagnostic")
  pass "synthetic source-bound observation returns original ordered diagnostics"
    (runBoundGuard663 reader files q == some ds)
  pass "reader or projection unavailability is not an empty recovery list"
    ((runBoundGuard663 readFailed files q).isNone && (runBoundGuard663 projFailed files q).isNone)
  pass "unknown-owner endpoint Missing still interferes" ((runBoundGuard663 badRecovery files q).isNone)
  let s := (String.fromUTF8? entry.bytes).getD ""
  let alt : OriginalFile := ⟨entry.path,(s.replace ").render (" ").tender (").toUTF8⟩
  let fs := [alt,winner,spare]
  let some e' := guardedPrediction663 fs q | throw (IO.userError "renamed field does not reach local guard")
  pass "byte-equal-length spelling cannot reuse original reader output"
    (e'.spans == e.spans && (runBoundGuard663 reader fs q).isNone)
