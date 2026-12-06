import Relocate664

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Observer662

private def ensure (label : String) (x : Bool) : IO Unit := do
  unless x do throw (IO.userError label)
  IO.println ("PASS " ++ label)

private def load (d n p : String) : IO OriginalFile :=
  return ⟨p,← IO.FS.readBinFile (d ++ "/" ++ n ++ ".yu")⟩

private def shift (k : Nat) (s : Span) : Span := ⟨s.lo+k,s.hi+k⟩
private def shiftThree (k : Nat) (s : Three) : Three := ⟨shift k s.recv,shift k s.field,shift k s.arg⟩

private def binding (first : Nat) (t : Three) : I137Observer662.Binding :=
  ⟨63,first,[.branch .chain ⟨t.recv.lo,t.arg.hi⟩ [
    .branch .parens t.recv [],
    .branch .field t.field [],
    .branch .mlargument t.arg [.branch .chain t.arg [.branch .parens t.arg []]]]]⟩

def main (args : List String) : IO Unit := do
  let [d] := args | throw (IO.userError "original fixture directory expected")
  let old ← load d "entry" "entry.yu"
  let moved ← load d "utf8-prefix" "entry.yu"
  let internal ← load d "extra-space" "entry.yu"
  let winner ← load d "winner" "winner.yu"
  let spare ← load d "1-my-extra" "spare.yu"
  let files f := [f,winner,spare]
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let some a := guardedPrediction663 (files old) q | throw (IO.userError "original")
  let some b := guardedPrediction663 (files moved) q | throw (IO.userError "relocation")
  let some c := guardedPrediction663 (files internal) q | throw (IO.userError "inside gap")
  ensure "original multibyte prefix changes every absolute window by +3, no relative change"
    (a.original.path == b.original.path && a.original.row == b.original.row &&
      a.original.lo + 3 == b.original.lo && a.original.hi + 3 == b.original.hi &&
      shiftThree 3 a.spans == b.spans && relativeChildren664 a == relativeChildren664 b)
  ensure "horizontal edit inside terminal preserves lexical shape, not all relative coordinates"
    (a.original.lo == c.original.lo && a.original.hi + 1 == c.original.hi &&
      shiftThree 1 a.spans == c.spans && relativeChildren664 a != relativeChildren664 c)
  ensure "synthetic observation: replay of other absolute windows fails even if its anchor is replaced"
    (compareGuarded663 (files old) q [binding a.original.lo a.spans] (some []) &&
      !compareGuarded663 (files moved) q [binding a.original.lo a.spans] (some []) &&
      !compareGuarded663 (files moved) q [binding b.original.lo a.spans] (some []) &&
      compareGuarded663 (files moved) q [binding b.original.lo b.spans] (some []))
