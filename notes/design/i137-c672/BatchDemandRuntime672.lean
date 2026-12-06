import BatchDemand672

open Dots.I137.C672
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def load (dir : System.FilePath) (file path : String) : IO OriginalFile := do
  return ⟨path, (← IO.FS.readBinFile (dir/file))⟩

def exercise (label : String) (rs : List Request) (value : Option Bool)
    (expected : List (Option Bool)) (reads : Nat) : IO Unit := do
  let count ← IO.mkRef (0 : Nat)
  let answer ← executeBatch rs (do count.modify (·+1); pure value)
  let n ← count.get
  if answer != expected || n != reads then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected pinned original fixtures")
  let d := System.FilePath.mk dir
  let e ← load d "entry.yu" "entry.yu"
  let w ← load d "winner.yu" "winner.yu"
  let good ← load d "clean.yu" "spare.yu"
  let bad ← load d "wrong-only.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let ns := [e,w,good]
  let ds := [e,w,bad]
  let some (.staticRejected [a,b]) := runPilot650 ds q | throw (IO.userError "two faults")
  let some (.resolved r) := runPilot650 ns q | throw (IO.userError "resolved trace")
  let original := Pilot650.staticRejected [a,b]
  let reversed := Pilot650.staticRejected [b,a]
  let unfinished := Pilot650.staticRejected [a]
  let ok := Pilot650.resolved r
  let mixed := fromOriginal ds q [reversed,original,unfinished,original]
  exercise "same original query: two exact submissions share one read; order preserved"
    mixed (some true) [some false,some true,some false,some true] 1
  exercise "same original query: acquisition failure remains unknown only at sensitive slots"
    mixed none [some false,none,some false,none] 1
  exercise "batch of altered reports requests no native acquisition"
    (fromOriginal ds q [unfinished,reversed,ok]) none [some false,some false,some false] 0
  exercise "clean original query with mixed submissions keeps actual normal-answer equality"
    (fromOriginal ns q [original,ok,reversed,ok]) none [some false,some true,some false,some true] 0
  exercise "empty batch does not run its observer" [] (some true) [] 0
