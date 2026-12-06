import Demand672

open Dots.I137.C672
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def check (label : String) (ok : Bool) : IO Unit := do
 if !ok then throw (IO.userError label)
 IO.println s!"PASS {label}"

def load (dir : System.FilePath) (fixture path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/fixture))⟩

def exercise (label : String) (r : Request) (answer expected : Option Bool) (reads : Nat) : IO Unit := do
  let counter ← IO.mkRef (0 : Nat)
  let out ← execute r (do counter.modify (·+1); pure answer)
  let n ← counter.get
  check label (out == expected && n == reads)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected verified C650 source fixture directory")
  let dir := System.FilePath.mk dir
  let e ← load dir "entry.yu" "entry.yu"
  let w ← load dir "winner.yu" "winner.yu"
  let b ← load dir "wrong-only.yu" "spare.yu"
  let c ← load dir "clean.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let bad := [e,w,b]
  let good := [e,w,c]
  let some (.staticRejected [a,z]) := runPilot650 bad q
    | throw (IO.userError "expected two original static diagnostics")
  let some (.resolved r) := runPilot650 good q
    | throw (IO.userError "expected actual archived resolution and trace")
  let original := Pilot650.staticRejected [a,z]
  exercise "exact static result demands one native read, true accepts"
    (request bad q original) (some true) (some true) 1
  exercise "exact static result demands one native read, false rejects"
    (request bad q original) (some false) (some false) 1
  exercise "exact static result demands one native read, failure stays unknown"
    (request bad q original) none none 1
  exercise "reordered faults are rejected before native acquisition"
    (request bad q (.staticRejected [z,a])) (some true) (some false) 0
  exercise "dropped fault is rejected before native acquisition"
    (request bad q (.staticRejected [a])) (some true) (some false) 0
  exercise "duplicate fault is rejected before native acquisition"
    (request bad q (.staticRejected [a,z,z])) (some true) (some false) 0
  exercise "actual archived resolution is accepted without native acquisition"
    (request good q (.resolved r)) none (some true) 0
  exercise "resolved submission cannot bypass archived static failure"
    (request bad q (.resolved r)) (some true) (some false) 0
  exercise "a static submission against clean files is denied without native acquisition"
    (request good q original) (some true) (some false) 0
  exercise "failed UTF-8 loader cannot be rescued by native acquisition"
    (request [e,w,⟨"spare.yu",ByteArray.mk #[255,254,128,0]⟩] q original) (some true) (some false) 0
