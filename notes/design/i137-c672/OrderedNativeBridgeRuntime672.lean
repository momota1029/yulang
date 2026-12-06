import OrderedNativeBridge672
open Dots.I137.C672 Dots.I137.C672.Ordered Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def load (dir : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/name))⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected exact C650 fixtures")
  let dir := System.FilePath.mk dir
  let e ← load dir "entry.yu" "entry.yu"
  let w ← load dir "winner.yu" "winner.yu"
  let b ← load dir "wrong-only.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let fs := [e,w,b]
  let some [a,x] := readMethodFaults fs q | throw (IO.userError "expected distinct original faults")
  let exact := Pilot650.staticRejected [a,x]
  let wrong := Pilot650.staticRejected [x,a]
  let empty := Pilot650.staticRejected []
  let on := fun (_ : List OriginalFile) (_ : OriginalOccurrence) => true
  let off := fun (_ : List OriginalFile) (_ : OriginalOccurrence) => false
  must "verified original ordering is precisely where the controlled external guard matters"
    (request fs q exact == .needNative && checkWithDiagnosticGuard on fs q exact &&
     !checkWithDiagnosticGuard off fs q exact)
  must "reordered packet cannot change verdict even with a true guard"
    (request fs q wrong == .done false && !checkWithDiagnosticGuard on fs q wrong)
  must "duplicate physical method provenance does not make a duplicate fault acceptable"
    (request fs q (.staticRejected [a,x,x]) == .done false)
  must "an empty diagnostic constructor is not a successful empty scanner result"
    (request fs q empty == .done false && !checkWithDiagnosticGuard on fs q empty)
  must "unknown and false remain distinct at exactly the required native observation"
    (applyVerdict (request fs q exact) none == none &&
     applyVerdict (request fs q exact) (some false) == some false &&
     applyVerdict (request fs q wrong) none == some false)
