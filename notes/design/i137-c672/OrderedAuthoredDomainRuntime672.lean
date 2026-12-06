import OrderedAuthoredDomain672
open Dots.I137.C672.Ordered Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def load (d : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (d/name))⟩

def must (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected exact C650 fixtures")
  let d := System.FilePath.mk dir
  let e ← load d "entry.yu" "entry.yu"
  let w ← load d "winner.yu" "winner.yu"
  let b ← load d "wrong-only.yu" "spare.yu"
  let c ← load d "clean.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let yes := fun (_ : List OriginalFile) (_ : OriginalOccurrence) => true
  let no := fun (_ : List OriginalFile) (_ : OriginalOccurrence) => false
  let some old := runPilot650 [e,w,c] q | throw (IO.userError "actual archived resolution required")
  must "old complete clean result is fixed under changing the entire unused occurrence predicate"
    ((match old with | .resolved _ => true | _ => false) &&
      runWithDiagnosticGuard yes [e,w,c] q == some old &&
      runWithDiagnosticGuard no [e,w,c] q == some old)
  let some [.mk .missing a b₁ c₁ d₁,.mk .unexpected a' b' c' d'] := readMethodFaults [e,w,b] q
    | throw (IO.userError "original complete packet")
  let exact := Pilot650.staticRejected [.mk .missing a b₁ c₁ d₁,.mk .unexpected a' b' c' d']
  must "genuine static original changes only its ordered diagnostic result under guard calibration"
    (runWithDiagnosticGuard yes [e,w,b] q == some exact &&
     (runWithDiagnosticGuard no [e,w,b] q).isNone)
  let broken : OriginalFile := ⟨b.path,ByteArray.mk #[255,255,0]⟩
  must "calibration does not turn an unreadable source bundle into a complete result"
    ((runWithDiagnosticGuard yes [e,w,broken] q).isNone &&
     (runWithDiagnosticGuard no [e,w,broken] q).isNone)
