import UnchangedNormal671

open Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

private def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

private def readRaw (dir : System.FilePath) (name path : String) : IO OriginalFile :=
  return ⟨path, ← IO.FS.readBinFile (dir/name)⟩

private def tier : Pilot648 → String
  | .role _ _ tr => if tr.selected.any (·.path == "winner.yu") then "role" else "other role"
  | .upper (.upper (.field ..)) _ _ => "field"
  | .upper (.upper (.companion ..)) _ _ => "companion"
  | _ => "other upper"

private def noneGate (_ : List OriginalFile) (_ : OriginalOccurrence) := false
private def trueGate (_ : List OriginalFile) (_ : OriginalOccurrence) := true

private def clean (label : String) (files : List OriginalFile) (q : OriginalOccurrence)
    (want : String) : IO Pilot648 := do
  let some old := runPilot648 files q | throw (IO.userError ("expected archived normal output: " ++ label))
  let res : Pilot650 := .resolved old
  check s!"{label}: archived {want} resolver, wire and source trace are equal even with an always-false new gate"
    (tier old == want && readMethodFaults files q == some [] &&
     runPilot650 files q == some res && runPilot651 files q == some res &&
     runWithDiagnosticGuard noneGate files q == some res &&
     checkPilot651 files q res && checkWithDiagnosticGuard noneGate files q res)
  return old

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected exact C650 and C661 fixtures")
  let dir := System.FilePath.mk a
  let variants := System.FilePath.mk b
  let entry ← readRaw dir "entry.yu" "entry.yu"
  let winner ← readRaw dir "winner.yu" "winner.yu"
  let good ← readRaw dir "clean.yu" "spare.yu"
  let bad ← readRaw dir "1-my-extra.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let role ← clean "original C650 normal role" [entry,winner,good] q "role"
  let defaults ← readRaw dir "default.yu" "spare.yu"
  let bDefault ← readRaw dir "binary-default.yu" "spare.yu"
  let _ ← clean "unary default" [entry,winner,defaults] q "role"
  let _ ← clean "binary default" [entry,winner,bDefault] q "role"
  let unloaded ← readRaw dir "unloaded-entry.yu" "entry.yu"
  let uq : OriginalOccurrence := ⟨"entry.yu",20⟩
  let resU ← clean "spare.yu has no load directive" [unloaded,winner,good] uq "role"
  let junk : OriginalFile := ⟨"spare.yu", ByteArray.mk #[255,254,192,10]⟩
  check "unloaded bad source and malformed UTF-8 preserve the full archived normal answer"
    (runPilot651 [unloaded,winner,bad] uq == some (.resolved resU) &&
      runWithDiagnosticGuard noneGate [unloaded,winner,junk] uq == some (.resolved resU))
  let field ← readRaw dir "field-entry.yu" "entry.yu"
  let comp ← readRaw dir "companion-entry.yu" "entry.yu"
  let compWinner ← readRaw dir "companion-winner.yu" "winner.yu"
  let cq : OriginalOccurrence := ⟨"entry.yu",22⟩
  let f ← clean "field archive" [field,winner,good] q "field"
  let c ← clean "companion archive" [comp,compWinner,good] cq "companion"
  let faulting := [entry,winner,bad]
  let some [d] := readMethodFaults faulting q | throw (IO.userError "expected independently archived scanner fault")
  for (label,files,q',a') in [("role",faulting,q,role),
      ("field",[field,winner,bad],q,f),("companion",[comp,compWinner,bad],cq,c)] do
    let some [localFault] := readMethodFaults files q' |
      throw (IO.userError ("missing local scanner diagnostic: " ++ label))
    let roleAndSignature :=
      if label == "companion" then
        localFault.role.site == ⟨"entry.yu",15,824,832⟩ &&
        localFault.signature.site == ⟨"entry.yu",15,847,852⟩
      else localFault.role == d.role && localFault.signature == d.signature
    check s!"{label}: loaded fault retains its bundle-specific spans and suppresses the prior resolved answer"
      (roleAndSignature && localFault.kind == d.kind && localFault.method == d.method &&
       runWithDiagnosticGuard trueGate files q' == some (.staticRejected [localFault]) &&
       (runWithDiagnosticGuard noneGate files q').isNone &&
       !checkWithDiagnosticGuard trueGate files q' (.resolved a'))
  check "failure to read loaded malformed UTF-8 is neither diagnostic nor normal under either gate"
    ((readMethodFaults [entry,winner,junk] q).isNone &&
     (runWithDiagnosticGuard trueGate [entry,winner,junk] q).isNone &&
     (runWithDiagnosticGuard noneGate [entry,winner,junk] q).isNone)
  for (variant,old) in [("extra-space.yu",false),("open-block-comment.yu",true),
                        ("reserved-argument.yu",true)] do
    let e ← readRaw variants variant "entry.yu"
    let files := [e,winner,bad]
    check s!"{variant}: actual old route decision and gate replacement are confined to the original static packet"
      (readMethodFaults files q == some [d] &&
       (runPilot651 files q == some (.staticRejected [d])) == old &&
       runWithDiagnosticGuard trueGate files q == some (.staticRejected [d]) &&
       (runWithDiagnosticGuard noneGate files q).isNone)
