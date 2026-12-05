import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

private def require (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw (IO.userError label)

private def occurrence (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path, (((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

private def expectedFault : MethodFault :=
  ⟨.unexpected,⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩,⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,
    ⟨"audit",⟨"entry.yu",14,774,779⟩⟩,⟨"wrong",⟨"spare.yu",1,131,136⟩⟩⟩

private def exact (fs : List OriginalFile) (name : NameWindow) : Bool :=
  (fs.find? (·.path == name.site.path)).any (fun f =>
    String.fromUTF8? (f.bytes.extract name.site.lo name.site.hi) == some name.name)

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let audit := args[1]?.getD dir
  let fetch (rt name path : String) : IO OriginalFile :=
    return ⟨path,← IO.FS.readBinFile (rt ++ "/" ++ name ++ ".yu")⟩
  let entry ← fetch dir "entry" "entry.yu"
  let winner ← fetch dir "winner" "winner.yu"
  let bad ← fetch dir "1-my-extra" "spare.yu"
  for (name,f) in [("entry",entry),("winner",winner),("1-my-extra",bad)] do
    let original ← fetch audit name f.path
    require (name ++ ": exact supervisor bytes") (f.bytes == original.bytes)
  let files := [entry,winner,bad]
  let q := occurrence entry
  let out := Pilot650.staticRejected [expectedFault]
  require "audit original: exact old and new diagnosis including original windows"
    (q == ⟨"entry.yu",21⟩ &&
      checkPilot650 files q out && checkPilot651 files q out &&
      runPilot651 files q == some out &&
      [expectedFault.role,expectedFault.implementation,expectedFault.signature,expectedFault.method].all
        (exact files))
  let some p := lexicalPack files q | throw (IO.userError "original lexical pack")
  require "packed occurrence is the exact original call byte window"
    (p.call == ⟨"entry.yu",21,1145,1202⟩ &&
      String.fromUTF8? (entry.bytes.extract p.call.lo p.call.hi) ==
        some "my answer = ({slot: wind released}).render (cobalt::blue)" &&
      readOccurrence files p.call)
  let text := (String.fromUTF8? entry.bytes).getD ""
  let noCall ← fetch dir "no-call" "entry.yu"
  let newText := text.replace
    "my answer = ({slot: wind released}).render (cobalt::blue)" "my answer = true"
  let noCallFiles := [noCall,winner,bad]
  require "only the call line is replaced, same terminal ordinal and declaration packet"
    (noCall.bytes == newText.toUTF8 && occurrence noCall == q &&
      readMethodFaults noCallFiles q == some [expectedFault] &&
      runPilot650 noCallFiles q == some out && checkPilot650 noCallFiles q out)
  require "new checker refuses the old no-call packet"
    ((runPilot651 noCallFiles q).isNone && !checkPilot651 noCallFiles q out)
  for broken in [⟨q.path,q.row-1⟩,⟨q.path,q.row+1⟩,⟨"winner.yu",q.row⟩] do
    require ("original bytes, forged occurrence: " ++ reprStr broken)
      ((runPilot651 files broken).isNone && !checkPilot651 files broken out)
  let unanswered := {entry with bytes := (text.replace ").render (" ").neverChosen (").toUTF8}
  let unansweredFiles := [unanswered,winner,bad]
  require "written occurrence does not require a matching candidate, election or wire"
    ((runPilot648 unansweredFiles q).isNone &&
      runPilot651 unansweredFiles q == some out && checkPilot651 unansweredFiles q out)
  let correct ← fetch audit "clean" "spare.yu"
  let clean := [entry,winner,correct]
  let some prior := runPilot650 clean q | throw (IO.userError "clean baseline")
  require "clean route preserves exact old report, wire and trace"
    (match prior with
    | .resolved _ => runPilot651 clean q == some prior && checkPilot651 clean q prior
    | _ => false)
  for (name, which) in [("field-entry","winner"),("companion-entry","companion-winner")] do
    let upper ← fetch audit name "entry.yu"
    let other ← fetch audit which "winner.yu"
    let upperQ := occurrence upper
    let cleanUpper := [upper,other,correct]
    let badUpper := [upper,other,bad]
    require (name ++ ": static fault gate covers existing upper syntax")
      (match runPilot650 badUpper upperQ, runPilot650 cleanUpper upperQ with
      | some (.staticRejected fs), some (.resolved a) =>
        runPilot651 badUpper upperQ == some (.staticRejected fs) &&
          runPilot651 cleanUpper upperQ == some (.resolved a)
      | _,_ => false)
  let unread : OriginalFile := ⟨"unread.yu", ByteArray.mk #[255,254,192,10]⟩
  require "actual unread invalid UTF-8 changes neither diagnostic nor clean answer"
    (runPilot651 (files ++ [unread]) q == some out &&
      runPilot651 (clean ++ [unread]) q == some prior)
