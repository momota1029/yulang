import OperatorEnvelope661

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

/-- Honest scope-boundary evidence for the Lean candidate only. This
does not assert how Rust's header environment classifies the inserted
word operator, or that Rust reports a particular recovery. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "specify audit fixture directory")
  let read (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")
  let entry ← read "entry"
  let winner ← read "winner"
  let spare ← read "1-my-extra"
  let some src := String.fromUTF8? entry | throw (IO.userError "expected UTF-8")
  let intro := "mod spare;\n\n"
  let inserted := "pub infix (released) 5.0.0 5.0.1 = \\x -> \\y -> x\n\n"
  let next := src.replace intro (intro ++ inserted)
  let bundle : List OriginalFile := [⟨"entry.yu",next.toUTF8⟩,⟨"winner.yu",winner⟩,⟨"spare.yu",spare⟩]
  let q : OriginalOccurrence := ⟨"entry.yu",22⟩
  let some (.staticRejected ds) := runPilot650 bundle q |
    throw (IO.userError "old lexical static scan does not reach control")
  unless src != next && sourceGuard bundle q && !ds.isEmpty &&
    runPilot661 bundle q == some (.staticRejected ds) &&
    checkPilot661 bundle q (.staticRejected ds) do
    throw (IO.userError "dynamic declaration boundary control differs")
  IO.println "PASS scope-boundary witness: Lean pilot still admits a source containing the inserted infix declaration; Rust classification untested"
  unless flagsOperatorHeader inserted &&
      !operatorScreen bundle q &&
      (runScoped661 bundle q).isNone &&
      !checkScoped661 bundle q (.staticRejected ds) do
    throw (IO.userError "the optional conservative envelope does not exclude the declaration-shaped case")
  IO.println ("PASS optional scope envelope excludes the authored heading before diagnosis; production parser unchanged")
