import GuardedDiagnostic663

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

private def pass (msg : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def load (d v p : String) : IO OriginalFile := do
  return ⟨p,← IO.FS.readBinFile (d ++ "/" ++ v ++ ".yu")⟩

private def occurrence (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,(((String.fromUTF8? f.bytes).getD "").splitOn "\n\n").length⟩

def main (args : List String) : IO Unit := do
  let [older,newer] := args | throw (IO.userError "ready fixture directories needed")
  let entry ← load older "entry" "entry.yu"
  let winner ← load older "winner" "winner.yu"
  let faulty ← load older "1-my-extra" "spare.yu"
  let clean ← load older "clean" "spare.yu"
  let q := occurrence entry
  let files := [entry,winner,faulty]
  let some (.staticRejected ds) := runSealed662 files q |
    throw (IO.userError "missing original failed static diagnostic")
  pass "same original ordered diagnostic and packet retained"
    (runGuarded663 files q == some (.staticRejected ds) &&
      checkGuarded663 files q (.staticRejected ds))
  let cleanFiles := [entry,winner,clean]
  let some (.resolved e) := runSealed662 cleanFiles q |
    throw (IO.userError "missing original clean result")
  pass "complete clean result incl. trace and wire unchanged"
    (runGuarded663 cleanFiles q == some (.resolved e) &&
      checkGuarded663 cleanFiles q (.resolved e))
  let unused : OriginalFile := ⟨"unused.yu","my spare = true\n".toUTF8⟩
  let garbage := ByteArray.mk #[255,254,192,10]
  let changed := replacePayload (files ++ [unused]) unused.path garbage
  let changedClean := replacePayload (cleanFiles ++ [unused]) unused.path garbage
  pass "unloaded existing payload replacement is immaterial"
    (runGuarded663 changed q == some (.staticRejected ds) &&
      runGuarded663 changedClean q == some (.resolved e))
  for label in ["no-call","line-comment","open-block-comment","reserved-argument"] do
    let f ← load older label entry.path
    let fset := [f,winner,faulty]
    pass (label ++ ": exact old diagnostic cannot be submitted")
      ((runGuarded663 fset (occurrence f)).isNone &&
        !checkGuarded663 fset (occurrence f) (.staticRejected ds))
  for (label,want) in [("prefix-lone-target",false),("prefix-good-target",true),
                       ("prefix-unicode-target",false)] do
    let f ← load newer label entry.path
    let q' := occurrence f
    let fs := [f,winner,faulty]
    let some old := runSealed662 fs q' | throw (IO.userError (label ++ ": old diagnostic lost"))
    let .staticRejected ds' := old | throw (IO.userError (label ++ ": wrong old shape"))
    pass (label ++ ": same hidden pack and original diagnostic, differing guard only")
      ((predict662 fs q').isSome && (guardedPrediction663 fs q').isSome == want &&
       (!ds'.isEmpty) && (runGuarded663 fs q' == some old) == want &&
       checkGuarded663 fs q' old == want)
