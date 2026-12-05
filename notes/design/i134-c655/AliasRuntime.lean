import Yulang.GeneralDeclarativeI65I74SurfaceA2I134AliasObserver655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence :=
  ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def window (f : OriginalFile) (s : FileSite) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == "'gen".toUTF8

def main (args : List String) : IO Unit := do
  let root := args.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let entry ← rd "delay-entry" "e.yu"
  let child ← rd "delay-child" "h.yu"
  let fs := [entry,child]
  let some view := runFinalView655 fs (q entry) | throw (IO.userError "ready")
  let some tape := readAliasObserver655 fs (q entry) view | throw (IO.userError "alias tape")
  require "origin-identical spellings are different ordered output and input windows"
    (checkAliasObserver655 fs (q entry) view tape && window child tape.output &&
      window child tape.input && tape.output.hi < tape.input.lo && tape.selfInput.isNone)
  require "swapping the two byte-identical tokens is rejected"
    (!checkAliasObserver655 fs (q entry) view {tape with output := tape.input,input := tape.output})
  let badFile := {tape.input with path := entry.path}
  require "changing only the alias input path is rejected"
    (!checkAliasObserver655 fs (q entry) view {tape with input := badFile})
  let self ← rd "delay-self-child" "h.yu"
  let some parked := runFinalView655 [entry,self] (q entry) | throw (IO.userError "parked")
  let some parkedTape := readAliasObserver655 [entry,self] (q entry) parked | throw (IO.userError "self tokens")
  require "parked self depends has three ordered physical tokens without a dictionary"
    (parked.generatedDictionary.isNone &&
     checkAliasObserver655 [entry,self] (q entry) parked parkedTape &&
     parkedTape.selfInput.any (fun s => window self s && s.hi < parkedTape.output.lo) &&
     window self parkedTape.output && window self parkedTape.input && parkedTape.output.hi < parkedTape.input.lo)
  let out ← rd "delay-upper-entry" "e.yu"
  let some upper := runFinalView655 [out,child] (q out) | throw (IO.userError "upper")
  require "upper preemption reports no lower-tier alias tape despite the loaded syntax"
    ((readAliasObserver655 [out,child] (q out) upper).isNone)
