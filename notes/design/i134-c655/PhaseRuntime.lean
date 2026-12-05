import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayPhase655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

private def require (s : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ s) else throw (IO.userError s)
private def txt (f : OriginalFile) : String := (String.fromUTF8? f.bytes).getD ""
private def q (f : OriginalFile) : OriginalOccurrence := ⟨f.path,((txt f).splitOn "\n\n").length⟩
private def bytes (f : OriginalFile) (s : FileSite) (t : String) : Bool :=
  s.path == f.path && f.bytes.extract s.lo s.hi == t.toUTF8

def main (xs : List String) : IO Unit := do
  let root := xs.head?.getD "notes/design/i134-c655/fixtures"
  let rd (n path : String) : IO OriginalFile := return ⟨path,← IO.FS.readBinFile (root++"/"++n++".yu")⟩
  let a ← rd "delay-entry" "e.yu"
  let h ← rd "delay-child" "h.yu"
  let fs := [a,h]
  let some view := runFinalView655 fs (q a) | throw (IO.userError "outside")
  let tape := observedEvents655 view
  let [.issue g,.openDemand use] := tape | throw (IO.userError "missing ordered grant")
  require "completed provider grants only the located nominal ore before the original consumer opens"
    (checkBoundGrantTrace655 fs (q a) view tape && g == use && g.nominal == "ore" &&
      bytes a g.resolvedType "ore" && bytes h g.output "'gen" && bytes h g.input "'gen")
  require "open before issue or with no issuing event is rejected"
    (!checkGrantTrace655 [.openDemand g,.issue g] && !checkGrantTrace655 [.openDemand g] &&
      !checkBoundGrantTrace655 fs (q a) view [.openDemand g,.issue g])
  let fake := {g with nominal := "e"}
  require "identical forged type at both events passes chronology alone but not original-source binding"
    (checkGrantTrace655 [.issue fake,.openDemand fake] &&
      !checkBoundGrantTrace655 fs (q a) view [.issue fake,.openDemand fake])
  let swapped := {g with output := g.input,input := g.output}
  require "equal alias bytes at the reversed actual endpoints cannot authorize opening"
    (checkGrantTrace655 [.issue swapped,.openDemand swapped] &&
      !checkBoundGrantTrace655 fs (q a) view [.issue swapped,.openDemand swapped])
  let pending ← rd "delay-self-child" "h.yu"
  let some parked := runFinalView655 [a,pending] (q a) | throw (IO.userError "self")
  require "self-only alias has no forged issue or demand opening"
    (checkBoundGrantTrace655 [a,pending] (q a) parked [] &&
      !checkBoundGrantTrace655 [a,pending] (q a) parked tape)
  let different ← rd "delay-wrong-expected-child" "h.yu"
  let some mismatch := runFinalView655 [a,different] (q a) | throw (IO.userError "mismatch")
  require "changing expected result does not rewrite the earlier actual grant"
    (mismatch.generatedDictionary.isNone && observedEvents655 mismatch == tape &&
      checkBoundGrantTrace655 [a,different] (q a) mismatch tape)
  let a2 := {a with bytes := ((txt a).replace "type item = ore" "type item = e").toUTF8}
  let some changed := runFinalView655 [a2,h] (q a2) | throw (IO.userError "changed provider")
  let [.issue changedGrant,.openDemand _] := observedEvents655 changed
    | throw (IO.userError "new source grant")
  require "a real provider change updates the issue; an old grant no longer verifies"
    (changedGrant.nominal == "e" && bytes a2 changedGrant.resolvedType "e" &&
      !checkBoundGrantTrace655 [a2,h] (q a2) changed tape &&
      checkBoundGrantTrace655 [a2,h] (q a2) changed (observedEvents655 changed))
