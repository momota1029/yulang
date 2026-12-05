import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Pilot648
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

private def readSample (dir name path : String) : IO OriginalFile :=
  return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")⟩

private def expect648 (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

/-- The old positive fixtures must survive the stricter checker with the
same complete packet, not merely the same selected method. -/
def main (args : List String) : IO Unit := do
  let dir := args.headD "../notes/design/i131-c648/fixtures"
  let source := readSample dir
  let safe ← source "safe-our" "safe.yu"
  let pub ← source "safe-pub" "safe.yu"
  let hidden ← source "safe-my" "safe.yu"
  let second ← source "second" "second.yu"
  let loop ← source "looping" "looping.yu"
  let hiddenLoop ← source "looping-my" "looping.yu"
  let same ← source "same" "same.yu"
  let child ← source "released" "released.yu"
  let reached ← source "reached" "reached.yu"
  let types ← source "types" "types.yu"
  let n1 ← source "nestedgood" "nestedgood.yu"
  let n2 ← source "nestedother" "nestedother.yu"
  let d1 ← source "directgood" "directgood.yu"
  let d2 ← source "directother" "directother.yu"
  let stable := fun label name row children => do
    let e ← source ("entry-" ++ name) "entry.yu"
    let q : OriginalOccurrence := ⟨e.path,row⟩
    let files := e :: children
    let some old := runPilot648 files q | throw (IO.userError (label ++ ": unavailable old baseline"))
    expect648 (label ++ " exact report, wire and original trace")
      (readMethodFaults files q == some [] && runPilot650 files q == some (.resolved old) &&
        checkPilot650 files q (.resolved old))
  stable "same-band our" "safe" 16 [safe]
  stable "same-band pub" "safe" 16 [pub]
  stable "private produces no match" "safe" 16 [hidden]
  stable "unloaded produces no match" "unloaded" 15 [safe]
  stable "cross-role ambiguity" "both" 17 [safe,second]
  stable "cross-role ambiguity reversed" "both-reversed" 17 [safe,second]
  stable "same-role ambiguity" "same-role" 17 [safe,same]
  stable "K2 before ambiguity" "k2" 17 [safe,loop]
  stable "K2 before ambiguity reversed" "k2-reversed" 17 [safe,loop]
  stable "invisible K2 impl" "k2" 17 [safe,hiddenLoop]
  stable "nested positives" "kernel" 16 [n1,n2]
  stable "direct K2" "kernel-k2" 16 [d1,d2]
  stable "where K2" "reached" 16 [reached]
  stable "retained provider where" "where" 16 [safe,child]
  stable "named use origin" "use" 17 [safe,types]
  stable "upper field before K2" "upper-field" 17 [loop]
  stable "upper with before K2" "upper-companion" 18 [loop]
  stable "upper collision" "upper-collision" 18 [loop]

  let malformed ← source "safe-my-malformed" "safe.yu"
  let e ← source "entry-safe" "entry.yu"
  let fs := [e,malformed]
  let q : OriginalOccurrence := ⟨e.path,16⟩
  let some (.staticRejected [missing,extra]) := runPilot650 fs q
    | throw (IO.userError "old private binary mutation did not get two precise diagnostics")
  expect648 "former negative private binary now has missing view and unexpected wrong diagnoses"
    ((runPilot648 fs q).isNone && missing.kind == .missing && extra.kind == .unexpected &&
      missing.method.name == "view" && extra.method.name == "wrong" &&
      extra.implementation.site.path == "safe.yu" &&
      checkPilot650 fs q (.staticRejected [missing,extra]))
