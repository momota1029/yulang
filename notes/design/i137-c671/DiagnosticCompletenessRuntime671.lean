import DiagnosticCompleteness671

open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669 Dots.I137.C670 Dots.I137.C671
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (MethodFault)

private def probe : FrontEnd Unit :=
  ⟨fun _ => [],fun _ _ _ => none,fun _ => "",fun _ => [],fun _ => [],fun _ => none⟩

private def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

private def get (dir : System.FilePath) (name tag : String) : IO OriginalPayload := do
  return ⟨tag, (← IO.FS.readBinFile (dir/name)).data.toList⟩

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected exact fixtures directories")
  let old := System.FilePath.mk a
  let new := System.FilePath.mk b
  let entry ← get old "entry.yu" "entry.yu"
  let winner ← get old "winner.yu" "winner.yu"
  let spare ← get old "1-my-extra.yu" "spare.yu"
  let clean ← get old "clean.yu" "spare.yu"
  let q : OccurrenceQuery := ⟨"entry.yu",21⟩
  let ok := [entry,winner,spare]
  let nofault := [entry,winner,clean]
  let some ds := frozenFaults ok q | throw (IO.userError "expected original static packet")
  check "same authored source reaches scanner in both cases; only the faulting child creates a diagnostic obligation"
    ((readRawScoped ok q).isSome && (readRawScoped nofault q).isSome &&
      !ds.isEmpty && frozenFaults nofault q == some [])
  check "missing native acquisition is an unmet diagnostic obligation on real raw spelling with real nonempty packet"
    ((admitOriginal (withArchivedSites probe q) ok q).isNone &&
      !checkProjected probe ok q (.diagnostic ds))
  check "clean loaded bundle has no diagnostic regardless of whether acquisition is attempted"
    (!checkProjected probe nofault q (.diagnostic ds) &&
      !checkProjected probe nofault q (.diagnostic []))
  for n in ["open-block-comment.yu", "reserved-argument.yu"] do
    let bad ← get new n "entry.yu"
    let bs := [bad,winner,spare]
    check s!"{n}: scanner packet alone does not trigger the native obligation"
      (frozenFaults bs q == some ds &&
       (readRawScoped bs q).isNone &&
       !checkProjected probe bs q (.diagnostic ds))
