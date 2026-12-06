import SourceRow672
open Dots.I134.C672 Dots.I134.C672.Row
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def readFile (dir : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/name))⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let d := System.FilePath.mk dir
  let entry ← readFile d "named-binding.yu" "entry.yu"
  let pubFile ← readFile d "flip-pub-act.yu" "opdeck.yu"
  let ourFile ← readFile d "flip-act.yu" "opdeck.yu"
  let wrong ← readFile d "flip-other.yu" "opdeck.yu"
  let effect := "trigger".toUTF8.data.toList
  let pureName := "untouched".toUTF8.data.toList
  let some r := infer [entry,pubFile] "entry.yu" effect
    | throw (IO.userError "expected exact nonempty source row")
  let [op] := exactRow r | throw (IO.userError "expected one operation")
  must "authored original trace produces one exact operation key with no payload type parameters"
    (op.key.family == "flip".toUTF8.data.toList && op.key.operation == "coin".toUTF8.data.toList &&
     op.key.arguments.isEmpty && op.barriers.isEmpty)
  let some p := infer [entry,pubFile] "entry.yu" pureName
    | throw (IO.userError "expected an actual pure source receipt")
  must "visible canonical pure body yields a successful empty row, not failed lookup"
    ((exactRow p).isEmpty && (match p with | .pure _ _ => true | _ => false))
  must "failed provider resolution is not converted to an empty row"
    ((infer [entry,wrong] "entry.yu" effect).isNone)
  must "unequal occurrence names never borrow a valid operation receipt"
    ((infer [entry,pubFile] "entry.yu" "absent".toUTF8.data.toList).isNone)
  let some s := infer [entry,ourFile] "entry.yu" effect
    | throw (IO.userError "expected other exact modifier")
  must "the written modifier changes source provenance, not the operation key in this extraction"
    (exactRow s == exactRow r &&
      (match r,s with
       | .operation _ _ a, .operation _ _ b => a.provider.modifier != b.provider.modifier
       | _,_ => false))
  let duplicates : OriginalFile := ⟨entry.path,entry.bytes ++ "\nmy trigger () = true\n".toUTF8⟩
  must "ambiguous original bindings are neither inferred pure nor assigned an operation"
    ((infer [duplicates,pubFile] "entry.yu" effect).isNone)
