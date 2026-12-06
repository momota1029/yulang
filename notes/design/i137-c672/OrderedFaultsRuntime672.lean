import OrderedFaults672
open Dots.I137.C672.Ordered Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def load (dir : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path, (← IO.FS.readBinFile (dir/name))⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected C650 fixtures")
  let dir := System.FilePath.mk dir
  let entry ← load dir "entry.yu" "entry.yu"
  let winner ← load dir "winner.yu" "winner.yu"
  let wrong ← load dir "wrong-only.yu" "spare.yu"
  let clean ← load dir "clean.yu" "spare.yu"
  let default' ← load dir "default.yu" "entry.yu"
  let binary ← load dir "2-my-extra.yu" "spare.yu"
  let q : OriginalOccurrence := ⟨"entry.yu",21⟩
  let source := [entry,winner,wrong]
  let some [.mk .missing a b c d,.mk .unexpected a' b' c' d'] := readMethodFaults source q
    | throw (IO.userError "expected exact original missing then extra order")
  let m := MethodFault.mk .missing a b c d
  let x := MethodFault.mk .unexpected a' b' c' d'
  must "authored scope gives exact original missing first and extra second"
    (m.role == x.role && m.implementation == x.implementation && m.method == m.signature &&
     x.method.name == "wrong")
  let some packed := lexicalPack source q | throw (IO.userError "packed original")
  let some roster := readLoadedMethods packed | throw (IO.userError "actual loaded roster")
  must "frozen scan and independently ordered copy agree on exact two-fault sequence"
    (packetFrom roster roster.impls == some [m,x] && methodFaults roster == some [m,x])
  must "order and multiplicity are enforced by exact checker even when spelling is established"
    (checkWithDiagnosticGuard (fun _ _ => true) source q (.staticRejected [m,x]) &&
      !checkWithDiagnosticGuard (fun _ _ => true) source q (.staticRejected [x,m]) &&
      !checkWithDiagnosticGuard (fun _ _ => true) source q (.staticRejected [m,x,x]))
  must "known original static order does not bypass a failed syntax guard"
    (!checkWithDiagnosticGuard (fun _ _ => false) source q (.staticRejected [m,x]))
  let blank := [entry,winner,clean]
  must "clean source scan yields a verified empty ordered list, not arbitrary leftovers"
    (readMethodFaults blank q == some [])
  let malformed : OriginalFile := ⟨binary.path,ByteArray.mk #[255,0,128]⟩
  must "unreadable loaded original reaches no ordered list, not an empty ordered list"
    ((readMethodFaults [default',winner,malformed] q).isNone)
  let altered : OriginalFile := ⟨wrong.path,wrong.bytes ++ "    our x.zzz u = \"other\"\n".toUTF8⟩
  let some rs := readMethodFaults [entry,winner,altered] q
    | throw (IO.userError "two physical extra methods")
  must "two extra methods within one loaded block keep their authored order after missing"
    (rs.map (fun fault => fault.method.name) == ["audit","wrong","zzz"])
