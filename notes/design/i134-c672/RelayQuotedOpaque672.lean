import RelayOpaque672
open Dots.I134.C672 Dots.I134.C672.RelayOpaque
open Dots.I134.C672.Relay (bytes)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (dir : System.FilePath) (file path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/file))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected original fixture directory")
  let dir := System.FilePath.mk dir
  let entry ← load dir "relay-quoted-opaque.yu" "entry.yu"
  let act ← load dir "flip-pub-act.yu" "opdeck.yu"
  let some r := readEntry [entry,act] "entry.yu" | throw (IO.userError "old lexical partition")
  must "real multiline-string fixture contains no block opener and passes the conservative byte gate"
    (admittedByGuard r && !scansBlockOpen entry.bytes.data.toList)
  let some accepted := guarded [entry,act] "entry.yu" (bytes "packet")
    | throw (IO.userError "expected workbench false positive, not native behavior")
  must "the still-unfixed workbench counts binding-shaped text inside the multiline literal"
    (!(Row.exactRow accepted.bindingRow).isEmpty)
