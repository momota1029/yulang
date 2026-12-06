import MarkedProvider672
open Dots.I134.C672 Dots.I134.C672.Marked Dots.I134.C672.Visibility
open Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (dir : System.FilePath) (file path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (dir/file))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixtures")
  let dir := System.FilePath.mk dir
  let one ← load dir "loaded-entry.yu" "entry.yu"
  let two ← load dir "two-loaded-entry.yu" "entry.yu"
  let unused ← load dir "unloaded-entry.yu" "entry.yu"
  let pubFile ← load dir "flip-pub-act.yu" "opdeck.yu"
  let ourFile ← load dir "flip-act.yu" "opdeck.yu"
  let another ← load dir "flip-act.yu" "twin.yu"
  let want : Query := ⟨"entry.yu",⟨44,56⟩⟩
  let some a := scan [one,pubFile] want | throw (IO.userError "pub original")
  let some b := scan [one,ourFile] want | throw (IO.userError "our original")
  must "loaded public and our originals keep their exact modifier and same nominal name"
    (a.provider.modifier == .pub && b.provider.modifier == .our && a.names == b.names)
  must "five exact original name and modifier byte windows"
    (originalSlice a.provider.file.bytes ⟨4,8⟩ == a.names.family &&
     originalSlice a.provider.file.bytes ⟨14,17⟩ == "pub".toUTF8.data.toList &&
     originalSlice a.provider.file.bytes ⟨18,22⟩ == a.names.operation &&
     originalSlice a.consumer.bytes ⟨44,48⟩ == a.names.family &&
     originalSlice a.consumer.bytes ⟨50,54⟩ == a.names.operation)
  must "a nonloaded differently marked same name cannot change the target"
    (scan [another,pubFile,one] want == some a)
  must "loaded our and pub outcomes with identical name do not silently choose by order"
    ((scan [two,pubFile,another] {want with window := ⟨55,67⟩}).isNone &&
     (scan [another,two,pubFile] {want with window := ⟨55,67⟩}).isNone)
  must "no declared source edge means no declaration selected"
    ((scan [unused,pubFile] {want with window := ⟨31,43⟩}).isNone)
  must "moving the original body window by one byte rejects even a valid loaded signature"
    ((scan [one,pubFile] {want with window := ⟨45,56⟩}).isNone)
