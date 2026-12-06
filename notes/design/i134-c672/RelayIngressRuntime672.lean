import RelayIngress672
open Dots.I134.C672
open Dots.I134.C672.Relay (bytes)
open Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (d : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (d/name))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "fixture directory required")
  let d := System.FilePath.mk dir
  let entry ← load d "relay-ingress.yu" "entry.yu"
  let act ← load d "flip-pub-act.yu" "opdeck.yu"
  let source := [entry,act]
  let some e := Ingress.read source "entry.yu" (bytes "packet")
    | throw (IO.userError "expected exact source ingress")
  let some p := Ingress.read source "entry.yu" (bytes "idle")
    | throw (IO.userError "expected pure control ingress")
  let [atom] := Row.exactRow e.bindingRow | throw (IO.userError "expected exact nonempty row")
  must "the exact nominal field links to the original function and recovers its nonempty row"
    (e.header.parameter == bytes "e" && e.initializer.function == bytes "trigger" &&
      atom.key.operation == bytes "coin" && atom.key.family == bytes "flip")
  must "the same nominal field admits a separately authored pure control with an actual empty row"
    (p.header == e.header && p.initializer.function == bytes "untouched" &&
      (Row.exactRow p.bindingRow).isEmpty)
  must "the physical initializer token identifies its exact function"
    (originalSlice e.initializerBlock.text.toUTF8.data.toList
      (Initializer.fnWindow e.initializer) == bytes "trigger")
  must "operation lookup failure is propagated, not silently converted to a field with empty row"
    ((Ingress.read [entry] "entry.yu" (bytes "packet")).isNone)
  let some asText := String.fromUTF8? entry.bytes | throw (IO.userError "invalid original UTF-8")
  let changed := fun (before after : String) => OriginalFile.mk "entry.yu" ((asText.replace before after).toUTF8)
  must "a different field name cannot borrow the declared slot"
    ((Ingress.read [changed "run: trigger" "other: trigger",act] "entry.yu" (bytes "packet")).isNone)
  must "a different nominal name cannot borrow the same function row"
    ((Ingress.read [changed "packet = relay" "packet = other",act] "entry.yu" (bytes "packet")).isNone)
  must "a field spelling that does not identify an original function supplies no row"
    ((Ingress.read [changed "run: trigger" "run: unseen",act] "entry.yu" (bytes "packet")).isNone)
  let duplicate : OriginalFile := ⟨entry.path,entry.bytes ++ "\nstruct relay 'e { run: () -> ['e] bool }\n".toUTF8⟩
  must "two equal-spelled header occurrences are not one authored declaration"
    ((Ingress.read [duplicate,act] "entry.yu" (bytes "packet")).isNone)
