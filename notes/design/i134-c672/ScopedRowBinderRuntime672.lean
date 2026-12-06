import ScopedRowBinder672
open Dots.I134.C672 Dots.I134.C672.Scoped Dots.I134.C670
open Dots.I134.C672.Relay (bytes)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (d : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (d/name))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "fixture directory required")
  let d := System.FilePath.mk dir
  let e ← load d "scoped-relays.yu" "entry.yu"
  let a ← load d "flip-pub-act.yu" "opdeck.yu"
  let origin := [e,a]
  let some relay := Ingress.read origin "entry.yu" (bytes "packet") | throw (IO.userError "missing relay")
  let some spare := Ingress.read origin "entry.yu" (bytes "backup") | throw (IO.userError "missing spare")
  let some idle := Ingress.read origin "entry.yu" (bytes "idle") | throw (IO.userError "missing pure relay")
  let first := sourceSlot relay
  let second := sourceSlot spare
  let coin := builtOperation (bytes "flip") (bytes "coin")
  must "two real nominal declarations use one spelling at disjoint physical binder positions"
    (first.spelling == second.spelling && first.file == second.file && first.lo != second.lo)
  must "the pure and effectful constructors of the same nominal refer to one physical binder"
    (sourceSlot idle == first)
  must "assigning effects to the first binder cannot satisfy the other same-written slot"
    (let env := assignTwo first second [coin] []
     checkLinked relay env && !checkLinked spare env && checkLinked idle env)
  must "reversing the independent values reverses the effectful answers"
    (let env := assignTwo first second [] [coin]
     !checkLinked relay env && checkLinked spare env && checkLinked idle env)
  must "the previous spelling-only instantiation cannot express this split"
    (RelayFlow.check (RelayFlow.compile relay) (fun _ => [coin]) &&
     RelayFlow.check (RelayFlow.compile spare) (fun _ => [coin]) &&
     !RelayFlow.check (RelayFlow.compile relay) (fun _ => []) &&
     !RelayFlow.check (RelayFlow.compile spare) (fun _ => []))
  let some rehome := Ingress.read [⟨"other.yu",e.bytes⟩,a] "other.yu" (bytes "packet")
    | throw (IO.userError "missing original at different path")
  must "same bytes at the same offsets in another original file retain a separate slot"
    ((sourceSlot rehome).lo == first.lo && (sourceSlot rehome).file != first.file &&
      sourceSlot rehome != first)
