import CanonicalBinding672
open Dots.I134.C672 Dots.I134.C672.Binding Dots.I134.C672.Marked Dots.I134.C672.Visibility
open Dots.I134.C670 Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (path : System.FilePath) (name : String) : IO OriginalFile := do
  return ⟨name,(← IO.FS.readBinFile path)⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixtures")
  let dir := System.FilePath.mk dir
  let entry ← load (dir/"named-binding.yu") "entry.yu"
  let child ← load (dir/"flip-pub-act.yu") "opdeck.yu"
  let name := "trigger".toUTF8.data.toList
  let pureName := "untouched".toUTF8.data.toList
  let some (loc,q) := bindingQuery [entry,child] "entry.yu" name
    | throw (IO.userError "expected exact original binding")
  must "no submitted body offsets: original exact UTF-8 function and term are selected"
    (loc.binding.name == name && loc.sourceBlock.origin.path == "entry.yu" &&
     originalSlice entry.bytes.data.toList q.window == "flip::coin()".toUTF8.data.toList)
  must "absolute original byte window differs from Unicode character offset"
    (q.window.lo == 51 && q.window.hi == 63)
  let some effect := effectOfBinding [child,entry] "entry.yu" name
    | throw (IO.userError "expected authored effect")
  must "body selected from the binding, operation selected from the loaded exact signature"
    (effect.provider.file.path == "opdeck.yu" && effect.provider.modifier == .pub &&
     effect.names.family == "flip".toUTF8.data.toList && effect.names.operation == "coin".toUTF8.data.toList)
  let some (pureLoc,pureQ) := bindingQuery [entry,child] "entry.yu" pureName
    | throw (IO.userError "expected pure authored function to be in scope")
  must "pure original has a selected body but no declared operation is attributed to it"
    (pureLoc.binding.body == .pureTrue &&
     originalSlice entry.bytes.data.toList pureQ.window == "true".toUTF8.data.toList &&
     (effectOfBinding [entry,child] "entry.yu" pureName).isNone)
  let dup := ⟨"entry.yu", entry.bytes ++ "\nmy trigger () = flip::coin()\n".toUTF8⟩
  must "two canonical physical body occurrences cannot satisfy the unique binding query"
    ((bindingQuery [dup,child] "entry.yu" name).isNone)
  let spaced := "my trigger () = flip::coin() ".toUTF8.data.toList
  must "exact fragment does not take the operation prefix of larger or differently spaced bodies"
    ((Dots.I134.C672.Binding.read spaced).isNone)
  must "nominating a different original function cannot borrow an existing effect"
    ((effectOfBinding [entry,child] "entry.yu" "missing".toUTF8.data.toList).isNone)
