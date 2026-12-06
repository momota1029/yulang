import RelayConstraint672
open Dots.I134.C672 Dots.I134.C672.RelayFlow Dots.I134.C670
open Dots.I134.C672.Relay (bytes)
open Dots.I137.C669
open Yulang.Effects
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (d : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (d/name))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "fixtures required")
  let d := System.FilePath.mk dir
  let source ← load d "relay-ingress.yu" "entry.yu"
  let declaration ← load d "flip-pub-act.yu" "opdeck.yu"
  let originals := [source,declaration]
  let some e := Ingress.read originals "entry.yu" (bytes "packet")
    | throw (IO.userError "expected nonempty receipt")
  let some p := Ingress.read originals "entry.yu" (bytes "idle")
    | throw (IO.userError "expected pure receipt")
  let lower := compile e
  let pureLower := compile p
  let coin := builtOperation (bytes "flip") (bytes "coin")
  let bulb := builtOperation (bytes "flip") (bytes "bulb")
  must "original recorded binder and use both read the same row variable at different absolute bytes"
    (lower.parameter == bytes "e" && lower.file == "entry.yu" &&
     lower.declared.hi < lower.use'.lo &&
     originalSlice source.bytes.data.toList lower.declared == bytes "e" &&
     originalSlice source.bytes.data.toList lower.use' == bytes "e")
  must "authored exact operation forbids the empty row instantiation"
    (!check lower (fun _ => []))
  must "same family and wrong operation do not satisfy the exact lower requirement"
    (!check lower (fun _ => [bulb]))
  must "containing the operation permits additional authorized effects"
    (check lower (fun _ => [coin,bulb]))
  must "attaching the effect to a different variable is not the declared solution"
    (!check lower (fun key => if key == bytes "f" then [coin] else []))
  must "a protected occurrence is not the same unprotected effect row member"
    (!check lower (fun _ => [{coin with barriers := [1]}]))
  must "both empty and nonempty upper rows are solutions for a truly authored pure function"
    (check pureLower (fun _ => []) && check pureLower (fun _ => [coin]))
  must "the exact lower-to-upper inclusion is strict when the authorized row has another occurrence"
    (check lower (fun _ => [coin,bulb]) &&
     !((lower.authorized.eval (fun _ => [coin,bulb])).all (fun x =>
       decide (x ∈ lower.source.eval (fun _ => [coin,bulb])))))
