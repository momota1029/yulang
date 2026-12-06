import RelayHeader672
open Dots.I134.C672.Relay Dots.I137.C669

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let file := System.FilePath.mk dir / "relay-row.yu"
  let data := (← IO.FS.readBinFile file).data.toList
  let source := data.take (data.length-1)
  let some h := Dots.I134.C672.Relay.read source | throw (IO.userError "expected exact relay")
  must "nominal, declared slot and field recover from exact authored syntax"
    (h.nominal == bytes "relay" && h.parameter == bytes "e" && h.field == bytes "run")
  must "the two original variable occurrences have different positions and equal bytes"
    ((parameterWindow h).lo == 14 && (returnRowWindow h).lo == 31 &&
      originalSlice source (parameterWindow h) == bytes "e" &&
      originalSlice source (returnRowWindow h) == bytes "e")
  must "renaming only the row occurrence cannot be assigned the declared parameter"
    ((Dots.I134.C672.Relay.read (bytes "struct relay 'e { run: () -> ['f] bool }")).isNone)
  must "renaming both original occurrences recovers the new one physical slot"
    ((Dots.I134.C672.Relay.read (bytes "struct relay 'e1 { run: () -> ['e1] bool }")) ==
      some ⟨bytes "relay",bytes "e1",bytes "run"⟩)
  must "a value type occurrence is not confused with a return effect row"
    ((Dots.I134.C672.Relay.read (bytes "struct relay 'e { run: () -> 'e }")).isNone)
  must "adding another row slot is outside the independent canonical grammar"
    ((Dots.I134.C672.Relay.read (bytes "struct relay 'e { run: () -> ['e, flip] bool }")).isNone)
