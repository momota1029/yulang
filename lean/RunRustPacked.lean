import Yulang.RustPacked

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations/packed.rs"
  let expected := Yulang.UnifiedInference.PackedDispatch.Rust.source
  if args == ["--write"] then
    IO.FS.writeFile file expected
  else if (← IO.FS.readFile file) != expected then
    throw (IO.userError s!"{file} differs from the verified packed dispatch")
  else
    IO.println "PASS Rust packed dispatch"
