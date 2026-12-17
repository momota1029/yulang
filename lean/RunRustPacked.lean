import Yulang.RustArguments

open Yulang.UnifiedInference

def main (args : List String) : IO Unit := do
  let dir := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations/"
  for (name, expected) in [("packed", PackedDispatch.Rust.source),
      ("arguments", DispatchChain.Rust.source)] do
    let file := dir ++ name ++ ".rs"
    if args == ["--write"] then
      IO.FS.writeFile file expected
    else if (← IO.FS.readFile file) != expected then
      throw (IO.userError s!"{file} differs from the verified packed dispatch")
    else
      IO.println s!"PASS Rust {name} dispatch"
