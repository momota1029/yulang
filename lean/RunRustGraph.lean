import Yulang.RustFinish
import Yulang.RustPublication

open Yulang.UnifiedInference.SccProjection

def main (args : List String) : IO Unit := do
  let dir := "../crates/yu-core/src/recursive/graph/"
  for (name, expected) in [("transpose", CSR.Rust.source),
      ("finish", Kosaraju.Cursor.Rust.source),
      ("collect", Kosaraju.RustCollect.source),
      ("publish", Publication.Rust.source)] do
    let file := dir ++ name ++ ".rs"
    if args == ["--write"] then
      IO.FS.writeFile file expected
    else if (← IO.FS.readFile file) != expected then
      throw (IO.userError s!"{file} differs from the verified graph program")
    else
      IO.println s!"PASS Rust {name}"
