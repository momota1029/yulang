import Yulang.DefaultTuple

open Yulang.UnifiedInference.SccProjection.DefaultTuple

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/default_reads.rs"
  if args == ["--write"] then
    IO.FS.writeFile file source
  else if (← IO.FS.readFile file) != source then
    throw (IO.userError s!"{file} differs from the verified tuple demand program")
  else
    IO.println s!"PASS Rust {file}"
