import Yulang.RustUpper

open Yulang.UnifiedInference.SccProjection.Upper.Rust

def main (args : List String) : IO Unit := do
  let src := "../crates/yu-core/src/"
  for (file, expected) in [
      ("recursive/branch/infer/upper.rs", maskSource),
      ("effect/nominal/syntax/script/rows/graph/upper.rs", source)] do
    if args == ["--write"] then
      IO.FS.writeFile (src ++ file) expected
    else if (← IO.FS.readFile (src ++ file)) != expected then
      throw (IO.userError s!"{file} differs from the verified upper-bound program")
    else
      IO.println s!"PASS Rust {file}"
