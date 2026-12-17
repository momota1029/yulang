import Yulang.RustWeak

open Yulang.UnifiedInference.SccProjection.WeakDisplays.Rust

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/weak_displays.rs"
  if args == ["--write"] then
    IO.FS.writeFile file source
  else if (← IO.FS.readFile file) != source then
    throw (IO.userError s!"{file} differs from the verified weak dictionary program")
  else
    IO.println s!"PASS Rust {file}"
