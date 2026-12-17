import Yulang.JumpRust

open Yulang.Jump.Rust

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/recursive/branch/vm/word/prepare/jump.rs"
  if args == ["--write"] then
    IO.FS.writeFile file source
  else if (← IO.FS.readFile file) != source then
    throw (IO.userError s!"{file} differs from the verified jump index")
  else
    IO.println s!"PASS Rust {file}"
