import Yulang.WindowByteTables

open Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/bytecode/control.rs"
  if args == ["--write"] then
    IO.FS.writeFile file Control.source
  else if (← IO.FS.readFile file) != Control.source then
    throw (IO.userError s!"{file} differs from the bytecode decision tables")
  else
    IO.println "PASS bytecode decision tables"
