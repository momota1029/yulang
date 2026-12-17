import Yulang.WindowScriptNative

open Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/recursive/branch/vm/handlers/signed.rs"
  if args == ["--write"] then
    IO.FS.writeFile file Native.source
  else if (← IO.FS.readFile file) != Native.source then
    throw (IO.userError s!"{file} differs from the signed Script projection")
  IO.println "PASS signed Script projection and supplemental inputs"
