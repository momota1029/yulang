import Yulang.RustSweep

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project/sweep/decision.rs"
  let expected := Yulang.UnifiedInference.SccProjection.Sweep.Rust.source
  if args == ["--write"] then
    IO.FS.writeFile file expected
  else if (← IO.FS.readFile file) != expected then
    throw (IO.userError s!"{file} differs from the verified SCC decision table")
  else
    IO.println "PASS Rust SCC decisions"
