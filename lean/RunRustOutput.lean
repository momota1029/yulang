import Yulang.RustOutput

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/prerequisites/outputs.rs"
  let expected := Yulang.UnifiedInference.AssociatedBounds.source ++ "\n"
  if args == ["--write"] then
    IO.FS.writeFile file expected
  else if (← IO.FS.readFile file) != expected then
    throw (IO.userError s!"{file} differs from the verified output decisions")
  else
    IO.println "PASS Rust associated output decisions"
