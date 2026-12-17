import Yulang.RustVisibility

def main (args : List String) : IO Unit := do
  let file := "../crates/yu-core/src/recursive/branch/vm/handlers/visibility.rs"
  let expected := Yulang.RustVisibility.source
  if args == ["--write"] then
    IO.FS.writeFile file expected
  else if (← IO.FS.readFile file) != expected then
    throw (IO.userError s!"{file} differs from the checked visibility decisions")
  else
    IO.println "PASS Rust visibility decisions"
