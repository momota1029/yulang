import Yulang.RustBinary64

def main (args : List String) : IO Unit := do
  let path := "../crates/yu-core/src/interval/rational/round.rs"
  let expected := Yulang.Binary64Bands.Plan.Rust.source
  if args == ["--write"] then
    IO.FS.writeFile path expected
  else if (← IO.FS.readFile path) != expected then
    throw (IO.userError s!"{path} differs from the binary64 instruction program")
  else
    IO.println "PASS Rust binary64 instructions"
