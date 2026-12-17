import Yulang.WindowByteNative

open Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

def main (args : List String) : IO Unit := do
  for (name,source) in [("control",Control.source),("decode",Decoder.source),
      ("call",Physical.Calls.Native.source),("dispatch",Physical.Routing.Native.source)] do
    let file := "../crates/yu-core/src/effect/bytecode/" ++ name ++ ".rs"
    if args == ["--write"] then
      IO.FS.writeFile file source
    else if (← IO.FS.readFile file) != source then
      throw (IO.userError s!"{file} differs from the verified interpreter")
  IO.println "PASS bytecode tables, layouts, validation, entry, calls, returns, exchanges and signed dispatch"
