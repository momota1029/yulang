import RelayOpaque672
open Dots.I134.C672 Dots.I134.C672.RelayOpaque
open Dots.I134.C672.Relay (bytes)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def load (d : System.FilePath) (name path : String) : IO OriginalFile := do
  return ⟨path,(← IO.FS.readBinFile (d/name))⟩

def must (label : String) (pass : Bool) : IO Unit := do
  if !pass then throw (IO.userError label)
  IO.println s!"PASS {label}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected original relay fixture")
  let dir := System.FilePath.mk dir
  let base ← load dir "relay-ingress.yu" "entry.yu"
  let act ← load dir "flip-pub-act.yu" "opdeck.yu"
  let name := bytes "packet"
  let some src := String.fromUTF8? base.bytes | throw (IO.userError "original UTF-8")
  let body := "my trigger () = flip::coin()"
  let wrapped : OriginalFile := ⟨base.path,(src.replace body ("/*\n\n" ++ body ++ "\n\n*/")).toUTF8⟩
  must "an exact binding-shaped line inside a written block comment fooled the bare lexical workbench"
    ((Ingress.read [wrapped,act] "entry.yu" name).isSome)
  must "the separate conservative whole-scope gate rejects the same original raw bytes"
    ((guarded [wrapped,act] "entry.yu" name).isNone)
  must "the certified narrow gate still admits the original effectful constructor"
    ((guarded [base,act] "entry.yu" name).isSome)
  let quoted : OriginalFile := ⟨base.path,(src.replace "灯 🐚" "灯 🐚 /*").toUTF8⟩
  must "intentionally conservative: inside a quoted literal the same raw opener is outside this gate"
    ((Ingress.read [quoted,act] "entry.yu" name).isSome && (guarded [quoted,act] "entry.yu" name).isNone)
  let noise : OriginalFile := ⟨"noise.yu","/* not loaded */\n".toUTF8⟩
  must "comment opener in an unloaded original does not change the selected-file scope"
    ((guarded [noise,base,act] "entry.yu" name).isSome)
  let connected : OriginalFile := ⟨base.path,("mod noise;\n\n" ++ src).toUTF8⟩
  must "the same noise bytes are screened once the child is in the original loaded scope"
    ((Ingress.read [connected,act,noise] "entry.yu" name).isSome &&
      (guarded [connected,act,noise] "entry.yu" name).isNone)
  must "similar punctuation separated by whitespace is not the raw block opener"
    (!scansBlockOpen (bytes "/ *") && scansBlockOpen (bytes "灯/* 🐚"))
