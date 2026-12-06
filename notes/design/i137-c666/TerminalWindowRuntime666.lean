import TerminalWindow666
open Dots.I137.C666.TerminalWindow

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def native (s : String) : Option (Nat × Nat) := window s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  ensure "a fixture without its final LF is outside the observer shape" (native "my x" == none)
  ensure "a consecutive final pair of LFs has an empty last body" (native "x\n\n" == none)
  ensure "an initial LF stays in the prefix and does not move the end" (native "\nabc\n" == some (1,4))
  ensure "UTF-8 width rather than scalar count sets both physical endpoints"
    (native "雪\né🌱\n" == some (4,10))
  ensure "the CR byte remains between the last body character and terminal LF"
    (native "雪\né🌱\r\n" == some (4,11))
  if args.length != 1 then throw <| IO.userError "one authenticated fixture folder required"
  let dir : System.FilePath := ⟨args.head!⟩
  let fixtures : List (String × (Nat × Nat)) := [
    ("reserved-argument", (1145,1197)), ("open-block-comment", (1148,1205)),
    ("extra-space", (1145,1203))]
  for (name,expected) in fixtures do
    let raw ← IO.FS.readBinFile (dir / (name ++ ".yu"))
    ensure ("exact pinned " ++ name ++ " terminal physical window")
      (window raw.data.toList == some expected)
