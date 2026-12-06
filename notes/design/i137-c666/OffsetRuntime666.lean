import RustOffset666
open Dots.I137.C666.DocJudge

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def offset (s : String) : Option Nat := rustByteOffset s.toUTF8.data.toList

def main : IO Unit := do
  ensure "two, three and four byte scalars before CRLF give offset nine"
    (offset "é雪🌱\r\nx" == some 9)
  ensure "bare CR remains before a later physical LF"
    (offset "雪\r東\n後" == some 7)
  ensure "EOF after CR is not a physical line break"
    (offset "雪\r" == none)
  ensure "LF after a four-byte scalar is offset four"
    (offset "🌱\n東" == some 4)
  ensure "CRLF immediately at cursor returns zero without underflow"
    (offset "\r\n雪" == some 0)
  ensure "only the CR directly before the LF is removed from the body"
    (offset "x\r\r\n" == some 2)
