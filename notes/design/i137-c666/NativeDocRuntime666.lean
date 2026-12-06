import NativeDocMarker666
open Dots.I137.C666.DocJudge

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def raw (s : String) : List UInt8 := s.toUTF8.data.toList

def main : IO Unit := do
  let p : Position := .lineStart 0
  ensure "native ASCII marker plus CRLF gives the same three-byte block"
    (decide (fromBytePrefix (raw "---\t \r\n雪") 75 p = some ⟨.blockOpen,75,78⟩))
  ensure "Unicode dash is not an ASCII opener"
    ((fromBytePrefix (raw "—--\n雪") 75 p).isNone)
  ensure "Unicode dash after two ASCII markers is body rather than a third marker byte"
    (decide (fromBytePrefix (raw "--—\n雪") 75 p = some ⟨.line,75,77⟩))
  ensure "Unicode fullwidth space is not strict horizontal suffix trivia"
    ((fromBytePrefix (raw "---　\n") 75 p).isNone)
  ensure "already-owned one-byte hyphen leaves two bytes of strict opener"
    (decide (partsFromBytes (raw "-") (raw "--\n") 75 p = some ⟨⟨.blockOpen,75,78⟩,2⟩))
  ensure "a non-ASCII owned dash is rejected, not truncated to an empty prefix"
    ((partsFromBytes (raw "—") (raw "--\n") 75 p).isNone)
