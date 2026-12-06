import DashMode665
open Dots.I137.C665.DashMode

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let dash := "-- note\n  , y)".toList
  let line : Seen := ⟨"-- note".toList, "\n  , y)".toList⟩
  ensure "selected dash comment leaves original line-break suffix"
    (decide (scan true dash = some line))
  ensure "same raw dash spelling is not admitted when caller mode is off"
    (decide (scan false dash = none))
  ensure "separated minus spellings do not start a dash comment"
    (decide (scan true "- -y".toList = none))
  ensure "ordinary slash mode accepts slash without dash mode"
    (decide (scan false "// c\n2".toList = some ⟨"// c".toList,"\n2".toList⟩))
  let jp := "雪 /* ） \r\nmy next = 0".toList
  let d := found '-' jp
  let s := found '/' jp
  ensure "different preserved marker bytes, same width and untouched CRLF suffix"
    (decide (d.sourceText ≠ s.sourceText ∧ bytes d.sourceText = bytes s.sourceText ∧
      d.rest = "\r\nmy next = 0".toList ∧ s.rest = d.rest))
  ensure "EOF body is exact without inventing a line break"
    (decide (scan true "-- 雪".toList = some ⟨"-- 雪".toList,[]⟩))
