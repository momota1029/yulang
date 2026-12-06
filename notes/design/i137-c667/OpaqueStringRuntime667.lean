import OpaqueString667
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def run (m : Mode) (s : String) := scan m s.toList

def main : IO Unit := do
  check "three-quote frame scans through a wrong four-quote run and call-like text"
    (run (.heredoc 3) "\"\"\"\" my fake = r.f (x) \"\"\"next" ==
      ⟨"\"\"\"\" my fake = r.f (x) \"\"\"".toList,"next".toList,.closed⟩)
  check "a four-quote frame treats three quotes as text through EOF"
    (run (.heredoc 4) "雪\"\"\"my fake = r.f (x)" ==
      ⟨"雪\"\"\"my fake = r.f (x)".toList,[],.eof⟩)
  check "normal mode closes on one byte even when another quote follows"
    (run .normal "雪\"\"after" == ⟨"雪\"".toList,"\"after".toList,.closed⟩)
  check "an opaque escape consumes the whole UTF-8 scalar"
    (encode (hop .normal "\\🌱\"".toList).read == [92,240,159,140,177] &&
      (hop .normal "\\🌱\"".toList).rest == ['"'])
  check "end after trailing backslash is still EOF in this recovery-only model"
    (run .normal "x\\" == ⟨"x\\".toList,[],.eof⟩)
  check "unescaped percent leaves the percent and suffix untouched for interpolation"
    (run .normal "α%{ r.f (x) }\"" ==
      ⟨"α".toList,"%{ r.f (x) }\"".toList,.percent⟩)
  check "escaped percent is consumed rather than passed to the interpolation branch"
    (run .normal "\\%x\"y" == ⟨"\\%x\"".toList,"y".toList,.closed⟩)
  check "an escaped first quote is not a close in this opaque frame"
    (run .normal "\\\"x\"y" == ⟨"\\\"x\"".toList,"y".toList,.closed⟩)
