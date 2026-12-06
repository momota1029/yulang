import LiteralRun667
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def run (m : Mode) (s : String) := bodyRun m s.toList

def main (args : List String) : IO Unit := do
  check "a wrong heredoc run does not prematurely expose the apparent method"
    (run (.heredoc 3) "Α\"\"\"\"my x = r.f (y)\"\"\"tail" ==
      ⟨"Α\"\"\"\"my x = r.f (y)\"\"\"".toList,"tail".toList,.closed⟩)
  check "literal normal close after an escaped quote leaves later bytes in the caller"
    (run .normal "前\\\"\"後" == ⟨"前\\\"\"".toList,"後".toList,.closed⟩)
  check "nonempty code handoff is the outcome after a regular prefix and format"
    (run .normal "雪%fmt\"{r.f (x)}\"tail" ==
      ⟨"雪%fmt\"{".toList,"r.f (x)}\"tail".toList,.handoffCode⟩)
  check "same handoff after format is at the proper raw byte coordinate"
    (utf8Width (run .normal "雪%fmt\"{r.f (x)}\"tail").owned == 9)
  check "malformed Unicode blocks the local guard even though closed caller quote remains"
    (run .normal "雪\\u{g}\"tail" ==
      ⟨"雪\\u{g}".toList,"\"tail".toList,.invalidEscape⟩)
  check "proper Unicode lexical escape and ordinary contents can both precede a close"
    (run .normal "\\u{1aF}λ\"tail" == ⟨"\\u{1aF}λ\"".toList,"tail".toList,.closed⟩)
  check "format without brace remains a differentiated stop, not plain EOF"
    (run .normal "雪%fmt\"r.f (x)" ==
      ⟨"雪%fmt\"r.f (x)".toList,[],.missingFormatOpen⟩)
  check "unclosed literal is EOF with the observed body conserved"
    (run (.heredoc 4) "α\"\"\"r.f (x)" ==
      ⟨"α\"\"\"r.f (x)".toList,[],.eof⟩)
  check "large harmless prefix follows the finite path without budget failure"
    ((bodyRun .normal (List.replicate 1024 '🌱' ++ ['"'])).kind == .closed)
  if args.length != 1 then throw (IO.userError "one pinned raw format source")
  let bytes ← IO.FS.readBinFile ⟨args.head!⟩
  let some source := String.fromUTF8? bytes | throw (IO.userError "pinned UTF-8")
  let actual := bodyRun .normal (source.toList.drop 1)
  check "exact pinned authored empty interpolation source leaves its actual caller tail"
    (actual == ⟨"%fmt\"\\}\r\n🌱{}後\"".toList,"tail".toList,.closed⟩)
