import QuoteWidth667
open Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def width (s : String) : Nat := rawQuoteRun s.toUTF8.data.toList

def main : IO Unit := do
  check "two ASCII quotes leave a normal opener and a possible close"
    (consumeOpener (width "\"\"雪") == some (1,.normal) &&
      acceptedClose .normal 1 == some 1)
  check "three ASCII quotes are consumed as a maximal heredoc opener"
    (consumeOpener (width "\"\"\"雪") == some (3,.heredoc 3))
  check "a fourth ASCII quote is part of the opener width rather than a partial close"
    (consumeOpener (width "\"\"\"\"雪") == some (4,.heredoc 4))
  check "four quotes are not a three-quote heredoc terminator"
    (acceptedClose (.heredoc 3) (width "\"\"\"\"東") == none &&
      opaqueReadWidth (.heredoc 3) 4 == 4)
  check "a shorter positive run is opaque content for a larger heredoc"
    (acceptedClose (.heredoc 4) (width "\"\"\"東") == none &&
      opaqueReadWidth (.heredoc 4) 3 == 3)
  check "the exact run closes the heredoc without reading following Unicode"
    (acceptedClose (.heredoc 3) (width "\"\"\"🌱") == some 3)
  check "Unicode typographic quotes are not ASCII delimiter bytes"
    (consumeOpener (width "“\"") == none && width "”\"" == 0)
  check "ordinary string uses only the first byte of a positive quote run"
    (acceptedClose .normal (width "\"\"\"\"") == some 1)
