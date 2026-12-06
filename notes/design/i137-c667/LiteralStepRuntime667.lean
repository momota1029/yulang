import LiteralStep667
open Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def here (m : Mode) (s : String) := literalStep m s.toList

def main : IO Unit := do
  check "isolated semantic closing quote after malformed escape remains for the owner"
    (here .normal "\\\"tail" == ⟨['\\'],"\"tail".toList,.invalidEscape⟩)
  check "normal escaped quote followed by another quote advances without consuming the close"
    (here .normal "\\\"\"tail" == ⟨"\\\"".toList,"\"tail".toList,.advance⟩)
  check "Unicode escape consumes its brace without exposing the caller quote"
    (here .normal "\\u{1aF}\"tail" == ⟨"\\u{1aF}".toList,"\"tail".toList,.advance⟩)
  check "malformed Unicode escape stops with raw payload kept and caller percent untouched"
    (here .normal "\\u{g%fmt" == ⟨"\\u{g".toList,"%fmt".toList,.invalidEscape⟩)
  check "quote within raw format cannot end the selected string even with synthetic empty child"
    (here .normal "%fmt\"{}tail" == ⟨"%fmt\"{}".toList,"tail".toList,.advance⟩)
  check "nonempty interpolation body is handed off including a call-looking expression"
    (here .normal "%fmt\"{r.f (x)}\"tail" == ⟨"%fmt\"{".toList,"r.f (x)}\"tail".toList,.handoffCode⟩)
  check "missing opening brace is a format stop rather than a closing literal"
    (here .normal "%fmt\"r.f (x)" == ⟨"%fmt\"r.f (x)".toList,[],.missingFormatOpen⟩)
  check "whole wrong-width run advances without creating a closing subrun"
    (here (.heredoc 3) "\"\"\"\"r.f (x)" == ⟨"\"\"\"\"".toList,"r.f (x)".toList,.advance⟩)
