import UnicodeBytes667
open Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def ev (s : String) (origin : Nat) : List PartRange :=
  localEvents (unicodeBody .normal s.toList) origin

def main : IO Unit := do
  check "ASCII hexdigits stop before a fullwidth digit without part of its UTF-8 bytes"
    ("123a５}".toUTF8.data.toList.takeWhile rawHex == [49,50,51,97])
  check "native raw detector does not accept Unicode letters as ASCII hex"
    ("αF".toUTF8.data.toList.takeWhile rawHex == [])
  check "four-byte scalar produces full error extent between one-byte hex and brace"
    (ev "1🌱}" 10 == [⟨.hex,10,11⟩,⟨.error,11,15⟩,⟨.brace,15,16⟩])
  check "two-byte scalar error has a following zero-width missing brace at the caller quote"
    (ev "λ\"tail" 9 == [⟨.error,9,11⟩,⟨.missingClose,11,11⟩])
  check "immediate empty brace has missing hex before consuming exactly one brace byte"
    (ev "}tail" 6 == [⟨.missingHex,6,6⟩,⟨.brace,6,7⟩])
  check "two independent missing slots may share the same EOF point"
    (ev "" 14 == [⟨.missingHex,14,14⟩,⟨.missingClose,14,14⟩])
  check "percent is not in the escape's owned byte events"
    (ev "1%fmt" 12 == [⟨.hex,12,13⟩,⟨.missingClose,13,13⟩])
  check "malformed EOF has error followed by one local missing brace, not two"
    (ev "🌱" 20 == [⟨.error,20,24⟩,⟨.missingClose,24,24⟩])
