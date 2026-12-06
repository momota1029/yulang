import SelectedLiteral667
open Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  check "first live normal string is derived in exact terminal bytes"
    (firstPlainMask (bytes "my x = \"α\"\n") == some ⟨7,11⟩)
  check "same spelling under a line comment cannot supply a literal mask"
    (firstPlainMask (bytes "// my x = \"α\"\n") == none)
  check "prior open block prevents a terminal string-looking mask"
    (firstPlainMask (bytes "/* earlier\nmy x = \"α\"\n") == none)
  check "earlier UTF-8 shifts the absolute origin by full byte length"
    (firstPlainMask (bytes "// 雪\nmy x = \"α\"\n") == some ⟨14,18⟩)
  check "this first-normal-opener route deliberately declines heredoc mode"
    (firstPlainMask (bytes "my x = \"\"\"α\"\"\"\n") == none)
  check "a malformed escape does not establish a clean mask from the first opener"
    (firstPlainMask (bytes "my x = \"\\u{g}\"\n") == none)
  if args.length ≠ 1 then throw (IO.userError "one pinned original fixture")
  let b ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := b.data.toList
  let some r := firstPlainMask raw | throw (IO.userError "authored source lacked represented first plain mask")
  check "the quoted-punctuation mask is resolved without a supplied opener offset"
    (r == ⟨1173,1186⟩)
  check "after deriving that mask, the authentic raw punctuation candidates reduce to one"
    (candidates raw [41,46] == [1178,1187] && clearCandidates raw [41,46] [r] == [1187])
