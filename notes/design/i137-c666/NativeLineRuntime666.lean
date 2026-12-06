import NativeLineExtent666
open Dots.I137.C666.DocJudge

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def extent (s : String) (p : Nat) : Option LineExtent :=
  nativeLineExtent s.toUTF8.data.toList p

def main (args : List String) : IO Unit := do
  ensure "the full marker and nine UTF-8 body bytes end before CRLF"
    (extent "--é雪🌱\r\nx" 7 == some ⟨⟨.line,7,9⟩,9,18,18,18⟩)
  ensure "a bare CR remains part of EOF-terminated document text"
    (extent "--雪\r" 5 == some ⟨⟨.line,5,7⟩,7,11,11,11⟩)
  ensure "an immediate LF belongs to neither the marker nor the body"
    (extent "--\n雪" 3 == some ⟨⟨.line,3,5⟩,5,5,5,5⟩)
  ensure "selected strict block opener does not become a line extent"
    (extent "--- \t\r\n本文" 3 == none)
  ensure "an invalid triple prefix is not retried as a two-hyphen line"
    (extent "---東\n" 3 == none)
  ensure "Unicode dash after the two ASCII hyphens stays in the body"
    (extent "--—\r\n" 3 == some ⟨⟨.line,3,5⟩,5,8,8,8⟩)
  if args.length != 1 then throw <| IO.userError "one directory of checked Rust-authored inputs required"
  let dir : System.FilePath := ⟨args.head!⟩
  for name in ["empty-lf", "empty-crlf", "empty-eof", "text-eof", "text-lf", "text-crlf"] do
    let bytes ← IO.FS.readBinFile (dir / name)
    let expected : Nat := if name.startsWith "empty" then 2 else 6
    ensure ("pinned Rust-authored input " ++ name ++ " gives exact local model extents")
      (nativeLineExtent bytes.data.toList 0 == some ⟨⟨.line,0,2⟩,2,expected,expected,expected⟩)
