import FormatOwner667
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def fmt (s : String) := splitFormat s.toList

def main (args : List String) : IO Unit := do
  check "raw quote run and CRLF remain inside format text"
    (fmt "\"\"\"\r\n{body" == ⟨"\"\"\"\r\n".toList,['{'],"body".toList⟩)
  check "backslash does not escape the opening brace in raw format text"
    (fmt "\\{body" == ⟨['\\'],['{'],"body".toList⟩)
  check "native Unicode brace lookalike does not open interpolation code"
    (fmt "｛x{body" == ⟨"｛x".toList,['{'],"body".toList⟩)
  check "percent and closing brace remain raw before first opening brace"
    (fmt "%y}a{b" == ⟨"%y}a".toList,['{'],"b".toList⟩)
  check "fake call without a brace stays raw to EOF"
    (fmt "x\"r.f (fake)\r\n" == ⟨"x\"r.f (fake)\r\n".toList,[],[]⟩)
  check "exact opening brace is one byte after six Unicode UTF-8 bytes"
    (("é🌱{x".toUTF8.data.toList.takeWhile formatKeepByte).length == 6 &&
      utf8Width ((fmt "é🌱{x").rawText ++ (fmt "é🌱{x").brace) == 7)
  if args.length != 1 then throw (IO.userError "one downloaded format fixture needed")
  let bytes ← IO.FS.readBinFile ⟨args.head!⟩
  let some src := String.fromUTF8? bytes | throw (IO.userError "checked UTF-8 source")
  let k := splitFormat (src.toList.drop 2)
  check "exact Rust-authored interpolation literal retains raw format text"
    (src.toList.take 2 == ['"','%'] && k.rawText == "fmt\"\\}\r\n🌱".toList)
  check "the handed-off child starts after the same authentic format brace"
    (k.brace == ['{'] && k.body == "}後\"tail".toList && utf8Width k.rawText == 12)
