import OpaqueTape668
open Dots.I137.C668 Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

def visibleZones (s : String) : Option (List (OpaqueKind × List UInt8)) :=
  let raw := bytes s
  (maskTape raw).map (List.map (fun z => (z.kind,(raw.drop z.range.lo).take (z.range.hi-z.range.lo))))

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let quoted ← IO.FS.readBinFile ⟨args[0]!⟩
  let d : System.FilePath := ⟨args[1]!⟩
  let file ← IO.FS.readBinFile (d / "open-block-comment.yu")
  check "original quoted tape keeps quote provenance at unchanged UTF-8 offsets"
    (maskTape quoted.data.toList == some [⟨.quote,⟨1173,1186⟩⟩])
  check "original cross-line open block still fails upstream of local masks"
    (maskTape file.data.toList == none)
  check "quotes and delimiter lookalikes inside closed nested comments are not parsed as code"
    (visibleZones "my x = (r /* 雪\"). /* (= β */ ()) */ \"b).\").f (a)\n" ==
      some [(.block,bytes "/* 雪\"). /* (= β */ ()) */"),(.quote,bytes "\"b).\"" )])
  check "comment spellings inside quotes are kept as text and cannot start comments"
    (visibleZones "my x = (r \"/* β ). */\").f (a)\n" ==
      some [(.quote,bytes "\"/* β ). */\"")])
  check "closing parentheses inside comments cannot repair an actually unclosed receiver"
    (visibleZones "my x = (r /* )) */.f (a)\n" == none)
  check "nested block can shield its own quote without hiding following normal quote"
    (visibleZones "my x = (r /* \" */ \"ok\").f (a)\n" ==
      some [(.block,bytes "/* \" */"),(.quote,bytes "\"ok\"")])
  check "open outer comment after nested close refuses the whole tape"
    (visibleZones "my x = (r /* /* a */).f (a)\n" == none)
  check "scope excludes trailing line comment, even if it has a visually complete call"
    (visibleZones "my x = true // (r).f (a)\n" == none)
  check "opaque atom before a bracket does not change pending outer bracket"
    (visibleZones "my x = [ \"a\" /* ] */ ]\n" ==
      some [(.quote,bytes "\"a\""),(.block,bytes "/* ] */")])
  check "tilde opener is refused from the unsliced tape rather than split before the quote"
    (visibleZones "my x = (r ~\"a\").f (a)\n" == none)
  check "adjacent completed comments retain distinct physical owners"
    (visibleZones "my x = (r /*a*//*b*/).f (a)\n" ==
      some [(.block,bytes "/*a*/"),(.block,bytes "/*b*/")])
