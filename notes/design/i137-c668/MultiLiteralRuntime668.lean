import MultiLiteral668
import BindingHead667
open Dots.I137.C668 Dots.I137.C667.Mask

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bs (s : String) : List UInt8 := s.toUTF8.data.toList

def allZones (s : String) : Option (List Range) :=
  multiMasks (bs s)

def extract (raw : List UInt8) (xs : List Range) : List (List UInt8) :=
  xs.map (fun x => (raw.drop x.lo).take (x.hi-x.lo))

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let quoted ← IO.FS.readBinFile ⟨args[0]!⟩
  let d : System.FilePath := ⟨args[1]!⟩
  let reserved ← IO.FS.readBinFile (d / "reserved-argument.yu")
  let extra ← IO.FS.readBinFile (d / "extra-space.yu")
  let block ← IO.FS.readBinFile (d / "open-block-comment.yu")
  let line ← IO.FS.readBinFile (d / "line-comment.yu")
  let q := quoted.data.toList
  let expected : List Range := [⟨1173,1186⟩]
  check "unchanged quoted original retains its sole literal at exact byte range 1173..1186"
    (multiMasks q == some expected)
  check "unchanged reserved and extra-space originals are both lexical-only positives"
    (multiMasks reserved.data.toList == some [] && multiMasks extra.data.toList == some [])
  check "unchanged open-block and line-comment originals fail clean terminal traversal"
    (multiMasks block.data.toList == none && multiMasks line.data.toList == none)
  let text := "my spare = true\nmy x = (r \"中).\" \"β).\").f (a)\n"
  let raw := bs text
  let some zones := allZones text | throw (IO.userError "multiple literal traversal")
  check "two literals survive with the same carried closing-parenthesis stack"
    (zones.length == 2 && automaticMasks raw == none)
  check "UTF-8 and fake markers are extracted from their exact original bytes"
    (extract raw zones == [bs "\"中).\"",bs "\"β).\"" ])
  check "malformed closing bracket after the second literal cannot escape the carried stack"
    (allZones "my x = (r \"中\" \"β\"]).f (a)\n" == none)
  check "unfinished third literal refuses the whole traversal, not two apparently safe masks"
    (allZones "my x = (r \"a\" \"b\" \"c).f (a)\n" == none)
  check "unsupported tilde opener inside the line is rejected at the real boundary"
    (allZones "my x = (r ~\"middle\").f (a)\n" == none)
  check "a quote inside a block comment is not reclassified as a literal"
    (allZones "my x = (r /* \"ignored\" */).f (a)\n" == none)
  check "a completed quote does not clear a subsequent unclosed block comment"
    (allZones "my x = (r \"ok\" /* x).f (a)\n" == none)
  check "closing text inside a first literal cannot discharge the actual bracket stack"
    (allZones "my x = (r \")\" \"b\".f (a)\n" == none)
  let empty := "my x = (r \"\" \"b\").f (a)\n"
  let some ez := allZones empty | throw (IO.userError "empty quote control")
  check "empty normal literal has two physical bytes, not a zero-width mask"
    (extract (bs empty) ez == [bs "\"\"",bs "\"b\""])
