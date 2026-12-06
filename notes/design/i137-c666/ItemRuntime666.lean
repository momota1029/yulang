import OriginalItem666
open Dots.I137.C666.Extent

def check (tag : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def within (b : ByteArray) (w : ByteRange) := b.extract w.lo w.hi

def main : List String → IO Unit
  | [file] => do
      let raw ← IO.FS.readBinFile file
      let some txt := String.fromUTF8? raw | throw <| IO.userError "fixture UTF-8"
      let [left, ""] := txt.splitOn "(if else)\n" | throw <| IO.userError "original suffix"
      let before := left ++ "(if"
      let b := before.utf8ByteSize
      check "original reserved-argument raw UTF-8 roundtrip and exact terminal predecessor"
        (raw == (before ++ " else)\n").toUTF8 && b == 1191)
      let some x := fromParts [" "] 0 "else" (b+5) | throw <| IO.userError "unemitted Item"
      let some y := fromParts [" "] 1 "else" (b+5) | throw <| IO.userError "emitted Item"
      check "raw fixture: before emission owns one byte of trivia and four payload bytes"
        (decide (x.remaining = ⟨1191,1192⟩ ∧ x.payload = ⟨1192,1196⟩) &&
          within raw x.remaining == " ".toUTF8 && within raw x.payload == "else".toUTF8)
      check "raw fixture: after emitting trivia the payload remains put and unread starts at 1192"
        (decide (y.remaining = ⟨1192,1192⟩ ∧ y.payload = x.payload ∧ y.leading = x.leading))
      let moved := ("雪" ++ txt).toUTF8
      let some z := fromParts [" "] 1 "else" (b+8) | throw <| IO.userError "shifted Item"
      check "a UTF-8 prefix insertion shifts the model by three bytes without changing raw payload"
        (decide (z = slide 3 y) && within moved z.payload == "else".toUTF8)
      let p := ["  ","/*雪*/","\t"]
      let w := size p + "値".utf8ByteSize + 10
      let some left := fromParts p 1 "値" w | throw <| IO.userError "before middle trivia"
      let some right := fromParts p 2 "値" w | throw <| IO.userError "after middle trivia"
      check "emitting the one multibyte trivia part shifts only the unread start by seven bytes"
        (decide (right.remaining.lo = left.remaining.lo+7 ∧
          right.payload = left.payload ∧ right.remaining.hi = left.remaining.hi))
      check "out-of-range part counts and insufficient successors reject rather than truncate"
        (decide (fromParts [" "] 2 "else" 10 = none ∧ fromParts [" "] 0 "else" 4 = none))
      check "equal-width trivia cannot authenticate its raw text"
        (decide (fromParts [" "] 0 "else" 10 = fromParts ["\t"] 0 "else" 10) &&
           " ".toUTF8 != "\t".toUTF8)
  | _ => throw <| IO.userError "expected reserved-argument fixture"
