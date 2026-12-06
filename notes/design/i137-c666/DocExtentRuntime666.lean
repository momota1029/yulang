import DocExtent666
open Dots.I137.C666.DocJudge

def test (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def main : IO Unit := do
  test "CRLF is preserved whole after Japanese body"
    (decide (splitPhysical "雪\r\n次".toList = ("雪".toList,"\r\n次".toList)))
  test "bare CR is retained as text until a later physical LF"
    (decide (splitPhysical "雪\r東\n次".toList = ("雪\r東".toList,"\n次".toList)))
  test "bare CR at EOF remains body, not a physical line separator"
    (decide (splitPhysical "雪\r".toList = ("雪\r".toList,[])))
  test "UTF-8 body width excludes either physical break byte"
    (decide (lineExtent "--雪\r\n次".toList 40 = some ⟨⟨.line,40,42⟩,42,45,45,45⟩))
  test "bare CR between two multibyte scalars contributes one byte to the body"
    (decide (lineExtent "--雪\r東\n次".toList 40 = some ⟨⟨.line,40,42⟩,42,49,49,49⟩))
  test "valid block opener cannot be reinterpreted as a line document extent"
    ((lineExtent "---\n雪".toList 40).isNone)
