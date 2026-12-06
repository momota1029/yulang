import MissingChoice666
open Dots.I137.C666.Extent I137Observer662

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def main : List String → IO Unit
  | [p] => do
    let raw ← IO.FS.readBinFile p
    let some txt := String.fromUTF8? raw | throw <| IO.userError "UTF-8"
    let [pre, ""] := txt.splitOn "(if else)\n" | throw <| IO.userError "terminal form"
    let start := (pre ++ "(if").utf8ByteSize
    let some x := fromParts [" "] 0 "else" (start+5) | throw <| IO.userError "unemitted"
    let some y := fromParts [" "] 1 "else" (start+5) | throw <| IO.userError "emitted"
    let target : Span := ⟨pre.utf8ByteSize, raw.size-1⟩
    let narrow : Span := ⟨x.payload.lo,x.payload.hi⟩
    let before := some [missingAtPoint none (selectedPoint (.ordinary x))]
    let after := some [missingAtPoint none (selectedPoint (.ordinary y))]
    check "complete fixture argument window catches either ordinary marker"
      (!recoverySafe before target 7 && !recoverySafe after target 7)
    check "using payload-only window can lose the leading marker"
      (recoverySafe before narrow 7 && !recoverySafe after narrow 7)
    check "moving fence coordinate without ordinary rebase is an independent choice"
      (selectedPoint (.boundary 1100) == 1100 &&
       selectedPoint (moveEdge 3 (.boundary 1100)) == 1103)
    check "same root rejects even a boundary point elsewhere; unknown is not an invented owner"
      (!recoverySafe (some [missingAtPoint (some 7) 1100]) target 7 &&
       recoverySafe (some [missingAtPoint none 1100]) target 7)
  | _ => throw <| IO.userError "expected reserved-argument fixture"
