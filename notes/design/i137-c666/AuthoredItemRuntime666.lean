import AuthoredItem666
open Dots.I137.C666.Extent

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def main : List String → IO Unit
  | [file] => do
    let raw ← IO.FS.readBinFile file
    let some x := certifySlice raw [] [" "] "else" 1196 | throw <| IO.userError "original"
    let some y := certifySlice raw [" "] [] "else" 1196 | throw <| IO.userError "emitted"
    check "independently match the literal archived else Item under both emission states"
      (decide (x.physical = ⟨1191,1196⟩ ∧ x.remaining = ⟨1191,1192⟩ ∧
        y.remaining = ⟨1192,1192⟩ ∧ x.payload = y.payload))
    check "wrong bytes of the same length do not authenticate a leading slice"
      (decide (certifySlice raw [] ["\t"] "else" 1196 = none))
    check "wrong successor, oversized successor, or underflow reject"
      (decide (certifySlice raw [] [" "] "else" 1197 = none ∧
        certifySlice raw [] [" "] "else" (raw.size+1) = none ∧
        certifySlice raw [] [" "] "else" 4 = none))
    let bytes := "雪".toUTF8 ++ raw
    check "literal byte prefix relocation certifies the moved window"
      (decide (certifySlice bytes [] [" "] "else" 1199 = some (slide 3 x)))
    let some alt := certifySlice raw [] [] " else" 1196 | throw <| IO.userError "alternate partition"
    check "an exact local byte match alone does not select the actual payload owner"
      (decide (alt.physical = x.physical ∧ alt.payload ≠ x.payload))
    let damaged := (ByteArray.mk #[255]) ++ raw
    check "a local certificate is not validation of the entire original UTF-8 file"
      (decide (certifySlice damaged [] [" "] "else" 1197 =
        some (slide 1 x)) && (String.fromUTF8? damaged).isNone)
  | _ => throw <| IO.userError "expected archived fixture"
