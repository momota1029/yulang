import LabelDecode664
open Dots.I134.C664

def ensure (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"PASS {label}" else throw <| IO.userError label

def readLiteralField (path : String) : IO ByteArray := do
  let bs ← IO.FS.readBinFile path
  let some str := String.fromUTF8? bs | throw <| IO.userError "expected UTF-8 fixture"
  let [_, decl] := str.splitOn "\nmy j(k: e) = {" | throw <| IO.userError "expected one recursion"
  let [n, _] := decl.splitOn ": j k}\n" | throw <| IO.userError "expected one written field"
  pure n.toUTF8

def main : List String → IO Unit
  | [before, after] => do
    let a ← readLiteralField before
    let b ← readLiteralField after
    ensure "both original prelude byte snippets write the same recursive label"
      (a == "n".toUTF8 && b == a)
    ensure "C663 recorded code 111 decodes to independently read original field"
      ((decodeLabel 111).map String.toUTF8 == some a)
    ensure "empty string has code zero" (decodeLabel 0 == some "")
    ensure "positive code with zero low digit is rejected" (decode 257 == none)
    ensure "positive code with internal zero digit is rejected" (decode (257*257+111) == none)
    ensure "every byte digit round trips, including zero and 255"
      ((List.range 256).all (fun n => decode (n+1) == some [UInt8.ofNat n]))
    ensure "valid numeric digit 256 is invalid UTF-8" (decodeLabel 256 == none)
    ensure "valid multibyte label has exact code inverse"
      (decodeLabel (originalLabelFormula "雪🌱") == some "雪🌱")
    let rawNfd := "e" ++ String.singleton (Char.ofNat 0x301)
    ensure "composed and decomposed bytes are distinct and both recover exactly"
      (originalLabelFormula "é" != originalLabelFormula rawNfd &&
       decodeLabel (originalLabelFormula "é") == some "é" &&
       decodeLabel (originalLabelFormula rawNfd) == some rawNfd)
  | _ => throw <| IO.userError "expected before and after files"
