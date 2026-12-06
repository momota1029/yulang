import DeclaredOperation671

open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask

private def check (label : String) (v : Bool) : IO Unit :=
  if v then IO.println s!"PASS {label}" else throw (IO.userError label)

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected original snippet fixture directory")
  let dir := System.FilePath.mk dir
  let a := (← IO.FS.readBinFile (dir/"flip-act.yu")).data.toList
  let b := (← IO.FS.readBinFile (dir/"flip-body.yu")).data.toList
  let f := bytes "flip"
  let o := bytes "coin"
  let w : Range := ⟨30,42⟩
  check "body follows a byte-counted UTF-8 prefix and its declaration is read without an external key table"
    (readAct a == some ⟨f,o⟩ && originalSlice b w == bytes "flip::coin()" &&
      fromDeclaredAct a b w f o)
  check "all four physical family and operation name intervals extract their exact original bytes"
    (originalSlice a ⟨4,8⟩ == f && originalSlice a ⟨18,22⟩ == o &&
      originalSlice b ⟨30,34⟩ == f && originalSlice b ⟨36,40⟩ == o)
  check "same declared family with a different operation spelling cannot authorize the original call"
    (!fromDeclaredAct (bytes "act flip:\n    our bulb: () -> bool\n") b w f o)
  check "same operation spelling under a different declared family cannot authorize the original call"
    (!fromDeclaredAct (bytes "act flop:\n    our coin: () -> bool\n") b w f o)
  check "a private member spelling does not stand for this public operation declaration"
    (!fromDeclaredAct (bytes "act flip:\n    my coin: () -> bool\n") b w f o)
  check "unconsumed duplicate signature is not an exact one-declaration input"
    ((readAct (a ++ bytes "    our coin: () -> bool\n")).isNone)
  check "a retimed source substring still cannot consume a receipt for the original family"
    (!fromDeclaredAct a b ⟨w.lo+1,w.hi⟩ f o)
  check "body of pure true and the same exact declaration cannot assert an operation"
    (!fromDeclaredAct a (bytes "true") ⟨0,4⟩ f o)
