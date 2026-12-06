import AuthoredBody670
open Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask Dots.I134.C667

def bs (s : String) : Bytes := s.toUTF8.data.toList

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

def main : IO Unit := do
  let pre := bs "雪\n"
  let verb := bs "flip::coin()"
  let f := bs "flip"
  let o := bs "coin"
  let alt := bs "toss"
  let raw := pre ++ verb ++ [10]
  let start := pre.length
  let spot : Range := ⟨start,start+verb.length⟩
  let actual : Body := .direct0 f o
  check "UTF-8 prefix moves physical offsets by bytes, not scalar count"
    (start == 4 && fromOriginal raw spot == some actual &&
      originalSlice raw ⟨start,start+f.length⟩ == f &&
      originalSlice raw ⟨start+f.length+2,start+f.length+2+o.length⟩ == o)
  check "a source-level zero-argument name selects the exact existing kernel operation"
    (checkKnownBody raw spot [(builtOperation f o).key] actual &&
      !checkKnownBody raw spot [(builtOperation f alt).key] actual)
  check "display projection forgets operation identity but exact singleton does not"
    (familyRow (bodyRow actual) == familyRow (bodyRow (.direct0 f alt)) &&
      bodyRow actual != bodyRow (.direct0 f alt))
  check "pure true produces the empty row, never the direct operation row"
    (fromOriginal (bs "true") ⟨0,4⟩ == some .pureTrue &&
      bodyRow (.pureTrue : Body) == [] &&
      !checkKnownBody raw spot [] (.pureTrue : Body))
  check "unknown spelling, trailing tokens, nonzero arguments and incomplete call are not silently pure"
    (["flip::coin","flip::coin(1)","flip::coin() tail","false"].all
      (fun t => (readBareBody (bs t)).isNone))
  check "shifted byte span cannot authorize the original written operation; invalid and widened spans reject"
    (!checkKnownBody raw ⟨start+1,spot.hi⟩ [(builtOperation f o).key] actual &&
      (fromOriginal raw ⟨start,spot.hi+1⟩).isNone &&
      (fromOriginal raw ⟨start,start⟩).isNone &&
      (fromOriginal raw ⟨start,raw.length+1⟩).isNone)
