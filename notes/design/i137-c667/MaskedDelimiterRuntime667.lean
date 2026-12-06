import MaskedDelimiter667
open Dots.I137.C667.Mask Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def main (args : List String) : IO Unit := do
  let region : Range := ⟨10,20⟩
  check "an exact nonempty interval owned by a literal is an inside candidate"
    (classify region ⟨12,15⟩ == .inside)
  check "left and right adjacency are disjoint under half-open ranges"
    (classify region ⟨8,10⟩ == .outside && classify region ⟨20,21⟩ == .outside)
  check "straddling the boundary is neither inside nor outside"
    (classify region ⟨19,21⟩ == .crossing && classify region ⟨9,21⟩ == .crossing)
  check "bad escape does not establish a clean literal mask"
    (completeLiteralRange 10 "\"\\u{g}\"tail" == none)
  check "delegated code does not establish a complete literal mask"
    (completeLiteralRange 10 "\"%f{r.f (x)}\"tail" == none)
  check "empty needle does not create one candidate for every byte"
    (candidates [41,46] [] == [])
  if args.length != 1 then throw (IO.userError "one exact authored source required")
  let b ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := b.data.toList
  let some s := String.fromUTF8? ((raw.drop 1173).toByteArray) |
    throw (IO.userError "exact opener candidate does not start on a UTF-8 boundary")
  let some mask := completeLiteralRange 1173 s | throw (IO.userError "local literal model cannot supply a range")
  check "unmasked authored fixture has exactly two punctuation candidates"
    (candidates raw [41,46] == [1178,1187])
  check "masking the completed literal leaves only the later raw punctuation candidate"
    (mask == ⟨1173,1186⟩ && outsideCandidates raw [41,46] mask == [1187])
