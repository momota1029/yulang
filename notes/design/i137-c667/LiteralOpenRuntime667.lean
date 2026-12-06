import LiteralOpen667
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def parseLocal (s : String) := fromOpener s.toList

def main (args : List String) : IO Unit := do
  check "Unicode typographic opener is not an ASCII literal candidate"
    (parseLocal "“fake r.f (x)”" == none)
  check "adjacent ASCII quotes represent a locally complete empty normal string"
    (parseLocal "\"\"tail" == some ⟨"\"\"".toList,"tail".toList,.closed⟩)
  check "three-quote opener does not lose a fourth quote in a later rejected run"
    (parseLocal "\"\"\"a\"\"\"\" r.f (x) \"\"\"tail" ==
      some ⟨"\"\"\"a\"\"\"\" r.f (x) \"\"\"".toList,"tail".toList,.closed⟩)
  check "four-quote opener requires the later whole four-quote close"
    (parseLocal "\"\"\"\"a\"\"\" r.f (x) \"\"\"\"tail" ==
      some ⟨"\"\"\"\"a\"\"\" r.f (x) \"\"\"\"".toList,"tail".toList,.closed⟩)
  check "after choosing opener, a nonempty interpolation exits before its code body"
    (parseLocal "\"abc%f{r.f (x)}\"tail" ==
      some ⟨"\"abc%f{".toList,"r.f (x)}\"tail".toList,.handoffCode⟩)
  if args.length != 1 then throw (IO.userError "one exact authored source required")
  let bytes ← IO.FS.readBinFile ⟨args.head!⟩
  let raw := bytes.data.toList
  let some s := String.fromUTF8? ((raw.drop 1173).toByteArray) |
    throw (IO.userError "actual opener candidate must begin at UTF-8 boundary")
  let some out := parseLocal s | throw (IO.userError "actual opener candidate must be recognized")
  let owned := encode out.owned
  check "exact authored quoted receiver owns [1173,1186) as native bytes"
    (out.kind == .closed && owned == ("\"場 ). 🌸\"".toUTF8.data.toList) &&
      owned.length == 13 && (raw.drop 1173).take 13 == owned)
  check "the counterfeit dot marker falls strictly inside that owned window"
    ((owned.drop 5).take 2 == [41,46] && (raw.drop 1178).take 2 == [41,46])
  check "the later literal closing-punctuation candidate remains outside the string"
    (encode out.rest == raw.drop 1186 &&
      (raw.drop 1187).take 8 == ").render".toUTF8.data.toList)
