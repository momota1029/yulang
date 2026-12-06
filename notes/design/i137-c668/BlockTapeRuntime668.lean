import BlockTape668
open Dots.I137.C668 Dots.I137.C666.DocJudge

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def splitText (s : String) : Option (String × String) :=
  (completeBlock s.toList).map (fun (a,b) => (String.ofList a,String.ofList b))

def main : IO Unit := do
  check "minimal block has two opening and two closing bytes"
    (splitText "/**/tail" == some ("/**/","tail"))
  check "nested block closes only at the matching outer delimiter"
    (splitText "/* outer /* inner */ more */tail" == some ("/* outer /* inner */ more */","tail"))
  check "only the first complete block is owned"
    (splitText "/* A *//* B */tail" == some ("/* A */","/* B */tail"))
  check "closing inner block alone does not make the outer block complete"
    (splitText "/* outer /* inner */" == none)
  check "overlapping opener asterisk is not recycled as a closer"
    (splitText "/*/" == none)
  check "ordinary slash and stars do not start a nested transition"
    (splitText "/* / ** */x" == some ("/* / ** */","x"))
  check "quotes and bogus call text in a block body need no literal interpretation"
    (splitText "/* \"雪). \" */.f" == some ("/* \"雪). \" */",".f"))
  let src := "/* 雪 /* β */ 猫 */附"
  let some (a,b) := completeBlock src.toList | throw (IO.userError "UTF-8 block")
  let bytes := src.toUTF8.data.toList
  check "native byte cuts account for both three-byte and two-byte characters"
    (bytes.take (utf8Width a) == "/* 雪 /* β */ 猫 */".toUTF8.data.toList &&
      bytes.drop (utf8Width a) == "附".toUTF8.data.toList && b == ['附'])
  check "line endings in this nonfenced local body are ordinary content"
    (splitText "/* hi\r\nthere */tail" == some ("/* hi\r\nthere */","tail"))
