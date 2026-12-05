import Std
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

private def tokens649 : List String :=
  ["", "a", "境", "🙂", "\n", "\n境", "🙂\n", "a\nb", "a\n\nb", "\n\n", "a\n\n\n"]

private def tuples649 : Nat → List (List String)
  | 0 => [[]]
  | n+1 => tokens649.flatMap (fun h => (tuples649 n).map (h::·))

private def wire649 (bs : List String) : String := String.intercalate "\n\n" bs ++ "\n"

private def count649 (s : String) : Nat :=
  let withStart := '\n' :: s.toList
  ((withStart.zip (withStart.drop 1)).filter
    (fun (a,b) => a == '\n' && b == '\n')).length

private def clean649 (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "\n" && !s.endsWith "\n" && ((s.splitOn "\n\n").length == 1)

private def demand649 (b : Bool) (why : String) : IO Unit :=
  unless b do throw (IO.userError why)

def main : IO Unit := do
  let all := (List.range 5).drop 1 |>.flatMap tuples649
  let mut cleanByWord : Std.HashMap (Nat × String) (List String) := {}
  let mut aliases := 0
  for seq in all do
    let w := wire649 seq
    let p := (seq.map (blockPenalty649 ∘ String.toList)).sum
    demand649 (count649 w == seq.length-1+p) ("separator accounting failed: " ++ reprStr seq)
    demand649 ((p == 0) == seq.all clean649) ("separator trace classification failed: " ++ reprStr seq)
    if seq.all clean649 then
      if let some other := cleanByWord[(seq.length,w)]? then
        demand649 (other == seq) ("distinct clean partitions normalize equally: " ++ reprStr seq)
      cleanByWord := cleanByWord.insert (seq.length,w) seq
    if seq.length != 1 && seq.any (· == "") then
      demand649 (p > 0) ("empty block discarded its penalty: " ++ reprStr seq)
  for seq in all do
    if let some p := cleanByWord[(seq.length,wire649 seq)]? then
      demand649 (p == seq) ("same-count malformed partition aliases a clean word: " ++ reprStr seq)
      aliases := aliases + 1
  demand649 (wire649 ["a","境"] == wire649 ["a\n\n境"])
    "expected unequal-cardinality raw alias was not represented"
  demand649 (wire649 ["a\n","境"] == wire649 ["a","\n境"] &&
      blockPenalty649 "a\n".toList > 0 && blockPenalty649 "\n境".toList > 0)
    "expected equal-cardinality triple-LF raw alias was not represented"
  IO.println s!"PASS {all.length} padded words; {aliases} clean-key matches; UTF-8, overlaps, empty blocks, and two out-of-scope alias controls"
