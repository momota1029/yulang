import FiberCheck668
open Dots.I134.C668 Dots.I134.C667 Yulang.Effects Yulang.RowFlowSchemes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def main : IO Unit := do
  let family := familyOccurrence (call 0)
  check "two operation keys differ while family arguments and repeated barriers agree"
    (call 0 != call 1 && familyOccurrence (call 0) == familyOccurrence (call 1))
  check "each incompatible sink separately admits the requested family fiber"
    ((pick familyOccurrence (defaultOperation 0) family [[call 0]]).isSome &&
      (pick familyOccurrence (defaultOperation 0) family [[call 1]]).isSome)
  check "both exact singleton sinks cannot share either operation in the same source row"
    (!forkChoice false)
  check "adding the identical operation to the second sink creates the common choice"
    (forkChoice true)
  check "search is order-insensitive for feasibility, even with a repeated fixed row"
    ((pick familyOccurrence (defaultOperation 0) family [[call 1,call 0],[call 0],[call 0]]) == some (call 0))
  let both := [call 0,{call 0 with barriers := [8]}]
  check "matching operation name with one missing barrier cannot witness exact coverage"
    ((pick familyOccurrence (defaultOperation 0) family [both,[{call 0 with barriers := [8]}]]) == none)
  check "no fixed upper rows means a supplied family-section key can be used without erasing barriers"
    ((pick familyOccurrence (defaultOperation 9) family []) ==
      some ⟨⟨4,9,[7]⟩,[8,8]⟩)
  let prob : Problem 3 := [(.var 0,.var 1),(.var 0,.var 2),(.var 2,.empty)]
  check "actual flat flow solver propagates purity only to predecessors of pure rows"
    (supported prob && forcedPure (flatten prob) 0 && forcedPure (flatten prob) 2 &&
      !forcedPure (flatten prob) 1)
