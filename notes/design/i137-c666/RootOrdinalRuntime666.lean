import RootOrdinal666
open Dots.I137.C666.RootOrdinal

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let r := [false,true,false,false,true,true,false]
  ensure "first node rank is zero despite a leading raw token"
    (rawToNode r 1 == some 0 && nodeToRaw r 0 == some 1)
  ensure "an interior token cannot be reused as a direct node"
    (rawToNode r 2 == none && rawToNode r 3 == none)
  ensure "the second direct node is physically the fifth raw element"
    (rawToNode r 4 == some 1 && nodeToRaw r 1 == some 4)
  ensure "the third direct node is physically the sixth raw element"
    (rawToNode r 5 == some 2 && nodeToRaw r 2 == some 5)
  ensure "an ordinal beyond the actual node list is absent despite trailing trivia"
    (nodeToRaw r 3 == none && rawToNode r 6 == none && rawToNode r 7 == none)
  ensure "adding two leading raw tokens preserves rank but changes raw index"
    (nodeToRaw ([false,false]++r) 1 == some 6 && rawToNode ([false,false]++r) 6 == some 1)
  ensure "an all-token root has no raw position for rank zero"
    (nodeToRaw [false,false] 0 == none && nodeCount [false,false] == 0)
  ensure "equal rank across different raw roots does not certify raw identity"
    (nodeToRaw r 0 == some 1 && nodeToRaw [true,false] 0 == some 0)
