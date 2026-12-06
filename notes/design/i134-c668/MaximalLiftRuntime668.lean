import MaximalLift668
open Dots.I134.C668 Dots.I134.C667 Yulang.Effects

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def main : IO Unit := do
  let palette := [call 0,call 1]
  let vertices := [Node.source,Node.left,Node.right]
  let bad := ceilingRow palette familyOccurrence vertices forkReach (anchored false) displayed
  let good := ceilingRow palette familyOccurrence vertices forkReach (anchored true) displayed
  check "disjoint exact anchored fibers leave an empty upper bound at the source"
    (bad .source == [] && bad .left == [call 0] && bad .right == [call 1])
  check "one shared exact operation produces a greatest source row without altering the sinks"
    (good .source == [call 0] && good .left == [call 0] && good .right == [call 0,call 1])
  let unrestricted (_ : Node) : Option (Row (OperationKey Nat Nat Nat)) := none
  let top := ceilingRow palette familyOccurrence vertices forkReach unrestricted displayed
  check "unfixed displayed singleton may retain both exact operations in the largest finite lift"
    (top .source == palette && top .left == palette)
  let cut := ceilingRow [call 0] familyOccurrence vertices forkReach (anchored false) displayed
  check "a missing fixed operation cannot be conjured by the finite palette"
    (cut .right == [] && cut .source == [])
  let foreign := {call 0 with barriers := [8]}
  let restrictive := ceilingRow [call 0,call 1,foreign] familyOccurrence
    vertices forkReach (anchored true) displayed
  check "the exact allowed palette still rejects a same-name occurrence with a different barrier list"
    (restrictive .source == [call 0] && restrictive .right == [call 0,call 1])
