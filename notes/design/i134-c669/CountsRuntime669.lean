import AnchorCounts669
open Dots.I134.C669 Dots.I134.C668 Dots.I134.C667 Yulang.Effects Yulang.RowFlowSchemes

abbrev V := Fin 3
abbrev O := OperationKey Nat Nat Nat
abbrev E := EffectKey Nat Nat

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {text}" else throw (IO.userError text)

def graph : Problem 3 := [(.var 0,.var 1),(.var 0,.var 2)]
def reach : V → V → Prop := Reaches (flatten graph)
instance : DecidableRel reach := reachDec (flatten graph)

def main : IO Unit := do
  let verts : List V := [0,1,2]
  let palette := [call 0,call 1]
  let display : V → Row E := fun _ => [familyOccurrence (call 0)]
  let free : V → Option (Row O) := fun _ => none
  let first := addAnchor free 1 [call 0]
  let both := addAnchor first 2 [call 0]
  let split := addAnchor first 2 [call 1]
  let count := conflicts verts reach
  check "same maximal predecessor row can hide one or two live vetoes for a sibling operation"
    (ceilingRow palette familyOccurrence verts reach first display 0 ==
      ceilingRow palette familyOccurrence verts reach both display 0 &&
      count first 0 (call 1) == 1 && count both 0 (call 1) == 2)
  check "forgetting one of two equivalent vetoes must not restore the forbidden exact operation"
    (count (clearAnchor both 1) 0 (call 1) == 1 &&
      ceilingRow palette familyOccurrence verts reach (clearAnchor both 1) display 0 == [call 0])
  check "forgetting the only veto really restores that same operation in the original order"
    (count (clearAnchor first 1) 0 (call 1) == 0 &&
      ceilingRow palette familyOccurrence verts reach (clearAnchor first 1) display 0 == palette)
  check "independent branches can separately veto distinct operations of one family"
    (familyOccurrence (call 0) == familyOccurrence (call 1) &&
      count split 0 (call 0) == 1 && count split 0 (call 1) == 1 &&
      ceilingRow palette familyOccurrence verts reach split display 0 == [])
  check "unreachable anchor has zero effect on each exact key"
    (count first 2 (call 1) == count free 2 (call 1) &&
      count both 1 (call 0) == count first 1 (call 0) &&
      count both 1 (call 1) == count first 1 (call 1))
  check "insertion and clearing give equal counts on undo at every vertex and palette key"
    (verts.all (fun i => palette.all (fun a =>
      count (clearAnchor both 2) i a == count first i a)))
