import AnchorReplace669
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
  let count := conflicts verts reach
  let second := replaceAnchor both 1 [call 1]
  check "substitution moves the veto to a different exact op of the same displayed family"
    (count both 0 (call 0) == 0 && count second 0 (call 0) == 1 &&
     count both 0 (call 1) == 2 && count second 0 (call 1) == 1 &&
     familyOccurrence (call 0) == familyOccurrence (call 1))
  check "a distinct reachable anchor still vetoes restoration after replacing one of two"
    (ceilingRow palette familyOccurrence verts reach second display 0 == [])
  let switched := replaceAnchor first 1 [call 1]
  check "replacement genuinely opens an operation exactly when it cancels the last veto"
    (count first 0 (call 1) == 1 && count switched 0 (call 1) == 0 &&
     ceilingRow palette familyOccurrence verts reach switched display 0 == [call 1])
  check "vertices outside the replaced anchor's predecessors retain all original veto counts"
    (palette.all (fun a => count both 2 a == count second 2 a))
  let left := replaceAnchor (replaceAnchor both 1 [call 1]) 2 palette
  let right := replaceAnchor (replaceAnchor both 2 palette) 1 [call 1]
  check "distinct anchor replacements commute on pinned rows and the complete finite ceiling"
    (verts.all (fun i => left i == right i &&
      ceilingRow palette familyOccurrence verts reach left display i ==
      ceilingRow palette familyOccurrence verts reach right display i))
