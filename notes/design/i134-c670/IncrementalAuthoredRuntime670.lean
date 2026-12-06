import IncrementalAuthored670
open Dots.I134.C670 Dots.I134.C668 Dots.I134.C667
open Dots.I137.C669 Dots.I137.C667.Mask Yulang.Effects Yulang.RowFlowSchemes

def bs (s : String) : Bytes := s.toUTF8.data.toList

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"PASS {label}" else throw (IO.userError label)

def main : IO Unit := do
  let f := bs "flip"
  let coin := builtOperation f (bs "coin")
  let toss := builtOperation f (bs "toss")
  let raw := bs "flip::coin()\ntrue"
  let authored : Range := ⟨0,(bs "flip::coin()").length⟩
  let pureSpan : Range := ⟨authored.hi+1,raw.length⟩
  let pipe : Problem 2 := [(.var 0,.var 1)]
  let display : Fin 2 → Row DisplayedFamily := fun _ => [familyOccurrence coin]
  let before : Fin 2 → Option Range := fun i => if i = 0 then some authored else none
  let known := [coin.key,toss.key]
  let palette := [coin,toss]
  let some old := boundedAnchors raw known before | throw (IO.userError "initial anchors")
  let tail := fun w => fastSourceInsert pipe palette display raw known old 1 w
  let full := fun w => authoredRowCheck pipe palette display raw known (addBodySpan before 1 w)
  check "before inserting, the downstream source endpoint has no authored anchor"
    (old 1 == none && old 0 == some [coin])
  check "local insertion of the matching written operation agrees with complete raw decode and solver"
    (tail authored && full authored)
  check "a genuine authored empty body can reject the new comparison without affecting prior raw text"
    (!tail pureSpan && !full pureSpan)
  check "truncated original insert cannot be repaired with a declaration or the old ceiling"
    (!tail ⟨0,authored.hi-1⟩ && !full ⟨0,authored.hi-1⟩)
