import FrameScan665
import RecoveryOrdinal665
open Dots.I137.C665.ErrorRun Dots.I137.C665.RecoveryOrdinal

def test (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def main : IO Unit := do
  let first : Item := .error ⟨100,102⟩
  let second : Item := .error ⟨102,106⟩
  let gap : Item := .error ⟨109,111⟩
  let contiguous := collect 3 [] [first,second,gap]
  test "two tokens coalesce, byte gap starts a separate run, EOF flushes it"
    (decide (contiguous = [[(3,⟨100,102⟩),(4,⟨102,106⟩)],[(5,⟨109,111⟩)]]))
  let split := collect 3 [] [first,.separate,second]
  test "ordinary child forces flush even with abutting physical ranges and keeps its skipped index"
    (decide (split = [[(3,⟨100,102⟩)],[(5,⟨102,106⟩)]]))
  test "leading and repeated separators do not invent batches"
    (decide (collect 3 [] [.separate,.separate,first,.separate] = [[(5,⟨100,102⟩)]]))
  test "flatten exact ordered raw fragment indexes" 
    (decide (contiguous.flatten = rawErrors 3 [first,second,gap]))
  test "at u32Max−1 two split records fail capacity while merged one reserves the final counter"
    (reserveMany u32Max (u32Max-1) 1 == some u32Max &&
     reserveMany u32Max (u32Max-1) 2 == none)
  test "at u32Max a zero insertion succeeds but an attempted first emission fails"
    (reserveMany u32Max u32Max 0 == some u32Max &&
     reserveMany u32Max u32Max 1 == none)
