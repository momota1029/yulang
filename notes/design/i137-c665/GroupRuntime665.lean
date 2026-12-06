import ObserverGroup665
open Dots.I137.C665.ErrorRun I137Observer662

def check (label : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ label) else throw <| IO.userError label

def accepted (t : Dots.I137.C665.ErrorRun.Range) (origin : Option Nat)
    (xs : List Dots.I137.C665.ErrorRun.Range) :=
  recoverySafe (some (xs.map (asRecord origin))) (span t) 7

def main : IO Unit := do
  let adjacent : List Dots.I137.C665.ErrorRun.Range := [⟨0,2⟩,⟨2,3⟩,⟨3,5⟩]
  let merged : List Dots.I137.C665.ErrorRun.Range := [⟨0,5⟩]
  check "adjacent positive errors grouped or split reject touching positive target"
    (!accepted ⟨2,4⟩ none adjacent && !accepted ⟨2,4⟩ none merged)
  check "adjacent grouped or split both allow disjoint other owner"
    (accepted ⟨5,6⟩ (some 8) adjacent && accepted ⟨5,6⟩ (some 8) merged)
  check "same owner disjoint rejects independently of grouping"
    (!accepted ⟨5,6⟩ (some 7) adjacent && !accepted ⟨5,6⟩ (some 7) merged)
  check "filling a real gap could invent interference"
    (accepted ⟨1,2⟩ none [⟨0,1⟩,⟨2,3⟩] && !accepted ⟨1,2⟩ none [⟨0,3⟩])
  check "zero target at an internal adjacency is outside the theorem"
    (accepted ⟨1,1⟩ none [⟨0,1⟩,⟨1,2⟩] && !accepted ⟨1,1⟩ none [⟨0,2⟩])
  check "zero-width missing at a positive target endpoint is not an Error fragment"
    (!accepted ⟨0,1⟩ none [⟨1,1⟩] && accepted ⟨0,1⟩ none [⟨1,2⟩])
