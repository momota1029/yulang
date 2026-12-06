import RecoveryOwner666
open Dots.I137.C666.RecoveryOwner

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let target : I137Observer662.Span := ⟨0,10⟩
  ensure "missing direct root node emits in the parent and does not descend"
    (sourceBranch true none 7 .missing == ⟨some none,none,false⟩)
  ensure "nesting limit at root emits with the assigned child rank and does not descend"
    (sourceBranch true none 7 .nestingLimit == ⟨some (some 7),none,false⟩)
  ensure "invalid root child report uses parent but descendants get child rank"
    (sourceBranch true none 7 .invalid == ⟨some none,some (some 7),false⟩)
  ensure "error root child begins a child frame suppressing its direct raw errors"
    (sourceBranch true none 7 .error == ⟨some none,some (some 7),true⟩)
  ensure "entering a non-root descendant carries the inherited rank, not its local index"
    (sourceBranch false (some 7) 17 .normal == ⟨none,some (some 7),false⟩)
  ensure "parent-owned, unlabelled missing still interferes at the exact right edge"
    (decide <| I137Observer662.Interferes target 7 ⟨none,⟨10,10⟩⟩)
  ensure "an unlabelled parent report does not block a disjoint source window"
    (!decide (I137Observer662.Interferes target 7 ⟨none,⟨20,21⟩⟩))
  ensure "the selected root label cannot be masked by moving the byte span"
    (decide <| I137Observer662.Interferes target 7 ⟨some 7,⟨20,21⟩⟩)
