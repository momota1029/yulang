import ItemObservation666

namespace Dots.I137.C666.Extent

/-- Current ordinary Item geometry does not determine a pending fence's
separately inspected coordinate. The EOF argument is the extent *after*
any EOF-leading emission selected by the caller. -/
inductive MissingEdge where
  | ordinary (ext : Extent)
  | eofAfterLeading (ext : Extent)
  | boundary (coordinate : Nat)
  deriving DecidableEq, Repr

def selectedPoint : MissingEdge → Nat
  | .ordinary e | .eofAfterLeading e => e.remaining.lo
  | .boundary n => n

def moveEdge (d : Nat) : MissingEdge → MissingEdge
  | .ordinary e => .ordinary (slide d e)
  | .eofAfterLeading e => .eofAfterLeading (slide d e)
  | .boundary n => .boundary (n+d)

theorem coherent_edge_move (e : MissingEdge) (d : Nat) :
    selectedPoint (moveEdge d e) = selectedPoint e+d := by
  cases e <;> rfl

theorem boundary_ignores_ordinary_changes (old new : Extent) (coord : Nat) :
    selectedPoint (.boundary coord) = coord ∧
    (selectedPoint (.ordinary old) = selectedPoint (.ordinary new) ↔
      old.remaining.lo = new.remaining.lo) := by
  simp [selectedPoint]

/-- No inference of a boundary coordinate from ordinary byte ranges:
two distinct supplied coordinates produce two distinct records. -/
theorem same_item_does_not_fix_boundary (a b : Nat)
    (h : a ≠ b) (owner : Option Nat) :
    missingAtPoint owner (selectedPoint (.boundary a)) ≠
      missingAtPoint owner (selectedPoint (.boundary b)) := by
  intro eq
  exact h (congrArg (fun x => x.extent.lo) eq)

#print axioms coherent_edge_move
#print axioms boundary_ignores_ordinary_changes
#print axioms same_item_does_not_fix_boundary

end Dots.I137.C666.Extent
