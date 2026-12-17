/-! Placement after resolving backward references. A shared child can occur at
many offsets. The specification translates all marks in each child, whereas
the worklist keeps only an origin and a reference to the child. -/
namespace Yulang.BoxPlacement

structure Offset where
  x : Int
  y : Int

def shift (p q : Offset) : Offset := ⟨p.x + q.x, p.y + q.y⟩

variable {α : Type}

inductive Box (α : Type) where
  | mark (item : α)
  | pair (l : Box α) (a : Offset) (r : Box α) (b : Offset)

def move (p : Offset) (m : Offset × α) := (shift p m.1, m.2)

def flatten : Box α → List (Offset × α)
  | .mark m => [(⟨0,0⟩, m)]
  | .pair l a r b => (flatten l).map (move a) ++ (flatten r).map (move b)

def pending : List (Offset × Box α) → List (Offset × α)
  | [] => []
  | (p,t) :: rest => (flatten t).map (move p) ++ pending rest

private theorem compose (p q : Offset) :
    (move (α := α) p) ∘ move q = move (shift p q) := by
  funext m
  simp [Function.comp, move, shift, Int.add_assoc]

/-- Expanding one pair preserves the entire remaining sequence, including
the order of overlapping marks and the positions of later siblings. -/
theorem expand (rest : List (Offset × Box α)) (p a b : Offset) (l r : Box α) :
    pending ((p, .pair l a r b) :: rest) =
    pending ((shift p a,l) :: (shift p b,r) :: rest) := by
  simp [pending, flatten, List.map_append, List.map_map, compose, List.append_assoc]

def marks (t : Box α) := (flatten t).length

def weight (stack : List (Offset × Box α)) :=
  (stack.map (fun e => 2 * marks e.2 - 1)).sum

private theorem pos (t : Box α) : 0 < marks t := by
  induction t with
  | mark => simp [marks, flatten]
  | pair l a r b ih _ => simp [marks, flatten] at *; omega

/-- The actual LIFO order, with the left child at the head. -/
def visit (stack : List (Offset × Box α)) : List (Offset × α) :=
  match stack with
  | [] => []
  | (p,.mark m) :: rest => (p,m) :: visit rest
  | (p,.pair l a r b) :: rest => visit ((shift p a,l) :: (shift p b,r) :: rest)
termination_by weight stack
decreasing_by
  · simp [weight, marks, flatten]
  · have hl := pos l
    have hr := pos r
    simp [weight, marks, flatten] at *
    omega

theorem visit_eq (stack : List (Offset × Box α)) : visit stack = pending stack := by
  induction stack using visit.induct with
  | case1 => simp [visit, pending]
  | case2 p m rest ih => simp [visit, pending, flatten, move, shift, ih]
  | case3 p l a r b rest ih => rw [visit, ih, expand]

end Yulang.BoxPlacement

namespace Yulang.BoxPlacement

/-- All distances are in thousandths of the surrounding em. Positive y is down.
The exponent's baseline must clear both the math baseline and the top of the base. -/
def raiseBy (shiftUp bottomMin dropMax baseUp exponentDown : Int) : Int :=
  max shiftUp (max (bottomMin + exponentDown) (baseUp - dropMax))

theorem exponent_clearance (shiftUp bottomMin dropMax baseUp exponentDown : Int) :
    let r := raiseBy shiftUp bottomMin dropMax baseUp exponentDown
    shiftUp ≤ r ∧ exponentDown - r ≤ -bottomMin ∧ baseUp - r ≤ dropMax ∧
    ∀ y, shiftUp ≤ y → exponentDown - y ≤ -bottomMin → baseUp - y ≤ dropMax → r ≤ y := by
  dsimp only [raiseBy]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals omega

/-- Align the top of a radical glyph with the upper edge of the bar.
The selected glyph must cover the radicand including its depth. -/
theorem radical_clearance (up down gap rule glyphUp glyphDown : Int)
    (fits : up + down + gap + rule ≤ glyphUp + glyphDown) :
    let y := glyphUp - (up + gap + rule)
    y - glyphUp + rule = -up - gap ∧ down ≤ y + glyphDown := by
  omega

end Yulang.BoxPlacement
