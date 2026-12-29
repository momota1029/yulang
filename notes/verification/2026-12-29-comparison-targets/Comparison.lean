import Std

namespace Comparison

inductive Relation where
  | eq | lt | gt

variable [BEq α] [LT α] [DecidableLT α]

def test : Relation → α → α → Bool
  | .eq, x, y => x == y
  | .lt, x, y => decide (x < y)
  | .gt, x, y => decide (x > y)

-- Exchange *values*, after evaluating the original operands.
def compact (op : Relation) (a b : α) : Bool :=
  let (equal, x, y) := match op with
    | .eq => (true, a, b)
    | .lt => (false, a, b)
    | .gt => (false, b, a)
  if equal then x == y else decide (x < y)

theorem same (op : Relation) (x y : α) :
    test op x y = compact op x y := by
  cases op <;> rfl

theorem observed (op : Relation) (a : Except ε α) (b : α → Except ε α) :
    (do let x ← a; let y ← b x; pure (test op x y) : Except ε Bool) =
    (do let x ← a; let y ← b x; pure (compact op x y) : Except ε Bool) := by
  simp only [same]

#print axioms same
#print axioms observed
end Comparison
