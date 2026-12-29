import Std

/- Checked source arithmetic is modeled by a partial function. The
   builder is private until every update has succeeded. -/
namespace Builder

variable {α : Type}
def item (before : Bool) (x y : α) := if before then x else y

def steps (f : α → Option α) (before : Bool) : Nat → α → Option (List α)
  | 0, _ => some []
  | n+1, x => do
    let y ← f x
    let tail ← steps f before n y
    return item before x y :: tail

def write (f : α → Option α) (before : Bool) :
    Nat → α → List α → Option (List α)
  | 0, _, acc => some acc
  | n+1, x, acc => do
    let y ← f x
    write f before n y (acc ++ [item before x y])

theorem same (f : α → Option α) (before : Bool) (n : Nat) (x : α)
    (acc : List α) :
    write f before n x acc = (steps f before n x).map (acc ++ ·) := by
  induction n generalizing x acc with
  | zero => simp [write, steps]
  | succ n ih =>
    cases h : f x with
    | none => simp [write, steps, h]
    | some y =>
      simp [write, steps, h, ih]
      cases steps f before n y <;> simp

theorem result (f : α → Option α) (before : Bool) (n : Nat) (x : α) :
    write f before n x [] = steps f before n x := by
  rw [same]
  cases steps f before n x <;> simp

#print axioms same
#print axioms result
end Builder
