import Yulang.StructuralFocus

/-! # Counting structural comparisons preserves the answer -/

namespace Yulang.StructuralDecisions.Focus

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

private theorem visit_answer (x : Unit → Count) : (counted.visit x).answer = (x ()).answer := rfl

private theorem visit_plain (x : Unit → Bool) : plain.visit x = x () := rfl

private theorem both_answer {x : Count} {y : Unit → Count} {a : Bool} {b : Unit → Bool}
    (left : x.answer = a) (right : (y ()).answer = b ()) :
    (counted.both x y).answer = plain.both a b := by
  cases h : x.answer <;> simp [counted, plain, ← left, h, right]

private theorem every_answer {f : Nat → Count} {g : Nat → Bool}
    (h : ∀ i, (f i).answer = g i) (labels : List Nat) :
    (every counted f labels).answer = every plain g labels := by
  induction labels with
  | nil => rfl
  | cons i is ih => exact both_answer (h i) ih

variable [DecidableEq K]

private theorem scan_answer (n : Nat) (a b : T) (size : nodes a + nodes b ≤ n) :
    (scan counted a b).answer = scan plain a b := by
  induction n generalizing a b with
  | zero => cases a <;> simp [nodes] at size
  | succ n ih =>
    rw [scan.eq_def counted, scan.eq_def plain, visit_answer, visit_plain]
    split
    · rfl
    split
    case h_8 =>
      -- Only record fields can recurse in the fallback branch.
      split
      · rw [visible_empty, visible_empty]
        apply every_answer
        intro label
        split
        · rename_i x y _ _
          have left := x.property
          have right := y.property
          apply ih
          omega
        · rfl
      · split <;> rfl
    all_goals try rfl
    all_goals try split
    all_goals try rfl
    all_goals try apply both_answer
    all_goals try split
    all_goals try apply both_answer
    all_goals try rfl
    all_goals
      apply ih
      simp only [nodes] at size
      omega

theorem counted_exact (a b : T) : (scan counted a b).answer = scan plain a b :=
  scan_answer _ _ _ (Nat.le_refl _)

end Yulang.StructuralDecisions.Focus
