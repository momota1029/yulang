import Std

/-! Indexed writes keep the other half of an immutable sequence shared.
    The index check takes place before replacement. Fuel bounds the
    number of splits; the leaf case copies and updates the whole leaf. -/
namespace Yulang.IndexedUpdate

variable {α : Type}

def replace (limit : Nat) (x : α) : Nat → List α → Nat → List α
  | 0, xs, i => xs.set i x
  | n + 1, xs, i =>
    if xs.length ≤ limit then xs.set i x
    else
      let k := xs.length / 2
      let left := xs.take k
      let right := xs.drop k
      if i < k then replace limit x n left i ++ right
      else left ++ replace limit x n right (i - k)

theorem replace_eq (limit : Nat) (x : α) (fuel : Nat) (xs : List α) (i : Nat) :
    replace limit x fuel xs i = xs.set i x := by
  induction fuel generalizing xs i with
  | zero => rfl
  | succ n ih =>
    rw [replace]
    split
    · rfl
    · simp only [ih]
      have h := List.set_append (s := xs.take (xs.length / 2))
        (t := xs.drop (xs.length / 2)) (i := i) (x := x)
      rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h
      exact h.symm

end Yulang.IndexedUpdate
