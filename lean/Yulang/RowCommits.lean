import Yulang.RegisterLoops

/-! The checked row loop publishes a whole iteration or nothing. Each
right hand side is a snapshot taken before any write. Indices are natural
numbers after rejecting negative and out-of-range machine words. -/
namespace Yulang.RowCommits

variable {α : Type}

abbrev Writes (α : Type) := List (Nat × α)

def checked (xs : List α) : Writes α → Option (List α)
  | [] => some xs
  | (i, x) :: rest =>
    if i < xs.length then checked (xs.set i x) rest else none

/-- A single validation pass followed by stores in source order has
exactly the result of checking each successive update. No distinctness
hypothesis: later writes to the same row replace earlier ones. -/
theorem staged (xs : List α) (writes : Writes α) :
    checked xs writes =
      if writes.all (fun w => decide (w.1 < xs.length)) then
        some (writes.foldl (fun ys w => ys.set w.1 w.2) xs)
      else none := by
  induction writes generalizing xs with
  | nil => simp [checked]
  | cons w rest ih =>
    rcases w with ⟨i, x⟩
    simp only [checked, List.all_cons, List.foldl_cons, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rw [ih, List.length_set]
      split <;> split <;> first | rfl | grind
    · next h => simp [h]

/-- Bound each field of the selected row in the flattened allocation.
The allocation's byte size is checked separately by the host. -/
theorem offset (i n j width : Nat) (row : i < n) (field : j < width) :
    i * width + j < n * width := by
  calc
    i * width + j < i * width + width := Nat.add_lt_add_left field _
    _ = (i + 1) * width := (Nat.succ_mul i width).symm
    _ ≤ n * width := Nat.mul_le_mul_right width row

end Yulang.RowCommits
