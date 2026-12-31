import Std

/-!
Assume the cuts are valid field boundaries and the unconsumed text
denotes the remaining fields. Reading a column retains a prefix. An
out-of-range index cannot turn into a valid field. No Rust indexing,
encoding, allocator or lifetime claim is made here.
-/
namespace Yulang.Columns

variable {α : Type}

theorem advance (seen : List α) (next : α) (rest : List α) :
    (seen ++ [next]) ++ rest = seen ++ next :: rest := by
  simp

theorem read (xs : List α) (consumed i : Nat) :
    (xs.take (max consumed (i+1)))[i]? = xs[i]? := by
  rw [List.getElem?_take]
  simp [show i < max consumed (i+1) by omega]

theorem retained (xs : List α) (consumed i : Nat) :
    (xs.take (max consumed (i+1))).take consumed = xs.take consumed := by
  rw [List.take_take, show min consumed (max consumed (i+1)) = consumed by omega]

#print axioms advance
#print axioms read
#print axioms retained

end Yulang.Columns
