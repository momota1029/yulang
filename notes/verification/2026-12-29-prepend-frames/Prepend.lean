import Std

/- Logical labels increase with allocation order, independent of the
physical location of the immutable input region. A frame owns its
optional node until the matching pop. -/
namespace Prepend

variable {α : Type}
abbrev Store (α : Type) := Nat → Option (α × Nat)

inductive Holds (s : Store α) : Nat → List α → Prop where
  | empty : Holds s 0 []
  | step {i j x xs} (cell : s i = some (x,j)) (earlier : j < i)
      (older : Holds s j xs) : Holds s i (x :: xs)

variable {s t : Store α} {i n : Nat} {xs : List α}

theorem keep (h : Holds s i xs) (low : i < n)
    (same : ∀ k, k < n → t k = s k) : Holds t i xs := by
  induction h with
  | empty => exact .empty
  | @step i j x xs cell earlier _ ih =>
    exact .step ((same i low).trans cell) earlier (ih (Nat.lt_trans earlier low))

def write (a : Store α) (slot : Nat) (x : α) (tail : Nat) : Store α :=
  fun k => if k = slot then some (x,tail) else a k

theorem child (h : Holds s i xs) (low : i < n) (x : α) :
    Holds (write s n x i) n (x :: xs) := by
  apply Holds.step (j := i) (by simp [write]) low
  exact keep h low (fun k l => ite_eq_right (Nat.ne_of_lt l))

theorem sibling (h : Holds s i xs) (low : i < n) (x y : α) :
    Holds (write (write s n x i) n y i) i xs := by
  apply keep h low
  intro k l
  simp [write, Nat.ne_of_lt l]

theorem disjoint {slots kept : Nat} (fits : 1 + kept + 2 ≤ slots) :
    1 + kept ≤ slots - 2 ∧ slots - 2 < slots - 1 ∧ slots - 1 < slots := by omega

theorem retry {remaining next budget : Nat} (active : 0 < remaining)
    (attempts : 0 < budget) (eligible : next ≤ remaining - 1) :
    next < remaining ∧ budget - 1 < budget := by omega

#print axioms retry
#print axioms keep
#print axioms child
#print axioms sibling
#print axioms disjoint

end Prepend
