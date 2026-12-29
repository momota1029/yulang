import Std

namespace ListCell
variable {V : Type}

-- Both operands have already been evaluated, including all effects
-- of the right side. No other observation occurs before the store.
structure Store (V : Type) where
  live : List (List V)
  cell : List V
  saved : List (List V)

def writeBack (s : Store V) (xs : List V) : Store V :=
  { s with live := s.live ++ [xs], cell := xs }

theorem retire (s : Store V) (left right : List V) :
    writeBack { s with cell := [] } (left ++ right) =
      writeBack s (left ++ right) := rfl

theorem view (s : Store V) (xs : List V) (k : Nat) (v : V) (bound : k ≤ xs.length) :
    writeBack s ((xs ++ [v]).drop k) =
      writeBack s (xs.drop k ++ [v]) := by
  rw [List.drop_append_of_le_length bound]

theorem snapshots (s : Store V) (a b c : List V) :
    (writeBack (writeBack s (a ++ b)) (a ++ c)).saved = s.saved := rfl

def copies : Nat → Nat
  | 0 => 0
  | n+1 => copies n + n

theorem count (n : Nat) : 2 * copies n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

#print axioms retire
#print axioms view
#print axioms snapshots
#print axioms count
end ListCell
