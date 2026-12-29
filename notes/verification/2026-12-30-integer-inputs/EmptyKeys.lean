import IntegerColumn

namespace IntegerColumn

def initial : Table := fun i => if i = 0 then (1, 0) else (0, 0)

-- The two keys only require two different home slots.
theorem mismatch (slot : Int → Nat) (zero : slot 0 = 0) (one : slot 1 = 1) :
    ∀ i, slot (initial i).1 ≠ i := by
  intro i
  by_cases h : i = 0
  · simp [initial, h, one]
  · simp [initial, h, zero, Ne.symm h]

theorem start (slot : Int → Nat) (zero : slot 0 = 0) (one : slot 1 = 1)
    (eval : Int → Option Int) : Valid slot eval initial :=
  vacant slot eval initial (mismatch slot zero one)

#print axioms mismatch
#print axioms start
end IntegerColumn
