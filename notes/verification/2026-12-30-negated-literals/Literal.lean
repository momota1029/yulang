import Std

namespace SmallLiteral

-- The checked path is taken only when this integer fits the operand.
theorem negative (n : Int) : (-1 : Int) * n = -n := by
  simp

theorem exact (n : Int) (lo : -(2^31 - 1) ≤ n) (hi : n ≤ 2^31 - 1) :
    -(2^31 : Int) ≤ (-1 : Int) * n ∧ (-1 : Int) * n < 2^31 := by
  rw [negative]
  omega

#print axioms negative
#print axioms exact
end SmallLiteral
