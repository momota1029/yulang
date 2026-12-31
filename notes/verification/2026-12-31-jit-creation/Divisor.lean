import Yulang.RegisterLoops

namespace Yulang.RegisterLoops

-- A nonzero divisor other than −1 excludes both failures independently of the dividend.
theorem fixedDivisor (a b : Int64) (nz : b ≠ 0) (safe : b ≠ -1) :
    checked a b = some (a / b, a % b) ∧
    (a / b).toInt = a.toInt.tdiv b.toInt ∧ (a % b).toInt = a.toInt.tmod b.toInt := by
  have ok : checked a b = some (a / b, a % b) := by
    simp [checked, nz, safe]
  exact ⟨ok, (division a b _ _ ok).2⟩

#print axioms fixedDivisor

end Yulang.RegisterLoops
