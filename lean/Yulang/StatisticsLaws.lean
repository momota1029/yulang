import Std

/-! Finite probability tables and exact identities for tail calculations. -/
namespace Yulang.Statistics.Laws

variable {K : Type} [Lean.Grind.CommRing K]

private theorem sumOfAppend (l r : List K) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp; grind
  | cons _ _ ih => simp only [List.cons_append, List.sum_cons, ih]; grind

-- Probability at or below an index and mass strictly above it. Include
-- the case where the split point is beyond the support.
theorem tails (mass : List K) (j : Nat) (normalized : mass.sum = 1) :
    (mass.take j).sum + (mass.drop j).sum = 1 := by
  rw [← sumOfAppend, List.take_append_drop, normalized]

-- A zero-weight label does not alter the cumulative mass at a cut.
theorem zeroWeight (left right : List K) :
    ((left ++ 0 :: right).take (left.length+1)).sum = left.sum := by
  rw [List.take_add, List.take_left, List.drop_left]
  rw [sumOfAppend]
  simp
  grind

-- Triangular law near a boundary. Compute the other tail from two
-- positive distances instead of complementing a rounded product.
theorem triangle (u v : K) : u*v + ((1-u) + u*(1-v)) = 1 := by grind

-- If v²=(1-p)(1-c), the lower fraction 1-v may be recovered
-- as (c+p(1-c))/(1+v). Cross-multiplied identity only.
theorem triangleInverse (v p c : K) (h : v*v = (1-p)*(1-c)) :
    (1-v)*(1+v) = c + p*(1-c) := by grind

-- A change of location and a positive scale, with inverse supplied,
-- does not alter a standardized coordinate.
theorem locationScale (mu scale inv x : K) (h : scale*inv = 1) :
    (mu+scale*x-mu)*inv = x := by
  calc
    _ = (scale*inv)*x := by grind
    _ = x := by rw [h]; grind

end Yulang.Statistics.Laws
