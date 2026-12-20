import Std

/-! Identities used by the optional report in example 22.
No assertion about numerical rounding or the sampling distribution. -/
namespace Yulang.FitReport

-- For a coefficient contrast c (or a weighted design row), solving the
-- transposed triangular system suffices for the covariance quadratic form.
theorem contrast {V K : Type} (dot : V → V → K) (r rt : V → V)
    (adjoint : ∀ a b, dot (rt a) b = dot a (r b))
    (c u v : V) (left : rt u = c) (right : r v = u) :
    dot c v = dot u u := by
  rw [← left, adjoint, right]

-- The last column used as a pivot collects the residual norm.
theorem residual {K : Type} [Lean.Grind.CommRing K] (a b c s : K)
    (unit : c*c + s*s = 1) (zero : c*b - s*a = 0) :
    (c*a + s*b)*(c*a + s*b) = a*a + b*b := by
  calc
    _ = (c*c + s*s)*(a*a + b*b) - (c*b - s*a)*(c*b - s*a) := by grind
    _ = _ := by rw [unit, zero]; grind

-- Accumulating the single occupied bin per observation gives the same
-- counts at all lower thresholds as directly testing each threshold.
def above (k : Nat) (bins : List Nat) := (bins.filter (fun b => decide (k ≤ b))).length

theorem threshold (k : Nat) (bins : List Nat) :
    above k bins = above (k+1) bins + bins.count k := by
  induction bins with
  | nil => simp [above]
  | cons b bs ih =>
    unfold above at *
    by_cases eq : b = k
    · subst b; simp [ih, Nat.add_assoc]
    · have le : (k ≤ b) = (k+1 ≤ b) := propext (by omega)
      simp only [List.filter_cons, List.count_cons, beq_iff_eq, eq, le]
      split <;> simp [ih, Nat.add_right_comm]

end Yulang.FitReport
