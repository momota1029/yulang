import Std

/-! Exact two-column steps in a real symmetric Jacobi decomposition.
    Neither the stopping criterion nor the convergence rate is asserted. -/
namespace Yulang.Statistics.Spectral

variable {R : Type} [Lean.Grind.CommRing R]

theorem rotation_dot (c s x y u v : R) (norm : c*c+s*s = 1) :
    (c*x-s*y)*(c*u-s*v) + (s*x+c*y)*(s*u+c*v) = x*u+y*v := by
  calc
    _ = (c*c+s*s)*(x*u+y*v) := by grind
    _ = _ := by rw [norm]; grind

theorem inverse_step (c s x y : R) (norm : c*c+s*s = 1) :
    c*(c*x-s*y)+s*(s*x+c*y) = x := by
  calc
    _ = (c*c+s*s)*x := by grind
    _ = _ := by rw [norm]; grind

-- The off-diagonal entry of Qᵀ A Q vanishes when t solves the pivot
-- equation. The assigned diagonal values are then a - t*b and d + t*b.
theorem annihilate (a b d c s t : R) (slope : s = c*t)
    (pivot : t*(a-d)+(1-t*t)*b = 0) :
    c*s*(a-d)+(c*c-s*s)*b = 0 := by
  rw [slope]
  calc
    _ = c*c*(t*(a-d)+(1-t*t)*b) := by grind
    _ = _ := by rw [pivot]; grind

theorem diagonal (a b d c s t : R) (slope : s = c*t)
    (norm : c*c+s*s = 1) (pivot : c*s*(a-d)+(c*c-s*s)*b = 0) :
    c*c*a-2*c*s*b+s*s*d = a-t*b := by
  have eq : c*c*a-2*c*s*b+s*s*d =
      (c*c+s*s)*(a-t*b)-t*(c*s*(a-d)+(c*c-s*s)*b) := by rw [slope]; grind
  rw [eq, norm, pivot]
  grind

theorem trace (a b d t : R) : a-t*b+(d+t*b) = a+d := by grind

theorem determinant (a b d t : R) (pivot : t*(a-d)+(1-t*t)*b = 0) :
    (a-t*b)*(d+t*b) = a*d-b*b := by
  calc
    _ = a*d-b*b+b*(t*(a-d)+(1-t*t)*b) := by grind
    _ = _ := by rw [pivot]; grind

theorem inverse_on_axis (d x b : R) (mode : d*x = b) (u : R) :
    d*(u*x) = u*b := by grind

end Yulang.Statistics.Spectral
