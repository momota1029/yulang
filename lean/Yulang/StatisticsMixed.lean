import Std

/-! One random coefficient for each disjoint group. These identities
operate on the scalar projection onto that group's random design. -/
namespace Yulang.Statistics.Mixed

variable {K : Type} [Lean.Grind.CommRing K]

theorem decompose (ss s mean beta : K) :
    ss - 2*beta*(s*mean) + s*beta^2 =
      (ss - s*mean^2) + s*(mean-beta)^2 := by grind

theorem scatterUpdate (a x mean z : K) :
    a + (x-z*mean)^2 =
      a + x^2 - 2*x*z*mean + z^2*mean^2 := by grind

theorem precision (lambda s inv : K) (inverse : (1+lambda*s)*inv = 1) :
    1 - lambda*s*inv = inv := by grind

def blup (lambda s inv residual : K) := lambda*s*inv*residual

theorem shrink (lambda s inv u : K) (inverse : (1+lambda*s)*inv = 1) :
    u - blup lambda s inv u = inv*u := by
  have h := precision lambda s inv inverse
  unfold blup
  grind

theorem boundary (s inv u : K) : blup 0 s inv u = 0 := by
  unfold blup
  grind

theorem prediction (fixed random z : K) :
    fixed + z*random - fixed = z*random := by grind

theorem scaleScore (s inv : K) :
    (s*inv)*(s*inv) = s^2*inv^2 := by grind

end Yulang.Statistics.Mixed
