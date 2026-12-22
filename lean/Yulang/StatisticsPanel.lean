import Std

/-! Finite algebra for absorbing group means. The iteration solves the
period equation after removing entity means. The identities below do not
assert finite-precision convergence, graph rank or statistical consistency. -/
namespace Yulang.Statistics.Panel

variable {K : Type} [Lean.Grind.CommRing K]

theorem groupShift (x average shift : K) :
    (x+shift)-(average+shift) = x-average := by grind

theorem reconstruction (y x b entity period : K) :
    (y-entity-period) - (x*b) = y - (entity+period+x*b) := by grind

theorem normalization (entity period shift : K) :
    (entity+shift)+(period-shift) = entity+period := by grind

theorem twoWayStep (y yMean period periodMean : K) :
    (y-period)-(yMean-periodMean) = (y-yMean)-(period-periodMean) := by grind

theorem update (rhs current step image : K) :
    rhs - (current+step*image) = (rhs-current)-step*image := by grind

theorem orthogonalStep (residual image step : K) (chosen : image*step = residual) :
    residual - step*image = 0 := by grind

theorem projectionScale (a b x y : K) :
    (a*x)*(b*y) = (a*b)*(x*y) := by grind

theorem twoWayClusters (both firstOnly secondOnly : K) :
    (both+firstOnly)+(both+secondOnly)-both = both+firstOnly+secondOnly := by grind

theorem degrees (n p absorbed : Nat) :
    (n-p)-absorbed = n-(p+absorbed) := by omega

theorem edges (nodes components : Nat) (h : components ≤ nodes) :
    nodes-components+components = nodes := by omega

end Yulang.Statistics.Panel
