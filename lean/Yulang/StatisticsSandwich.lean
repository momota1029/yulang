import Std

/-! Products of two components of the same observation's contribution
to a covariance matrix. The leverage and residual are inputs. -/
namespace Yulang.Statistics.Sandwich

variable {K : Type} [Lean.Grind.CommRing K]

theorem hc0 (x y e : K) : (x*e)*(y*e) = x*y*e^2 := by grind

theorem hc1 (n df correction x y e : K) (scale : df*correction = n) :
    df*(correction*((x*e)*(y*e))) = n*(x*y*e^2) := by grind

theorem hc2 (h factor adjusted e x y : K) (root : factor*factor = 1-h)
    (residual : factor*adjusted = e) :
    (1-h)*((x*adjusted)*(y*adjusted)) = x*y*e^2 := by grind

theorem hc3 (h adjusted e x y : K) (residual : (1-h)*adjusted = e) :
    (1-h)^2*((x*adjusted)*(y*adjusted)) = x*y*e^2 := by grind

theorem clusterPair (x₁ x₂ y₁ y₂ : K) :
    (x₁+x₂)*(y₁+y₂) = x₁*y₁+x₂*y₂+x₁*y₂+x₂*y₁ := by grind

end Yulang.Statistics.Sandwich
