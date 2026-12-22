import Std

/-! Algebra of finite differences, scalar brackets and BFGS corrections.
The secant dot products below are inputs. This does not establish floating
point accuracy, convergence, differentiability or asymptotic normality. -/
namespace Yulang.Statistics.Optimization

variable {K : Type} [Lean.Grind.CommRing K]

theorem bracket (a b t : K) : a+t*(b-a) = (1-t)*a+t*b := by grind

theorem centralLinear (a b x h : K) :
    (a+b*(x+h))-(a+b*(x-h)) = 2*h*b := by grind

theorem centralQuadratic (a b c x h : K) :
    (a+b*(x+h)+c*(x+h)^2) - 2*(a+b*x+c*x^2) + (a+b*(x-h)+c*(x-h)^2)
      = 2*h^2*c := by grind

theorem mixed (x y h k : K) :
    (x+h)*(y+k)-(x+h)*(y-k)-((x-h)*(y+k)-(x-h)*(y-k)) = 4*h*k := by grind

theorem extrapolate (slope err : K) :
    4*(slope+err)-(slope+4*err) = 3*slope := by grind

theorem variance (a b v₁ v₂ cov : K) :
    a*(a*v₁ + b*cov) + b*(a*cov + b*v₂) = a^2*v₁ + 2*a*b*cov + b^2*v₂ := by grind

-- u = H y, curvature = sᵀ y, projected = yᵀ H y, rho = 1 / curvature.
def correction (rho projected si sj ui uj : K) :=
  rho*((1+rho*projected)*si*sj-si*uj-ui*sj)

theorem symmetric (rho projected si sj ui uj : K) :
    correction rho projected si sj ui uj = correction rho projected sj si uj ui := by
  unfold correction
  grind

theorem secant (rho projected si ui curvature : K) (unit : rho*curvature = 1) :
    ui + correction rho projected si curvature ui projected = si := by
  unfold correction
  grind

end Yulang.Statistics.Optimization
