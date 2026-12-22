import Std

/-! Algebra of interval estimates, symmetric evaluations and interpolation.
These identities do not bound numerical error or establish integrability. -/
namespace Yulang.Statistics.Quadrature

variable {K : Type} [Lean.Grind.CommRing K]

theorem symmetric (a b x h : K) :
    (a+b*(x-h))+(a+b*(x+h)) = 2*(a+b*x) := by grind

theorem trapezoid (a b x h : K) :
    h*((a+b*x)+(a+b*(x+h))) = 2*h*(a+b*x)+b*h^2 := by grind

-- On a quadratic in local coordinates, subtract c*h^3/6 from the trapezoid.
theorem simpsonPiece (a b c h : K) :
    3*h*(a+(a+b*h+c*h^2))-c*h^3 = 6*a*h+3*b*h^2+2*c*h^3 := by grind

theorem dividedDifference (a b c u v : K) :
    u*((a+b*(u+v)+c*(u+v)^2)-(a+b*u+c*u^2))-v*((a+b*u+c*u^2)-a) =
      c*u*v*(u+v) := by grind

theorem divide (total left right parent : K) :
    total-parent+left+right = (total-parent)+(left+right) := by grind

theorem rationalMap (t x : K) (h : x*t = 1-t) :
    (1+x)*t = 1 := by grind

theorem conditional (mass first second a b : K)
    (h : mass*first = a) (k : mass*second = b) :
    mass*(second-first) = b-a := by grind

end Yulang.Statistics.Quadrature
