import Std

/-! Algebra used when comparing group means. The range distribution,
coverage of the intervals and accuracy of quadrature are separate questions. -/
namespace Yulang.Statistics.Comparisons

variable {K : Type} [Lean.Grind.CommRing K]

theorem contrastShift (m n d : K) : (m+d)-(n+d) = m-n := by grind

theorem commonError (a b v m n : K) (ha : a*m = v) (hb : b*n = v) :
    (a+b)*m*n = v*(m+n) := by grind

theorem balanced (v n e : K) (h : e*n = v) :
    (e+e)*n = 2*v := by grind

theorem welchDenominator (a b i j u v : K) (hu : i*u = a^2) (hv : j*v = b^2) :
    (u+v)*i*j = a^2*j+b^2*i := by grind

theorem rangeScale (e t q : K) (h : 2*t^2 = q^2) : 2*(t*e)^2 = q^2*e^2 := by grind

theorem simultaneousEndpoints (a b h : K) :
    (a-b-h)+(a-b+h) = 2*(a-b) ∧ (a-b+h)-(a-b-h) = 2*h := by grind

theorem reverseEndpoints (a b h : K) :
    (b-a-h) = -(a-b+h) ∧ (b-a+h) = -(a-b-h) := by grind

-- A stable way to accumulate 1 - (1-p)^n by binary powering.
theorem doubleTail (a t : K) (h : t = 1-a) : t*(2-t) = 1-a^2 := by grind

theorem combineTails (a b t u : K) (h : t = 1-a) (k : u = 1-b) :
    t+(1-t)*u = 1-a*b := by grind

end Yulang.Statistics.Comparisons
