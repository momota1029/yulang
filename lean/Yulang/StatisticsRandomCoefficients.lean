import Std

/-! Two orthogonal group directions and a lower triangular covariance factor.
The identities are over exact scalars. Orthogonality, rank, optimization,
the statistical assumptions and floating-point errors are separate conditions. -/
namespace Yulang.Statistics.RandomCoefficients

variable {K : Type} [Lean.Grind.CommRing K]

theorem loading (center scale t b₀ b₁ : K) :
    b₀ - center*b₁ + (center+scale*t)*b₁ = b₀ + t*(scale*b₁) := by grind

theorem covariance (a b c x y : K) :
    (a*x+b*y)^2+(c*y)^2 = x^2*a^2+2*x*y*a*b+y^2*(b^2+c^2) := by grind

-- T = R L, R = [[u,v],[0,w]], L = [[a,0],[b,c]].
theorem triangular (u v w a b c : K) :
    (u*a+v*b)*(w*c) - (v*c)*(w*b) = u*w*a*c := by grind

theorem determinant (s t p q : K) :
    (1+s^2+t^2)*(1+p^2+q^2)-(s*p+t*q)^2 =
      1+s^2+t^2+p^2+q^2+(s*q-t*p)^2 := by grind

theorem whitening (aa ab bb x y : K) :
    (aa*bb-ab^2)*x^2 + (aa*y-ab*x)^2 = aa*(bb*x^2-2*ab*x*y+aa*y^2) := by grind

theorem transformedLoading (u v w a b c : K) :
    (1+(u*a+v*b)^2+(v*c)^2)*w-((u*a+v*b)*(w*b)+v*c*(w*c))*v =
      w*(1+u*a*(u*a+v*b)) := by grind

-- Off-diagonal and lower-right entries of L adj(I + TᵀT) Lᵀ.
theorem conditionalCross (u v w a b c : K) :
    a*(b*(1+(v*c)^2+(w*c)^2)-c*((u*a+v*b)*(v*c)+w*b*(w*c))) =
      a*(b-u*v*a*c^2) := by grind

theorem conditionalSlope (u v w a b c : K) :
    b^2*(1+(v*c)^2+(w*c)^2)+c^2*(1+(u*a+v*b)^2+(w*b)^2) -
      2*b*c*((u*a+v*b)*(v*c)+w*b*(w*c)) = b^2+c^2+(u*a*c)^2 := by grind

theorem factorGradient (a b c x y z da db dc : K) :
    x*a*da + y*(a*db+b*da) + z*(b*db+c*dc) =
      (x*a+y*b)*da + (y*a+z*b)*db + z*c*dc := by grind

end Yulang.Statistics.RandomCoefficients
