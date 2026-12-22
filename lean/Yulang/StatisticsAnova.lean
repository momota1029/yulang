import Std

/-! Algebra behind the residual sums of squares, given orthogonality.
The existence and numerical quality of a projection are separate issues. -/
namespace Yulang.Statistics.Anova

variable {K : Type} [Lean.Grind.CommRing K]

theorem squareSplit (y reduced full : K) :
    (y-reduced)^2 = (y-full)^2+(full-reduced)^2+2*(y-full)*(full-reduced) := by
  grind

theorem nested (rss₁ rss₂ effect cross : K)
    (split : rss₁ = rss₂+effect+2*cross) (orthogonal : cross = 0) :
    rss₁-rss₂ = effect := by grind

theorem sequential (a b ab residual : K) :
    (a-b)+(b-ab)+(ab-residual) = a-residual := by grind

theorem doubleCenter (x subject condition grand a b : K) :
    (x+a+b)-(subject+a)-(condition+b)+grand =
      x-subject-condition+grand := by grind

theorem twoConditions (a b : K) :
    (a-b)^2 + (b-a)^2 = 2*(a-b)^2 := by grind

theorem epsilonScale (trace ss scale : K) :
    (scale*trace)^2*ss = trace^2*(scale^2*ss) := by grind

-- subjects and conditions are the two main-effect degrees of freedom.
theorem degrees (subjects conditions : Nat) :
    (subjects+1)*(conditions+1) =
      1 + subjects + conditions + subjects*conditions := by
  simp [Nat.add_mul, Nat.mul_add]
  omega

end Yulang.Statistics.Anova
