import Std

/-! Scalar identities for the instrumental-variables projection. In
particular these do not prove instrument relevance or exogeneity. -/
namespace Yulang.Statistics.Iv

variable {K : Type} [Lean.Grind.CommRing K]

def residual (y fitted x beta : K) := y-fitted-x*beta

theorem structuralCorrection (y a x projected beta : K) :
    residual y a x beta =
      residual y a projected beta - (x-projected)*beta := by
  unfold residual
  grind

theorem orthogonalMoment (projectedY projectedX projectedXX beta : K)
    (hproj : projectedX = projectedXX)
    (hfit : projectedY = projectedXX*beta) :
    projectedY - projectedX*beta = 0 := by grind

theorem identifiedRatio (zy zx zb b : K)
    (h : zy = zx*b) (hInv : zx*zb = 1) :
    zb*zy = b := by grind

theorem nullResponse (y x delta b : K) :
    y-x*b-(y-x*(b+delta)) = x*delta := by grind

theorem firstStagePartition (reduced full explained : K)
    (h : reduced = explained+full) :
    reduced-full = explained := by grind

theorem sandwichEntry (u v e : K) : (u*e)*(v*e) = e^2*u*v := by grind

end Yulang.Statistics.Iv
